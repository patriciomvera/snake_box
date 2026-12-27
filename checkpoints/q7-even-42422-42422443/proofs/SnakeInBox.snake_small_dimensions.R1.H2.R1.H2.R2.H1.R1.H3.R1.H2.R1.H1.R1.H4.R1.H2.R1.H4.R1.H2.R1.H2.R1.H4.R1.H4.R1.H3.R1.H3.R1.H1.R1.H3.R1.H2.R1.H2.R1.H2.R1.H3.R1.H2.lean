import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s17136 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 9150621006130030886998) (lf 548869) (lf 548869)) (lf 16577257623) (lf 134705812644005) (lf 3375481)) (node (node (lf 81605370723237347941498886) (lf 1022431477910601798) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 14564270279) (lf 9298240007367613317292) (lf 1144046255673950320)) (node (node (lf 102264984453258) (lf 127552879132686) (lf 102264984453258) (lf 102264984453258)) (lf 101553310987325458780586000) (lf 8121147495) (lf 927853678659469358)) (node (node (lf 1400875) (lf 13288865862) (lf 1400875) (lf 1400875)) (lf 1117015867454570696) (lf 3522845) (lf 138552827920470))) (node (node (node (lf 1155205) (lf 1135039062794436708) (lf 1155205) (lf 1155205)) (lf 104466155454618) (lf 9076870067985174806694) (lf 112161729380357)) (node (node (lf 11879456909) (lf 82472767504396) (lf 11879456909) (lf 11879456909)) (lf 1663171) (lf 16040911055) (lf 139649520484398)) (node (node (lf 4228046863) (lf 855765299369590804) (lf 4228046863) (lf 4228046863)) (lf 5839167571) (lf 66527500640313) (lf 1080990361923141678)) (node (node (lf 34637904994343) (lf 891809489551409200) (lf 34637904994343) (lf 34637904994343)) (lf 6510321741) (lf 3375437) (lf 9371873843126332932172))) (node (node (node (lf 1646727) (lf 1022425976460066828) (lf 1646727) (lf 1646727)) (lf 8338874188302428700867) (lf 9150634525732254580904) (lf 136351522422791)) (node (node (lf 1220629) (lf 666610816484802574) (lf 1220629) (lf 1220629)) (lf 8707854109071898132676) (lf 8892402629997261095088) (lf 963883581498376270)) (node (node (lf 11476983971) (lf 891795195900248086) (lf 11476983971) (lf 11476983971)) (lf 52232775720983) (lf 1121530463204868280) (lf 138552156782668)) (node (node (lf 131953274978448) (lf 127556100358206) (lf 131953274978448) (lf 131953274978448)) (lf 8523604047) (lf 3473751) (lf 963883575726997582))) (node (node (node (lf 13624254603) (lf 124805308432410) (lf 13624254603) (lf 13624254603)) (lf 127007486173379) (lf 1859755) (lf 138552827101189)) (node (node (lf 5972893719) (lf 792711606051405838) (lf 5972893719) (lf 5972893719)) (lf 114912858300559) (lf 1859795) (lf 1144037462198173792)) (node (node (lf 15503532199) (lf 120956614574106) (lf 15503532199) (lf 15503532199)) (lf 1777753) (lf 140204243271870) (lf 1144039661758300260)) (node (node (lf 828761849185206420) (lf 972891875030270032) (lf 828761849185206420) (lf 828761849185206420)) (lf 123709823844512) (lf 3359079) (lf 1144052857642664014)))) (node (node (node (node (lf 1597575) (lf 1135039061854912598) (lf 1597575) (lf 1597575)) (lf 1515577) (lf 9003074085041039229092) (lf 3473785)) (node (node (lf 113259295359110) (lf 124808529166416) (lf 113259295359110) (lf 113259295359110)) (lf 15638012101) (lf 7584211023) (lf 138555109204088)) (node (node (lf 221197) (lf 792721505279934484) (lf 221197) (lf 221197)) (lf 132506252353743) (lf 7986798679) (lf 963883575726948398)) (node (node (lf 12550758563) (lf 120957017243740) (lf 12550758563) (lf 12550758563)) (lf 9150593986187843141784) (lf 3227941) (lf 1035953271103864932))) (node (node (node (lf 122887) (lf 1144052859119059044) (lf 122887) (lf 122887)) (lf 516143) (lf 66528037642343) (lf 131952938975237)) (node (node (lf 14027202705) (lf 990879888347725836) (lf 14027202705) (lf 14027202705)) (lf 44535388872717) (lf 62129454063665) (lf 125356406571108)) (node (node (lf 1288081174635429910) (lf 114359142055956) (lf 1288081174635429910) (lf 1288081174635429910)) (lf 1728707) (lf 136905775456473) (lf 1117024657037197358)) (node (node (lf 91277957943850287122169870) (lf 118759067680816) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16980353229) (lf 3359055) (lf 1117004865827668044))) (node (node (node (lf 1253521) (lf 124804099981326) (lf 1253521) (lf 1253521)) (lf 918844288368394372) (lf 893003) (lf 138552155930629)) (node (node (lf 810731505810817156) (lf 8117243010447808053262) (lf 810731505810817156) (lf 810731505810817156)) (lf 8707854107422429315212) (lf 974965) (lf 138552290934862)) (node (node (lf 99517413499043) (lf 10067099670) (lf 99517413499043) (lf 99517413499043)) (lf 103367511432038939215151174) (lf 16980541660) (lf 138552291000398)) (node (node (lf 12148170915) (lf 8560226106682844512324) (lf 12148170915) (lf 12148170915)) (lf 53332690018385) (lf 3318163) (lf 8855401038958056620110))) (node (node (node (lf 11476885643) (lf 124804905287706) (lf 11476885643) (lf 11476885643)) (lf 8486430125394151096454) (lf 7584194637) (lf 138553498574944)) (node (node (lf 10805780631) (lf 104463134605326) (lf 10805780631) (lf 10805780631)) (lf 8781587041621250719886) (lf 2007157) (lf 138553767329892)) (node (node (lf 3288670247) (lf 936845490254381104) (lf 3288670247) (lf 3288670247)) (lf 66526963769429) (lf 3178761) (lf 112162668970060)) (node (node (lf 1098977826827436180) (lf 127557308317776) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 827491) (lf 3457387) (lf 1080987063388209236)))) (node (node (node (node (lf 1335443) (lf 1135032465456136288) (lf 1335443) (lf 1335443)) (lf 16711622825) (lf 57731273252903) (lf 3416479)) (node (node (lf 3288473613) (lf 1859678) (lf 3288473613) (lf 3288473613)) (lf 5302231115) (lf 7449927727) (lf 12483657774)) (node (node (lf 761877) (lf 990879888884596756) (lf 761877) (lf 761877)) (lf 132506252353737) (lf 2040055) (lf 139646433132590)) (node (node (lf 130304007577741) (lf 96768163708966) (lf 130304007577741) (lf 130304007577741)) (lf 14765670602) (lf 3359023) (lf 138553901662310))) (node (node (node (lf 1171591) (lf 1135043460975231078) (lf 1171591) (lf 1171591)) (lf 17114325179) (lf 132506789404841) (lf 113254932529157)) (node (node (lf 12013707411) (lf 107761535320076) (lf 12013707411) (lf 12013707411)) (lf 100344237589254090412032012) (lf 132507192074417) (lf 126456320852070)) (node (node (lf 123156108083344) (lf 127553281785876) (lf 123156108083344) (lf 123156108083344)) (lf 48933972254741) (lf 136905641238713) (lf 123157786034272)) (node (node (lf 7583703087) (lf 12348801080) (lf 7583703087) (lf 7583703087)) (lf 69825498701911) (lf 3490127) (lf 1135024767532449868))) (node (node (node (lf 1646745) (lf 1022431474555158548) (lf 1646745) (lf 1646745)) (lf 1026932878649892996) (lf 1958125) (lf 138552290164741)) (node (node (lf 10256777027746147745798) (lf 7674539167076483022862) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 44535523106831) (lf 111830139851395718072385586) (lf 1008923975818674262)) (node (node (lf 6641602578041397330052) (lf 10738679834) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 118211661586583) (lf 14093884496544902529118) (lf 139650057355348)) (node (node (lf 1466515) (lf 1044942872669569092) (lf 1466515) (lf 1466515)) (lf 1585320401457348688) (lf 3490145) (lf 1135030265224888398))) (node (node (node (lf 112711552835723) (lf 124809335013468) (lf 112711552835723) (lf 112711552835723)) (lf 5436416071) (lf 16175177933) (lf 138553766739973)) (node (node (lf 12416393365) (lf 107761669537806) (lf 12416393365) (lf 12416393365)) (lf 1712209) (lf 16980582645) (lf 1144046258291196016)) (node (node (lf 11879653543) (lf 936849888300892216) (lf 11879653543) (lf 11879653543)) (lf 103972048137830297584074776) (lf 3293449) (lf 1035941176475959374)) (node (node (lf 12819308711) (lf 127558113624156) (lf 12819308711) (lf 12819308711)) (lf 1859779) (lf 3375473) (lf 1117024657037197396)))) (node (node (node (node (lf 106501) (lf 1144052858850623584) (lf 106501) (lf 106501)) (lf 1116994424494424216) (lf 131407277777095) (lf 3473791)) (node (node (lf 10805715087) (lf 720657313635139596) (lf 10805715087) (lf 10805715087)) (lf 13758980235) (lf 16175194343) (lf 117659287601198)) (node (node (lf 6375563287) (lf 7305649324896429572116) (lf 6375563287) (lf 6375563287)) (lf 8855378520966094717072) (lf 16577781975) (lf 1035953265466703918)) (node (node (lf 1062946280693907596) (lf 11140841510) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14094516378) (lf 3350935) (lf 138555109621880))) (node (node (node (lf 79791760605869320014184452) (lf 9372063014101892137072) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 13356277955) (lf 136905372803241) (lf 16911810565)) (node (node (lf 14161207443) (lf 9396011020) (lf 14161207443) (lf 14161207443)) (lf 114912724033677) (lf 132507057660081) (lf 1008918478260535372)) (node (node (lf 123156108083344) (lf 10738647062) (lf 123156108083344) (lf 123156108083344)) (lf 102762974708232082422267924) (lf 1121531563521933496) (lf 112162266316876)) (node (node (lf 132503030833297) (lf 936853182406590526) (lf 132503030833297) (lf 132503030833297)) (lf 8523620447) (lf 3473749) (lf 9150666036628746534988))) (node (node (node (lf 1006739467) (lf 1022425977131155478) (lf 1006739467) (lf 1006739467)) (lf 98531217821735768226848774) (lf 1958115) (lf 16912523348)) (node (node (lf 963853893275631750) (lf 10738581518) (lf 963853893275631750) (lf 963853893275631750)) (lf 100949364581849158054887438) (lf 2007219) (lf 1026943871886327904)) (node (node (lf 1368103) (lf 104463939911706) (lf 1368103) (lf 1368103)) (lf 1108004270019068054) (lf 115457101795695841518534718) (lf 1080987067951743072)) (node (node (lf 101716973625493) (lf 114362497499206) (lf 101716973625493) (lf 101716973625493)) (lf 123709890896033) (lf 3391845) (lf 9371981930616901648462))) (node (node (node (lf 918828891447050372) (lf 15235072038) (lf 918828891447050372) (lf 918828891447050372)) (lf 5973352521) (lf 15906676909) (lf 1144040757645852677)) (node (node (lf 14564139161) (lf 972855591146553358) (lf 14564139161) (lf 14564139161)) (lf 62128917192781) (lf 16980549813) (lf 123157382692910)) (node (node (lf 15637749925) (lf 882809991307231294) (lf 15637749925) (lf 15637749925)) (lf 123709622509721) (lf 3162383) (lf 16912957524)) (node (lf 12819259543) (lf 107598678076773038304280612) (lf 3482023) (lf 8855446079352376918102))))) (node (node (node (node (node (lf 1138821) (lf 1135033564296691798) (lf 1138821) (lf 1138821)) (lf 1107989974287270054) (lf 128108474179749) (lf 3408249)) (node (node (lf 79174434898054) (lf 1022435875957178438) (lf 79174434898054) (lf 79174434898054)) (lf 15638012103) (lf 1957999) (lf 1144046255808168048)) (node (node (lf 1812111373) (lf 720658413683654676) (lf 1812111373) (lf 1812111373)) (lf 123709085573325) (lf 8121147479) (lf 112155823800366)) (node (node (lf 11611234467) (lf 114359947477072) (lf 11611234467) (lf 11611234467)) (lf 1008925627905540248) (lf 3359007) (lf 1035951072080609376))) (node (node (node (lf 1220741) (lf 9372026978707803340900) (lf 1220741) (lf 1220741)) (lf 102816283967642) (lf 1908841) (lf 11543412741)) (node (node (lf 14026940557) (lf 84671790792716) (lf 14026940557) (lf 14026940557)) (lf 1663115) (lf 17114718415) (lf 12483723436)) (node (node (lf 6375530511) (lf 7305793440084505690132) (lf 6375530511) (lf 6375530511)) (lf 1761491) (lf 13872496543863466164312) (lf 1117019159478976558)) (node (node (lf 26941189316623) (lf 108863462883376) (lf 26941189316623) (lf 26941189316623)) (lf 6241820749) (lf 3391821) (lf 963882476215369804))) (node (node (node (lf 1187973) (lf 1022431474018287628) (lf 1187973) (lf 1187973)) (lf 1613893) (lf 9150666052579047833768) (lf 16912908293)) (node (node (lf 5704458261) (lf 81373390077966) (lf 5704458261) (lf 5704458261)) (lf 8117504253868195217548) (lf 1085498367919390896) (lf 1008919577772163150)) (node (node (lf 8338730055520019054755) (lf 936831192174034966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 48934106488855) (lf 1040507) (lf 963883582035247182)) (node (node (lf 1080961228892078224) (lf 7674737355146901635140) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 12913288357932668993614) (lf 3178841) (lf 138552290213966))) (node (node (node (lf 10403045515) (lf 1022425977399590938) (lf 10403045515) (lf 10403045515)) (lf 127008023044291) (lf 1663147) (lf 1035951066443415557)) (node (node (lf 3825410069) (lf 96766553096206) (lf 3825410069) (lf 3825410069)) (lf 114912858267791) (lf 1859763) (lf 1035953270164340836)) (node (node (lf 15503515811) (lf 10335535130) (lf 15503515811) (lf 15503515811)) (lf 53332287348821) (lf 3514795) (lf 138554572701808)) (node (node (lf 1098979476296319140) (lf 118761215164496) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 123709823778976) (lf 3424615) (lf 1080981565829988436)))) (node (node (node (node (lf 1204363) (lf 9372026971011221946454) (lf 1204363) (lf 1204363)) (lf 12416622761) (lf 8707908163813707907236) (lf 3506553)) (node (node (lf 1187857) (lf 15235416144) (lf 1187857) (lf 1187857)) (lf 14564335817) (lf 7584210991) (lf 139654889193477)) (node (node (lf 6241345549) (lf 828750302298963988) (lf 6241345549) (lf 6241345549)) (lf 123709085573265) (lf 17114800375) (lf 1008919572671741998)) (node (node (lf 12550758539) (lf 14765260892) (lf 12550758539) (lf 12550758539)) (lf 1117015867454455960) (lf 3162407) (lf 138553767444580))) (node (node (node (lf 188423) (lf 9150666050922397696102) (lf 188423) (lf 188423)) (lf 8523341871) (lf 66528037642341) (lf 136350985551877)) (node (node (lf 1543675923) (lf 87970326233100) (lf 1543675923) (lf 1543675923)) (lf 51132727140365) (lf 13577312605488510992464) (lf 16912908460)) (node (node (lf 1288081174635429902) (lf 990873288190951444) (lf 1288081174635429902) (lf 1288081174635429902)) (lf 1728659) (lf 136905775456441) (lf 138554572144686)) (node (node (lf 91277957943849737030778894) (lf 120958090969136) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 139103322218701) (lf 3408207) (lf 138552155996236))) (node (node (node (lf 1384593) (lf 15234875406) (lf 1384593) (lf 1384593)) (lf 8412634141899923931268) (lf 892971) (lf 138552156414028)) (node (node (lf 98966046916740) (lf 675618015739559950) (lf 98966046916740) (lf 98966046916740)) (lf 8707854109071898083468) (lf 958547) (lf 123156845822036)) (node (node (lf 125905692565667) (lf 127553416003606) (lf 125905692565667) (lf 125905692565667)) (lf 119311441748119) (lf 16980476124) (lf 1144027567130394702)) (node (node (lf 12148170899) (lf 114362363281476) (lf 12148170899) (lf 12148170899)) (lf 53332555800657) (lf 3375457) (lf 1135024767666667598))) (node (node (node (lf 13624369291) (lf 124807858618438) (lf 13624369291) (lf 13624369291)) (lf 8486466154191170060422) (lf 7315693645) (lf 138553498591328)) (node (node (lf 12416393367) (lf 7305793436785970806798) (lf 12416393367) (lf 12416393367)) (lf 1071971074416656526) (lf 8121131109) (lf 1144039661221429348)) (node (node (lf 3825541159) (lf 972874287273410608) (lf 3825541159) (lf 3825541159)) (lf 66526426865689) (lf 3211529) (lf 1035940076964331596)) (node (node (lf 1098979476296204436) (lf 14496284760) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 843875) (lf 3506539) (lf 138553498271828)))) (node (node (node (node (lf 1597587) (lf 1135039062526001248) (lf 1597587) (lf 1597587)) (lf 16711622809) (lf 108203214782563847118798918) (lf 3359103)) (node (node (lf 5435957261) (lf 15571116136) (lf 5435957261) (lf 5435957261)) (lf 13893214411) (lf 8523735119) (lf 112161729380398)) (node (node (lf 761869) (lf 87970863104020) (lf 761869) (lf 761869)) (lf 132506252353681) (lf 17114783975) (lf 138552827101230)) (node (node (lf 792728653582860428) (lf 101166210285606) (lf 792728653582860428) (lf 792728653582860428)) (lf 14765670554) (lf 3457327) (lf 1144040761672581222))) (node (node (node (lf 1237127) (lf 9372063008604333998182) (lf 1237127) (lf 1237127)) (lf 17047216314) (lf 136905372803301) (lf 113258623778862)) (node (node (lf 14161191059) (lf 114358605185036) (lf 14161191059) (lf 14161191059)) (lf 100344827939109294114897932) (lf 132507191877809) (lf 16912957612)) (node (node (lf 15033704600) (lf 8117261029244364079126) (lf 15033704600) (lf 15033704600)) (lf 102762974726248130400632900) (lf 136905641107641) (lf 126456320917606)) (node (node (lf 7583703081) (lf 127555697705016) (lf 7583703081) (lf 7583703081)) (lf 6510338135) (lf 3342673) (lf 1135030265090670668))) (node (node (node (lf 1646761) (lf 1022435872601735188) (lf 1646761) (lf 1646761)) (lf 1630279) (lf 1941731) (lf 126450682986501)) (node (node (lf 118207768879251) (lf 7969687072256372719630) (lf 118207768879251) (lf 118207768879251)) (lf 52232238784527) (lf 2023669) (lf 1026938374328189014)) (node (node (lf 8412490009117514285188) (lf 91269800181786) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 135804116066455) (lf 14093884496544902529086) (lf 1008923976355545174)) (node (node (lf 12550824099) (lf 13154107460) (lf 12550824099) (lf 12550824099)) (lf 1585320401323098192) (lf 3514795) (lf 9371954909019137376334))) (node (node (node (lf 112711552868493) (lf 15235022942) (lf 112711552868493) (lf 112711552868493)) (lf 5973286983) (lf 16175177901) (lf 1080990361923141637)) (node (node (lf 14563877013) (lf 891790797853736974) (lf 14563877013) (lf 14563877013)) (lf 53331750412365) (lf 16712114405) (lf 138555109507192)) (node (node (lf 15637749927) (lf 972878685319921720) (lf 15637749927) (lf 15637749927)) (lf 103972048137830297449857048) (lf 3326217) (lf 1080977172749746254)) (node (node (lf 12819308695) (lf 15570108510) (lf 12819308695) (lf 12819308695)) (lf 1859747) (lf 3408241) (lf 138554572144724)))) (node (node (node (node (lf 172037) (lf 1135033565236215908) (lf 172037) (lf 172037)) (lf 105015911276699) (lf 128108608413863) (lf 3506559)) (node (node (lf 11879456911) (lf 6051198665889813790732) (lf 11879456911) (lf 11879456911)) (lf 13893198019) (lf 17114734831) (lf 123156845821998)) (node (node (lf 4228079631) (lf 8117306064141126238228) (lf 4228079631) (lf 4228079631)) (lf 8855446076609906966672) (lf 2023655) (lf 1080989262411497518)) (node (node (lf 1062944631225090188) (lf 101166881374256) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1810525) (lf 3547567) (lf 139654889685118))) (node (node (node (lf 1187975) (lf 1144052859924365424) (lf 1187975) (lf 1187975)) (lf 14161584323) (lf 9150666052579048063176) (lf 12483723397)) (node (node (lf 12013756563) (lf 127552744914956) (lf 12013756563) (lf 12013756563)) (lf 121510062301325) (lf 132506789224625) (lf 1026932876770050124)) (node (node (lf 2617548835) (lf 96767089967126) (lf 2617548835) (lf 2617548835)) (lf 102762974726248130400518164) (lf 1121531563521802424) (lf 963882482523619404)) (node (node (lf 97318323159184) (lf 114361960628286) (lf 97318323159184) (lf 97318323159184)) (lf 69825364418639) (lf 3490133) (lf 1135039061183823948))) (node (node (node (lf 9597722763) (lf 1022435872735952918) (lf 9597722763) (lf 9597722763)) (lf 118211393167559) (lf 1958091) (lf 16912539732)) (node (node (lf 1253401) (lf 90169483231246) (lf 1253401) (lf 1253401)) (lf 100949364644900102929465358) (lf 2023651) (lf 1080987067414872160)) (node (node (lf 56628003282983) (lf 114359544709146) (lf 56628003282983) (lf 56628003282983)) (lf 9076770979996205891734) (lf 17114775790) (lf 1117015864970772576)) (node (node (lf 134702591025317) (lf 972886377472131142) (lf 134702591025317) (lf 134702591025317)) (lf 123709622460577) (lf 3424613) (lf 9150666037728258162766))) (node (node (node (lf 918828891648401540) (lf 15235153968) (lf 918828891648401540) (lf 918828891648401540)) (lf 7047094345) (lf 16980484301) (lf 138554572144645)) (node (node (lf 1269787) (lf 118756785979406) (lf 1269787) (lf 1269787)) (lf 62127843418129) (lf 16443547829) (lf 126456320278574)) (node (node (lf 12416589993) (lf 936853186835775550) (lf 12416589993) (lf 12416589993)) (lf 136903762043033) (lf 3162391) (lf 1008923976758198358)) (node (lf 12013854871) (lf 107598678058756990325784612) (lf 3506545) (lf 1135030265761759318))))) (node (node (node (node (node (lf 1138823) (lf 9371981935014948159574) (lf 1138823) (lf 1138823)) (lf 1107989974287270038) (lf 134705543946405) (lf 3424633)) (node (node (lf 927820697673220230) (lf 124807858077766) (lf 927820697673220230) (lf 927820697673220230)) (lf 14027399365) (lf 7584211047) (lf 138555109081093)) (node (node (lf 221205) (lf 82473304375316) (lf 221205) (lf 221205)) (lf 132505178595533) (lf 8523800679) (lf 1008918473160097838)) (node (node (lf 12550774955) (lf 13959954512) (lf 12550774955) (lf 12550774955)) (lf 1117015867454570648) (lf 3490079) (lf 1080987068354396256))) (node (node (node (lf 1351813) (lf 1135043460841013348) (lf 1351813) (lf 1351813)) (lf 855786745484361882) (lf 62129454243941) (lf 117659287601157)) (node (node (lf 11879587985) (lf 792721504743063564) (lf 11879587985) (lf 11879587985)) (lf 1679437) (lf 1144046262788341966) (lf 12081004628)) (node (node (lf 6375858199) (lf 891794096388620308) (lf 6375858199) (lf 6375858199)) (lf 14430134467) (lf 13872496543863466164280) (lf 138553900974126)) (node (node (lf 25841409253391) (lf 936845485825196080) (lf 25841409253391) (lf 25841409253391)) (lf 15101305037) (lf 3457357) (lf 1026932871938080844))) (node (node (node (lf 1253509) (lf 1022435872064864268) (lf 1253509) (lf 1253509)) (lf 55531042086981) (lf 9150666052578913616040) (lf 16912908421)) (node (node (lf 810731505810817156) (lf 5682272792713718054926) (lf 810731505810817156) (lf 810731505810817156)) (lf 8707800064226900869260) (lf 1085498367650955440) (lf 1026933976281677902)) (node (node (lf 1351717) (lf 114359276273686) (lf 1351717) (lf 1351717)) (lf 52232641470535) (lf 139104597410012) (lf 1008919578309034062)) (node (node (lf 1482931) (lf 891820484667686980) (lf 1482931) (lf 1482931)) (lf 1843297) (lf 3277145) (lf 8265105228598277226574))) (node (node (node (lf 11476787339) (lf 1022431474957811738) (lf 11476787339) (lf 11476787339)) (lf 127008023109831) (lf 1071986468854513834) (lf 1080987064797626464)) (node (node (lf 5972893717) (lf 101164599672846) (lf 5972893717) (lf 5972893717)) (lf 1071971074416656582) (lf 1728691) (lf 1080989266438127716)) (node (node (lf 1035920284480454790) (lf 11007164452) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 66526426882133) (lf 3547567) (lf 1144046258828066928)) (node (node (lf 1098979476296319124) (lf 120960238452816) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 123709555343520) (lf 3457383) (lf 138552827101268)))) (node (node (node (node (lf 1335435) (lf 1135043459901489238) (lf 1335435) (lf 1335435)) (lf 12416622745) (lf 9003074083391570215076) (lf 3187075)) (node (node (lf 1140973581) (lf 124809066037336) (lf 1140973581) (lf 1140973581)) (lf 15638077641) (lf 8523735143) (lf 139654889250942)) (node (node (lf 172045) (lf 855771900063236116) (lf 172045) (lf 172045)) (lf 132505178595473) (lf 16712130791) (lf 138552290164782)) (node (node (lf 97318390292621) (lf 1310814) (lf 97318390292621) (lf 97318390292621)) (lf 14832787611) (lf 3227943) (lf 1080990366889279590))) (node (node (node (lf 319495) (lf 1135039062928654438) (lf 319495) (lf 319495)) (lf 1040447) (lf 132506789404901) (lf 16912842757)) (node (node (lf 10134659219) (lf 10738565132) (lf 10134659219) (lf 10134659219)) (lf 51132458639373) (lf 13577312605488510992432) (lf 123157785968736)) (node (node (lf 10551960982613441822734) (lf 120956211920916) (lf 10551960982613441822734) (lf 10551960982613441822734)) (lf 48933972369477) (lf 136905775325369) (lf 138555109081134)) (node (node (lf 1450033) (lf 11811930160) (lf 1450033) (lf 1450033)) (lf 138553499295948) (lf 3440975) (lf 1144026463994544204))) (node (node (node (lf 1646737) (lf 124805308383252) (lf 1646737) (lf 1646737)) (lf 1026930679425286276) (lf 614443) (lf 1035941170838618117)) (node (node (lf 98966248267908) (lf 82472901722126) (lf 98966248267908) (lf 98966248267908)) (lf 1695823) (lf 974931) (lf 125355869110356)) (node (node (lf 125905692598437) (lf 855771900465889306) (lf 125905692598437) (lf 125905692598437)) (lf 119311441649815) (lf 139104597410012) (lf 123157382692948)) (node (node (lf 1532083) (lf 990899676470018116) (lf 1532083) (lf 1532083)) (lf 12986944728738600517712) (lf 3440993) (lf 9371909873022863589454))) (node (node (node (lf 7453250302387237781643) (lf 124808529707088) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8486466157489772093574) (lf 16175177957) (lf 1035953265466703877)) (node (node (lf 14563877015) (lf 7674728318260832927758) (lf 14563877015) (lf 14563877015)) (lf 1071971074416623758) (lf 8121131093) (lf 138553901547622)) (node (node (lf 3825606697) (lf 96767761432624) (lf 3825606697) (lf 3825606697)) (lf 103971162662587912732344344) (lf 3227913) (lf 138552156831820)) (node (node (lf 12819308723) (lf 127557845188696) (lf 12819308723) (lf 12819308723)) (lf 1876195) (lf 3539307) (lf 138553766740052)))) (node (node (node (node (lf 1597603) (lf 9372026976508780085344) (lf 1597603) (lf 1597603)) (lf 136901614280873) (lf 108203214782563847118798886) (lf 3383707)) (node (node (lf 5436219409) (lf 720654015100207116) (lf 5436219409) (lf 5436219409)) (lf 13758980291) (lf 8523735087) (lf 113261241024558)) (node (node (lf 1279072873453092876) (lf 10738630676) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 8855446076609906966728) (lf 17114783959) (lf 1080987063388209198)) (node (node (lf 1062946280693907620) (lf 891803991993270310) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14765605018) (lf 3506479) (lf 138554572750960))) (node (node (node (lf 1368199) (lf 1144052859253276774) (lf 1368199) (lf 1368199)) (lf 4228325425) (lf 132506789388457) (lf 113254932529159)) (node (node (lf 10403111059) (lf 990868890144440332) (lf 10403111059) (lf 10403111059)) (lf 114912724082829) (lf 132507057856721) (lf 927853684967718988)) (node (node (lf 15033704592) (lf 84672461881366) (lf 15033704592) (lf 15033704592)) (lf 102762089264516544363790356) (lf 136904835801273) (lf 16912957620)) (node (node (lf 7583703057) (lf 882809986878046270) (lf 7583703057) (lf 7583703057)) (lf 69825498701903) (lf 3375445) (lf 1135032464113958988))) (node (node (node (lf 7379454317793767374980) (lf 124804502634516) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 56630687948871) (lf 1941707) (lf 136347495596039)) (node (node (lf 14429659287) (lf 8117261024846317568014) (lf 14429659287) (lf 14429659287)) (lf 52232104501263) (lf 2007267) (lf 1080981569856733270)) (node (node (lf 8412526037914533249156) (lf 96767358402586) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1108004270019068102) (lf 14093884496544902398014) (lf 138552827871318)) (node (node (lf 12550824083) (lf 127556503011396) (lf 12550824083) (lf 12550824083)) (lf 123709890961617) (lf 3539297) (lf 1135032464248176718))) (node (node (node (lf 774698310208405636) (lf 1859744) (lf 774698310208405636) (lf 774698310208405636)) (lf 7047028807) (lf 16980484325) (lf 1117019159478976517)) (node (node (lf 12416458905) (lf 108861181181966) (lf 12416458905) (lf 12416458905)) (lf 62127843434573) (lf 16712114357) (lf 139654889570430)) (node (node (lf 11879653541) (lf 101165807943736) (lf 11879653541) (lf 11879653541)) (lf 123709622509769) (lf 3178765) (lf 138552291049550)) (node (lf 16577454265) (lf 57731139018789) (lf 3441009) (lf 138555109081172)))) (node (node (node (node (lf 303109) (lf 9371981942711529554020) (lf 303109) (lf 303109)) (lf 105015911211163) (lf 9076870068535266394310) (lf 16912539653)) (node (node (lf 14026940559) (lf 81373255860236) (lf 14026940559) (lf 14026940559)) (lf 1695947) (lf 16175194319) (lf 125355869110318)) (node (node (lf 6375563279) (lf 90169885884436) (lf 6375563279) (lf 6375563279)) (lf 8855446076609906933904) (lf 2023639) (lf 1117018059967332398)) (node (node (lf 1062946280693858444) (lf 104465416306736) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 53332555767885) (lf 3227975) (lf 927853679062138956))) (node (node (node (lf 1253511) (lf 1144052860461236344) (lf 1253511) (lf 1253511)) (lf 13624729795) (lf 9150666052579048063144) (lf 12080283655)) (node (node (lf 14161240211) (lf 5682263785514463297550) (lf 14161240211) (lf 14161240211)) (lf 130306155323533) (lf 1085498367919587536) (lf 1080976072298594380)) (node (node (lf 11208532131) (lf 101165136543766) (lf 11208532131) (lf 11208532131)) (lf 1761367) (lf 9187586568371679461560) (lf 1008918478797406284)) (node (node (lf 131953275011240) (lf 972881979425620030) (lf 131953275011240) (lf 131953275011240)) (lf 6376054863) (lf 3359063) (lf 1135043459230400588))) (node (node (node (lf 10403029131) (lf 124804636852246) (lf 10403029131) (lf 10403029131)) (lf 127008023060679) (lf 1958059) (lf 1035945568885194757)) (node (node (lf 1677910037) (lf 747675609777618958) (lf 1677910037) (lf 1677910037)) (lf 100949364644900102929432590) (lf 2023635) (lf 1117015864433901664)) (node (node (lf 10846892702916925472774) (lf 118757591285786) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1108004270018969750) (lf 140204243271870) (lf 138553498959968)) (node (node (lf 134702591025301) (lf 13288325190) (lf 134702591025301) (lf 134702591025301)) (lf 123709823844560) (lf 3457381) (lf 1135039061318041678))) (node (node (node (lf 1171471) (lf 15235317828) (lf 1171471) (lf 1171471)) (lf 13490512069) (lf 16980484269) (lf 138554572316784)) (node (node (lf 12550627475) (lf 990869989656068110) (lf 12550627475) (lf 12550627475)) (lf 62128917192777) (lf 1135043461982748852) (lf 16912957486)) (node (node (lf 15637815465) (lf 12751994942) (lf 15637815465) (lf 15637815465)) (lf 136904298930377) (lf 3375389) (lf 1035945574522470486)) (node (lf 12819161239) (lf 107598678076771388835266596) (lf 3424627) (lf 9371954913417183887446))))) (node (node (node (node (node (lf 1204359) (lf 9150666042126304673878) (lf 1204359) (lf 1204359)) (lf 1107986675349635222) (lf 9003074085041039229124) (lf 3449251)) (node (node (lf 113259362508934) (lf 15235334214) (lf 113259362508934) (lf 113259362508934)) (lf 14564270277) (lf 8523751535) (lf 138555109187704)) (node (node (lf 6241345557) (lf 84672327663636) (lf 6241345557) (lf 6241345557)) (lf 123709085573321) (lf 8523800663) (lf 138552155930670)) (node (node (lf 11611234443) (lf 14496825432) (lf 11611234443) (lf 11611234443)) (lf 1117012018962432152) (lf 3195173) (lf 138553499009120))) (node (node (node (lf 1613957) (lf 9372063007504822370404) (lf 1613957) (lf 1613957)) (lf 1564735) (lf 66527500755045) (lf 125355869110277)) (node (node (lf 14027071633) (lf 855771899526365196) (lf 14027071633) (lf 14027071633)) (lf 51132727140421) (lf 1974385) (lf 123157383315552)) (node (node (lf 6375858191) (lf 936830092662407188) (lf 6375858191) (lf 6375858191)) (lf 14430134419) (lf 13872496543863466033208) (lf 1144040757645852718)) (node (node (lf 91277957880799342247591950) (lf 114361021104176) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 16980386013) (lf 3490125) (lf 1080976068271833164))) (node (node (node (lf 1384581) (lf 124803965763596) (lf 1384581) (lf 1384581)) (lf 125907840344261) (lf 909421) (lf 1035940071326973957)) (node (node (lf 83572884127876) (lf 7305586271203111387150) (lf 83572884127876) (lf 83572884127876)) (lf 8707854109071898132620) (lf 1085497268139327664) (lf 1080977171810222158)) (node (node (lf 10773348921001831055364) (lf 990874387702579222) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 52232641372183) (lf 16980541676) (lf 1080977172347093070)) (node (node (lf 12550840499) (lf 936856480941473860) (lf 12550840499) (lf 12550840499)) (lf 53332690051161) (lf 3277151) (lf 8486466157483194499150))) (node (node (node (lf 13624270987) (lf 1022435873004388378) (lf 13624270987) (lf 13624270987)) (lf 7896134315035445444742) (lf 7584194661) (lf 1080987064931844192)) (node (node (lf 10268893333) (lf 855762000834707470) (lf 10268893333) (lf 10268893333)) (lf 936862535504150670) (lf 1108019663920054450) (lf 1117018063457157220)) (node (node (lf 1384489) (lf 11141382182) (lf 1384489) (lf 1384489)) (lf 66526963769431) (lf 3383707) (lf 139654889635966)) (node (node (lf 9002839869819446395028) (lf 13959413840) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1013430876934635680) (lf 3359083) (lf 1144031961552699476)))) (node (node (node (node (lf 1597579) (lf 1144052858179534934) (lf 1597579) (lf 1597579)) (lf 16711622837) (lf 1892455) (lf 3219847)) (node (node (lf 5435957263) (lf 15235481688) (lf 5435957263) (lf 5435957263)) (lf 15638143177) (lf 7449927759) (lf 139654889267326)) (node (node (lf 6241296397) (lf 936836693356052500) (lf 6241296397) (lf 6241296397)) (lf 132506252353741) (lf 16712130775) (lf 16912121902)) (node (node (lf 97318390243469) (lf 15570567272) (lf 97318390243469) (lf 97318390243469)) (lf 14832722075) (lf 3309863) (lf 1117019163908309094))) (node (node (node (lf 581639) (lf 9372026979807314968678) (lf 581639) (lf 581639)) (lf 8523341871) (lf 136905372803303) (lf 139649520484357)) (node (node (lf 10403094675) (lf 96766418878476) (lf 10403094675) (lf 10403094675)) (lf 100344827939109294114947140) (lf 13577312605488510795824) (lf 125356809224292)) (node (node (lf 10805772432) (lf 9932881940) (lf 10805772432) (lf 10805772432)) (lf 51133264076869) (lf 136905641238745) (lf 139654889193518)) (node (node (lf 3288719401) (lf 127555160834096) (lf 3288719401) (lf 3288719401)) (lf 53332690001999) (lf 3457359) (lf 9150548943038434689100))) (node (node (node (lf 1384601) (lf 1022425976996937748) (lf 1384601) (lf 1384601)) (lf 1026932878448541828) (lf 109412288176133264657432618) (lf 1080977169192976462)) (node (node (lf 1237015) (lf 6493947546356924235790) (lf 1237015) (lf 1237015)) (lf 52232238784583) (lf 679987) (lf 16912842836)) (node (node (lf 125906229502117) (lf 936836693758705690) (lf 125906229502117) (lf 125906229502117)) (lf 135804250415255) (lf 2089087) (lf 16912908372)) (node (node (lf 1466531) (lf 120959433146436) (lf 1466531) (lf 1466531)) (lf 1585320401457348696) (lf 3473761) (lf 8855446074954330406990))) (node (node (node (lf 9887797105876965343236) (lf 124809066578008) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 8486466157489704943750) (lf 16980517101) (lf 1117018059967332359)) (node (node (lf 10805780629) (lf 882783598598979598) (lf 10805780629) (lf 10805780629)) (lf 1071970524325265550) (lf 7852564565) (lf 138554572636272)) (node (node (lf 11342766245) (lf 11812470832) (lf 11342766245) (lf 11342766245)) (lf 103972048106303450790821912) (lf 3260681) (lf 1144026468021420108)) (node (node (lf 12416606375) (lf 14764720220) (lf 12416606375) (lf 12416606375)) (lf 1892579) (lf 3285391) (lf 138553900974164)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135043460572577888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 136901614280857) (lf 108203214782563297027211302) (lf 3441023)) (node (node (lf 9731956877) (lf 78074720927756) (lf 9731956877) (lf 9731956877)) (lf 1679563) (lf 7449731119) (lf 11543412782)) (node (node (lf 1812127759) (lf 7231862348601457147924) (lf 1812127759) (lf 1812127759)) (lf 8265082710607389065360) (lf 2089207) (lf 138553498271790)) (node (node (lf 8707655931444491223180) (lf 936839988267057190) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 120960373571738) (lf 3522863) (lf 1144046259230720112))) (node (node (node (lf 1630343) (lf 1135043461646319728) (lf 1630343) (lf 1630343)) (lf 466993) (lf 136905372803273) (lf 113258757996590)) (node (node (lf 12013723795) (lf 120955675049996) (lf 12013723795) (lf 12013723795)) (lf 121510062301381) (lf 132507057856689) (lf 963882481986748492)) (node (node (lf 123156108083344) (lf 828750302433181718) (lf 123156108083344) (lf 123156108083344)) (lf 102762974726248130400632852) (lf 1121531563521933528) (lf 927853685504589900)) (node (node (lf 132503030833321) (lf 891817186132803646) (lf 132503030833321) (lf 132503030833321)) (lf 6510338127) (lf 3424597) (lf 1135033563625603148))) (node (node (node (lf 1138699) (lf 15234924564) (lf 1138699) (lf 1138699)) (lf 98530627489893313900199942) (lf 1941675) (lf 16912121861)) (node (node (lf 14429642899) (lf 84671925010446) (lf 14429642899) (lf 14429642899)) (lf 100949364644900102929465414) (lf 2007251) (lf 138552827805782)) (node (node (lf 8412526040113757855876) (lf 101165404979226) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 972895731106496662) (lf 14093884496544365527102) (lf 1026943872423198816)) (node (node (lf 101716973740197) (lf 936857580453101638) (lf 101716973740197) (lf 101716973740197)) (lf 123709890961569) (lf 3375461) (lf 1135033563759820878))) (node (node (node (lf 918813498284261508) (lf 15235055652) (lf 918813498284261508) (lf 918813498284261508)) (lf 5973286981) (lf 15906676941) (lf 138553900974085)) (node (node (lf 14563942553) (lf 114358739402766) (lf 14563942553) (lf 14563942553)) (lf 62128917192783) (lf 16980549861) (lf 12483723310)) (node (node (lf 12416524453) (lf 12349341752) (lf 12416524453) (lf 12416524453)) (lf 136904298930391) (lf 3244301) (lf 126456320278612)) (node (lf 12416508055) (lf 107598678076773038304280644) (lf 3457393) (lf 139654889193556)))) (node (node (node (node (lf 565253) (lf 9150666049822886068324) (lf 565253) (lf 565253)) (lf 104466155454634) (lf 9076870068535266394278) (lf 12081004677)) (node (node (lf 10805715085) (lf 720658413146783756) (lf 10805715085) (lf 10805715085)) (lf 13893197963) (lf 17114718439) (lf 16912842798)) (node (node (lf 6375858203) (lf 96766955749396) (lf 6375858203) (lf 6375858203)) (lf 8855446076609772716176) (lf 2039929) (lf 138553766740014)) (node (node (lf 26941189349391) (lf 107763951239216) (lf 26941189349391) (lf 26941189349391)) (lf 6510321749) (lf 3260743) (lf 1135020369485873228))) (node (node (node (lf 1384583) (lf 124805308317708) (lf 1384583) (lf 1384583)) (lf 14161600707) (lf 8855486620552901755048) (lf 125356405981191)) (node (node (lf 7748434236364146507923) (lf 720657313769357326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 121509793800333) (lf 1085498367919587504) (lf 138552156717132)) (node (node (lf 12013838499) (lf 104463671476246) (lf 12013838499) (lf 12013838499)) (lf 52232775721031) (lf 1121531562716496056) (lf 1080976072835465292)) (node (node (lf 131953275011216) (lf 12751454270) (lf 131953275011216) (lf 131953275011216)) (lf 8523604055) (lf 3424599) (lf 1144052857508446284))) (node (node (node (lf 11476770955) (lf 15234940950) (lf 11476770955) (lf 11476770955)) (lf 118211393151171) (lf 1859787) (lf 1035945571099918422)) (node (node (lf 3825410071) (lf 91268994875406) (lf 3825410071) (lf 3825410071)) (lf 100949364644899552838074382) (lf 2023603) (lf 138553498894432)) (node (node (lf 10847144904496058220550) (lf 990876586725834778) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1108003719927611542) (lf 17114775742) (lf 1144037462735044704)) (node (node (lf 134702322458773) (lf 127556637229126) (lf 134702322458773) (lf 134702322458773)) (lf 1013430876934635680) (lf 3506533) (lf 1135043459364618318))) (node (node (node (lf 5301985295) (lf 13154345028) (lf 5301985295) (lf 5301985295)) (lf 14027399367) (lf 15906480301) (lf 138554572333168)) (node (node (lf 12550627467) (lf 9530228750) (lf 12550627467) (lf 12550627467)) (lf 62128917192721) (lf 8523817079) (lf 139650460008494)) (node (node (lf 15637881001) (lf 13154648132) (lf 15637881001) (lf 15637881001)) (lf 136904298930329) (lf 3473693) (lf 1080981570796257366)) (node (lf 16577454231) (lf 134705812644037) (lf 3252619) (lf 1135032464785047638))))))
set_option maxRecDepth 524288 in
private def p17136 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a9a2f0c4dd158117661f58aac818b03c406243f787d20fda209c3eb0825051e00e814680df006403740d180560342040c0290101057e016815e82bb00b40ae4257805e095a12cc02f04b115562a18554882b0fac20a45a38c22168a2e9c6110bb116f630a85e08b3f18542de45838c2a160a2cec5ef0b3d16362ff858c8b3717fc2ce45818b3616022ddc5d30b75169e2e985a68b0b174c2c245db8bf217a22e4c5f90bed16de30386048b67181c2db45998c0e176a2c7c5990b65162e2e4858e8ae718342c5444f8bda113a01cc573007115c62b880388ad715ac01c45698ad200e2529c48507d6294a2e8c5430ba115662a1855887f30fa41fc43fb87d20fea1fec3e907f90c6e01b831a955f00c4565430d88e60c32540c03115012a561f78aae936f0c144db4a4d806e2a5251ac0331469179e1f685e6947300dc51c4a1b892629320b2c03502c909ae01b826a84df00dc1374269806e09a2133c03704cd09b601b826c82a700940a94079804201e203bc02100ed050e1f9814284830fc412040cb8046032a063c023018d0226018808888430fbc210441f8046286a06cc03301b1021e0188086810700c404140858062021203dc02100f5032601180c8819b008c066440987da102220ec3ef083d092e1f7841c82a300940a84157804a055a0aac02502a9009e013824a8493009c124424f804e093a126c02704990946013825088170fb4205440d87da1032170c03105c1101e236840693ef009c4fb4ad18686148a567c08300ca019c23249af935e26a4290899a8d3f1bbc0d8869e847f09ac1f8823f09cd0c961928327002d16c624684148ac3150c24982db0ab215842d842e1813a0b845654acd89aa136c29b4acb80ce0212564c3c1077e1f2a563c4f3086614da545c50f093a0fbc2178a8a958b00dc1ab4aa7892214142ac492785220bcc16d430d83720c32109c213124d1506287835909ae14ea14fc00f053e2a9a29fc53f09a61502555c37d155526e607680eb0a7526de24e829305d5249e1088054924b144421c82110a71230649388c105a22492473c8e713720b444db430d893a0c342614ac393ea175a560c4d7069614ea55dc3ef15752afe09b8874957b14445364abb885e14345574ab9922a22b40818950956f127418484c28b5f17e42d74ab588ba130a558cab10046009432281c51569164630a8590956b083c0f34ab3893a0c2425e4ab189ea1912557c499083d283e1ce8a0e950b143c1bb8536880f0fb420345e38bc6181c2d6440789e610cc20346138c26185454245dd8bf21772556c48d082515b62ff856d0071170e2e1857b8c1a15ea555c37f00a92aa61098054954f09ac1774aa586fe17f6189805489a3181c2fe84d08af318342bc45c18a120d242e08412954700cc01a820695430a2c29b4a9f814e015254ec24306650dce1b9856f807215bc2e245898bfe162254dc09d00a92a6610380cf02512a5e07c8054952b0c8c11f8266952713741c84a91814e04dc028831c8b7f181c2df4a8f8ba616c2546c0a900a917962fc85e49517099420e4a89949e1192543c13310e92a162e583d08b5318542d4441787d6105a541c505091a1542540c09b010929fe12a841294fb0a4c1604a7b839a088a53cc2f1084612f253bc56f007129d628b855a94e7106c2204a7188e212f2537c4870aa117a62f4844e94db126c2ad4a5f88e60a7452f4a6b874e1524534c4d70721295e28a855a83ab13940e981d514ae0e62533c329002d29961d383950726115426b854c94c70bd42574a1581fe0a8c50a8a608aaf150c2ab4a61831603fc1114a2d809a014409845d18926155a2b1c13313190e1624e8a2c8703158c2e841bf870201441c241bd837e012c0de443d846210f21aec2310abd0d5e1ae84dd06ad297e24e846494bb0a7c14d80168aa7150c282848d0aa5296e1f784a104ca146421045e782e605bc20445678ace179c2274a5980d603f452bc2a1002d295623e854a94a7109420a4a51948a185a527c3f107e6005a526c507077615422d2c5f90b49292e4fa85f0949311fc5164a478a86154a2cbc3ed08f228b22b2c5650b2d291630385e2882f095420b45c18bca17e42e0419f88961134257819f05b5290e22682da94830c841a44a3f86460e422a8c5430aa128f630986150b41164e2fc85928adf17bc2b74a3b83a2139c05c8204947308e413441eb804a05bc09e815483c3078426c81ea81670c8c1c940b1816602c42734a37838e087a51ac51d01b128ce0e282049463008c27a80cc847b00dc11e829304cd28be01a818302c928b60c2846494570a5c2324a2981ea04ba513c03705060152512c98f09522612062c0af03b20312511c07500ee11fc0ca460f813e04ba03ac02100e9161e3078586944306140cd8195044601740508076943f11d427b8546943b0a3402a4a1b815a032a50cc049070517ae2d3844f0ac617aa50bc32313f60e6418dc2a104d10c5618a804d063528562728398826b04d41cc4a1385e60f42508c1c703d1283e1b183cc941b0fb42034a0b8a3a139a504c297072d281e0e684e6940b27d42e54a038646280614e839093ff0a741cc49fd839a087a4fdc29d13f30c8c1cc49f7847209f4279824c93eb185430945618ac6186a09ac3290656005a099c133009204d221ec5170ac110ee21d80530879) (ReplayFast.packedGroup 6 0x26062db85f492ef145c53649678936295a400c52106651c26584824904720d5234ac28904a118de1d385448c6b145c5bb4573890e13fc2158573148d18ce1818a7c8b13162430c45f3838e28440f180f1018d174e2e985f28c632d9430b43f788560fda301c5d30c05166e581860887f317741fc458d884a0fda2c4c5c90959161e288820f146515de50285508aeb11e45944573949612aa2b6c439156201521bdc315063e027417742ff814e0f6c09842fd8a5e14a427340d38022002c0698b62816f02e405b84e685db016c04b808285cf026409742cb887e2cb422242c385961154161415b8032024c2b4405985ce0bb202bc15b131a016402b81b10a2e18441db837a80af056c2538057054a0be417f8985078a0bf44b742ff809a014c0e0896e85fb02a418f413b80920e2202bc15b00b2129c02b83c512de028409d89850792261c0e0814780a6013c1c1413b90ea02840de81c116f6063402984a3056a0c7a02bc15b00b2144c25383c500ae022c17f896f115a261404688d903822dec029804f02fa05c40bd861505c60e244c7896712ee260417e898680af056c02c84a716fa015c46c811d0246254449c80b501b201be0278b4c80af056c456809b094e07040b8817502fa059c0ad898f12ca259c09d857700de015c041413b8b12163409d814686f70ecc38442fd867e14842088800836b0a0c136415f88a2116c163415d8a2e184202cc05902b70f14099405982b62ab402c815d02bd06ce25489f282bb013c0da81b30362261451282f705fa05fc0b981790c6218d44bb896712ca04ec5c0815c82bf01640ad81b1155a144c253856d130a263451282f7079218cc31b8987051e057c02a837b088515b602c815b0362295c22d845d08a22ab4289804d035a129c4c28a2505ee0be421f86950e0201cc1628403032d01660ad81b50362145455684a7078a0c54152898d0ada0c7404e80a311b222b402c806f0aea15e41db80808adb09fc145856b86460d520afc5350885056e55684a7078a056c5bd8a9082b7129c1e28b7d02b60bfc0af415b96fa15ac25383c502b60be40af456b894e0f1412cc2f702bf2c8c4c2415b96fa14542af84a7078a2c8c4c68985078a129c591833d05fa0f244c3815f03820124050809b115a236400c802900b201bc2bb85750b3615e4040812312720d344c081f303fa09644bb896702b62e042b6415f809e059c0bd817d02ea05c44bb898f12ca259c00e813b005a2e042b585690b0e15cc0a3c147084a057a5c0c0e301be245449c8b7f815a031a591c0a5164607025bec3c5026625ba548c3c5152225ba5bdc0a9063a014c0e042bd8a2e157a15ac2b5057a11925bcc0bb09cd2dde0e284e696eb02bc0634b7380ba01da040c05901012dc602d809701092dbe27184db040d2db60ba815496d705dc0a94b698a22080a5b3c32306b12d962db852496c70c941ac4b618a0a154c52885d88c0f09f43034b5f8b6e185a5aec09b0375282e0e68a0a96b703cc0664b59845a17425abc23712ed2d5604c808696a712840b1842096a312842324b4f86c60f3a1fec46b07f92d3602481c08b870dc405585c301a10dbe2e1836e969713fc2aa47e396961f8c1b4880696970d9c1b187f0969311f42a34b398a222ce25a3c0b501b12b761078adc967313d459c4b458092031a060c1c7018208240f243f9828a0fe25a1c4a10a3209941254b41845e155259fc22f092a155a56ec1c515b92cf627c8546967713c429d4b39841e14ea59bc4fb09cd0ff612283fc966b053c0f44b338e7e0bcc3a3456594ba1192227c07f052206ac2b2844e95c313ec5704b0b89422c2a598c50b0abd2cbe02d8016965b14342104b2b86ca0cca594c14f08112c9e0d681a980fe125c0d4492780fe125c4934b2588c60662591c04f0261157626984d90aba117410f4a8981fe03f410e8a8896430134013413781ee0e2c0268136963f0e043054b1d80920c7a58dc1c703c92bc61908af094270ee45094b19829e11e42064b1788ee093258ac50706c62c4e2aa8a05079d2c460e384e6961f061451b4b0d81ea0152553c297154d2c2e13282e4961308ec12445138a262c1e24f855a960b0d9c1e74b038bba0fda580c13312f92bfe122846b09de0c8419985b90b6a17742cf83f706922bf6211825304952bee2118af986c2148a57bc46b06c613bc190839d048a0ccc1578adb8b4a16e21d5c3ab15b52bd6210824b02e6111212dc051064627ec12d837506aa0d5c51ac0b514692bce198892e95e30d941a44aef88ea13dc2a24aed85e609144e54aeb8b7a180253fc47514fd2ba6031808295cf01fc479458b82fe10fa2b8c4eb084e14920aec5710b160572572c06301112b8e2138a2388d6288a570c14f03c52b7e12289ce95bb13d40f24a7f89ee28321bdc50f009e0dec29f8a7f0a752b6e23d85449503018c5404ad980c6021256bc30305260b9256ac50b0ab52b4e1fb83330b76177a567c29d074e0e42565c09d010d2b0623d8546955b128c52b4aa7874a0e42552c4ed06d2148a53fc4f3087d288e12283f6942f0d9c29146158a161846251855a8c1b026c04342e788b60b9a303c23904d518161b28522833f125c0cf45ff80622b3a14fc005053d17061f585c08bf30c4455245f78042288a2f7c50914fd17b601b8a168b630fac2d845e98a86)) (q (ReplayFast.packedGroup 6 0xc06228845b058100e601c858f0601304602686f180a204ba293c50306ca149a350c6a10de1098e01b8263002d303e07680d8973b0294097481d88522072350c1b10d41179e2f38164970f2e0c0ea822496d710345c381508b1311c424e8293136e0b9402d827d05890fe602e8078832b10ac27584670b120d440d6861907f20652508c1c7173a02bc5088b6b03c92e760e385f302a6013c0bb8b9c981b06c42c4408995ca0224032c0650445302e14b8471151130261518016980f058c0a14c0586520a841c84a49852e2922601c14902852f562c484ff046e2f52600c49d05d52ffe239818503292f56215863106a11626243846706a210ac2c4443d887a11745fe49fd830a27f21c2c473053a0e125e8c495078201fc5ea8558962b0c8c5534a6b8a9611545354a67801a060c5d145fd862217f2227c497089d15b621b856c8317062c5334001805e000211fc3b11629034e01b823e808b01140694a9f80662a7a59bc3ed166d2ede1508bd085ff03bc17f45718a0215c2493c3b7124d070e05081c282ab05dc0aa40e781ce2eda518c3db14610fde23383f696db114c5b645ef891e17ba5a9c51b16a5020604680808b6314142d845d98a0a17625d4c17102c9031601180c480b7016c5d4463f81de2dd2016c029005909f613e863e963313ec58c4a3984fa28e25fec23113f92fa60e58be897f7134c53641ab80fe125c11783c10ab218642c985af0356113416f4bf9851e0e2a54bc17b152d070e0ba818f0385077607881dc979f09245e7824c97ef028c03d4bf585160e1a0eec1dd03b5014e029804d03811026279840897e712740e04bf188aa0baa4f0c0a113c12fbe04d8ae897db028c15d8b7297d700241264a1d82fa2872035c06b00d2119218fc0a7063d2fa60e4801697cf1274149847108c92f9609a8be381fa005a54fc0e9153d2f8604d85fe855f0a441574bdf89e20eaa5eec4d709ba14ea5edc0ef025d04ee026813a91f30ef403f88cb11f20d0c4794bd98296050a58bcb17058d2f565ea812a8b1b119c2c64bd781322b625eac5850c352f4e26e820497a3003c009832902020e5a53bc09f13c3017403a49db91f2278416889da8c0f27d450d45c584aa109c2e0437194ee17141b8423d80b2181c11c823d09420baa5bcc46d081102f605e8b78979f11dc2044bcd8a5a14cc0584131878a04c25e5c3d7026106761eb80f70715064e0c9845703392f26144824c978f0a0c1354bc5857e01da5e1c0f90a6a0a3c1c34bc1813e01da59bc1c5166d08e611c827d04912efe1438382977b05fc02a4bbb816e03625dcc1f903fe139a04bc05b012e01da5dbc0ad01b107b60fa81ed09cd289e0bc8a26976b01742fb4005815e1672001c003000a01520edc0b1018d075e0ed81d709cd2ece024804d071528c614580a7062d03260648a31016105560eb815497630c2c5554baf894210725d6c303037d017e02f806108c9237e23988de975703b45a34ba9812e01d25d3c021013e01525d2c23b049d286620081ea8b3b03cc0634257809a2862000c59d14ee000412b4a1d815228720eec1dd0ca92e8e0ca819b014201da5d0c063149d2db6230819b16da0662539c20f14e52e7e012802103352db61f683f316d92e7606381e496ff039c5bf413981de04e25cdc22304652e5e1f683f1172d2e660788b74972f0afc1274b95813607025c9c1d914e52e464378873079221b25c7c04b009208622b9c4670ae52e3654384d508fa18da569c0e9025d2a8e07780cc954302bc0654a7387da0fcc1ff4a3b88d6091456949f790fa0cc444748df8372130a446c3ed07e2093242ec2b7050a009a337c4db09c62a8a1b6c02306d9195607880cc8a7b0d4c29e464187da0fc431ec287049915d60b282068adf136c26a828d154114861df83c10f890ffe0bb815486df2214446834310b90db6057805d149d0d4e1f683ef00a2013c21f4351890e13fc52341fb89f615d20fbc2190a3e0dbc068402d805600b446641df8ade0db2016c02d11be00bc47a81fb03ee23941a884f509f60d4c47d83ff050609f448081df11e10ffe27d84f5005a237c01788f50c7e23c4337890103bf1484320865511b60cc40ef88c286a703b41a68281070d0d4601688df03f600bc47a835311f603b41a68281070e27dc279852f11e207ac1a8890086a7107c461802f11ea18f419888f104fa07ec01788f513ee18fc1ff8353120119be0b98a728c8314841fa866e8c7f08e41264353805a237c0fb88e50a4219021a8c8db07ea18fa100c29d05d507ee46c80e9005a237c01788f5109607f410081fb03ee28ec06c835106a6139a5c5c0a100e92e260e98189043d2e1e206817914191c0617c82f70e010fde27583f68aef0da427f8577079d12e604c8ae8896712e4259846494cf118c0c48a6707212e1614b83a50729075627281d49707118c0c4818b02692d661e08b5897030f042a84b7d852e0e425bdc4f116912d9624c842f09792cf61168b4a898f11bc59e44c5898e11442624b6388e20c3c25e45ef87d617ba5a6c49b08792cb607480d88abf14542af4b2989e22b02591c45b0ab52c26099898283ab0e6415181d4960705242f94af384ca14641aa4aeb8a22281a558c47903312a46215852294fb08b42ab4a4b93a62bcc4f54a33853a0b92301c6030a4528162918aeb0825) (ReplayFast.packedGroup 6 0xf4450982f90ee21e344fd846f093a224462943338eee0e7463783cf0b9a172c2d989f50a2a1e4c6378777045a15542ab8b4b099a1324243878f066631dc3c645158a2a1df43bb8b090f060d8c6378a0f037e27aa507cb090f0614543be87910eee2ca4285876b0c221dc450785cf0b5e249c37d4b0994d21e4228ac79114d22ab428a8c6f0f221e0c5be8a6d0ed60c543c682f9161131be3c88c7d0f0632043c983bf07821df46378770990331f4534878298fb0edc1d983b918f931fe25182e498fb1dc43c98aad0ef931ee1728c79850209aa5a7c3b3169d2ef61468bbc98ef090c12284070f11283e17983af141d31d61d8850714dd31ce27f855094ff13b42d985b706662a44291824314fe1e22638c24513a931be1918ace97e7026c5f08bf3010d15162788544933f26a448f8331133d31b64bf8987066224522cdc571084e166a53cc305093a29c21e6c367075e0f3453c852298d311c4634481187da2042600c309180130361158c0c808b00f40224c5d8a0e31721fec4ef07f9288e2778a22980f073c6034155827e05520fbc0e103ed31ae2118427049620d2591c04b08892a4e389872504aa1c32534c3a71526151453484d316452a4e22884551526156a5e4c45b07212d8e18782c70586057c14a8bc916c531a618784c28e830e8c3a04c6580a231925bec3a916f9319e191829d14062bcc1ea8b0a855f0a44157498188ce10ac5488981151d31960248318951f122417b84aa8b2b2a3c2ca4a7f884629fa616c48905ee30b262fc51918bd15ce17b84ae8acb12742b243cb86a2185c2db857307962a42164c45b0591318e27c8548952313ac548473785f21cda630c493076a15da535c3a714d5317e132835e98bb124c1dd855894c712545314c5b88aa116c25f4c51821222b2531c4930e1912b62348a63095a108c21481fb10362d0c3ea4c4f861e1312558c18515611a9e3538a56988f06140dd4a6994d21512618cae511fd3026113839b14122f5607d8bd08cd313b43344b8188e612fa216c4990859180e27682450c052d2624c83368be7071c0f480af0be52cde12f824095fb0044080442d88da10b2301c42b0c060fda571c4ed15c52bee27f8a6e8b130c142c44a0b8752280a408c3ef0876224a3d9c51b188d1d7e02e8bc089a30c8c505406b80d60402196c42b07d213fc2a184ed0c32185c2ee85b7065a13423accbe105d110b621684be8acf125c148856680e3280c03883ac8eaf11740cc419788e6065a3a2cc0518120e4239ec493170116c621385b08df32d0c57d8af28abf11cc0cc43eb87d630c219bc50306ca0c842df85b706922bf43024073866e287c3d983370eb201cc0c2855f08fa07341118ba3028a1d14276873d0ebe1be43ab84ff0ea62b0c1fe469b8d361cf23d9c43d0eb31cc43a2c0730dc20cde2af8133075a0cdc3d946e189f22d22368ca3f08b6295a356c09d15d11a9e22d89f88d371d6417a87448a4f01e41fc8061072d0cde1d1898a81830d941df89ea80e71ab42af84ed0dbe01cc35c869b0da20e8c353832106ca140c27c843d0dc212541158a470c2e16cc2db83370182149a039c6a7039a20441f9846100e6088a408c3230a3a2042011c025004607a2408c4f916ed1d4e11587528fa30d445618c2e8ea71254523466b8a362a522afc55f0cd61d4c1b281330a3e06fc4c3466b989e147c2af81bf026631443fd455f86460a5c2af83a90721157e3ae855f18b60c8c28e8b37045a13b44098bd5102119a621583f7065e148a2afcc5b0abe08b409984ff06460a5c1cc80fb01fe03f4334866b0e2e293c4be8bd1043a2f9c3e84b7d86462df22afcc5b0abe08b4099823312f9316e2af8c5b189e1d7a62dc55f10313166141835697f305c40dd477b81aa2fe22afc77b0abe315e1d4847b0a95315607f80fd149d314e0358c348abf147c2af81bf026631443a9477b8a3e313c099855f037e0af41188c510ef5157e2af82310f0d31461b28986989f13e45604071860a01c2613c471060a309a1e9cc4f07a517ae1438250855f17ac1574c4f8b92173a626c1b1091612ba625c2890e1126de28a835490030a5c163432781ae0c9c05f42939446091440040718526127423882e5136e09f403882c480e713541f68a1080e301c403980829893117c2734c478942092a5b3c3770a1e2d9a5b5c4f316d5311612282ae9887143412548fd822e23f2196c523065a0fda620c035006e10820d4c229035130fe09e8164987b007c00c82b28e671e240fd8732987710a4280852497fb06145fe40b18162032a61cc29d072930de17a82ae986b02f4080458f89de11a42c78a2298670c8c2734c31891e159a302c4ed0c09149e276852696570c845954c2f848a0fda302c5030c0930b6233842b0955174e244842b08ce091417a83f70ba612aa601c1c9180530ae14382489807060c6014b8385262e0a614c0250042064a009c00f0026040258ccb1903f60a241244c2785260b1a59ac4fb1669304e1228c12945711c45154c258a322a52611cb8f145130861b2880e917f05ec0dd489f9206244c09188be912b22ac44a8123113d307e0c281c70445298e2448a6297070c0c17541d5970607541114c1d906e306e4108427105930662158830982f01bc5ce4c1580be01da5d1cba300ba066a609c46708560fdc2c7c5d30959))) (q (q (ReplayFast.packedGroup 6 0x8b407d8bd10e550cbe1cd819f09fe0cbc2a884f909ae2804531432f8c2e16dc30c85e50bba067c09684ff06ba13a426c84d30aca109c2b885b10a4608240ac832f040e0fec5bf814503c1159630b84d7033e01c40968073073628041d185bf09fe13e4269822d0aca159c5788b490f6e1f5c549858f97aa1c7a2b3c19f09fe13e426b87b10f961c7c07d8bd10e25159626b8a01033e13fc27c8b1501661e7c07d8bd10e0d145627c819f00e204b403984ff06ba135c2698a01162a1dd43c084930e7a0d9419085c50c2e2d243c843338c32185c2ee8ae31446108c199424b8a2a2bea0d5c499184a092c0ac81aa8a87135c269835489930a7460043cb9446181435f8b150dad04b60968542874312643bb412d89f201c43f5819f06ba12bc30c86170c3617942db85850e1e30343f9812d0fde126436784f90cb6196426b8b0f183e11cc3b88776825b13e40cf835d0e1e30343f9822d0cb6196426c84d509a616c42b881590412081c06786cf183e06142398c0301f602d42b2812d00fe1f0a038c4c909f201c40cf835d09fe1c3c11783cb0fe6159c1e284d709aa2c041d086cf0f560e1460487c280e3159c26484f900e2307c367407189f20f140cf84c90e1e08bc59f861b07022c143f2835d181a1fcc27f80fb17a201c43e1458989fe2bec5af8a908357094c0d545678992150e27c87788993067c27f836909910cce27f83330f2a126419b841d04961e040ac82530dfa2d0c0d58774895f2cf40cf448b81422dca227c26518be2c2c5a980d714b90fa60c282fb88e62e8c60f419f89f213d40cf82fb17f620f217dc4f509f21cb4115835d09ea13e42c4879905f6067c26a84af07d22032038c4fb09f201c21f4c7bd08d61cb42a183e9089e175c4fa85670b1e1f7a227c7bd08d61cb424a85430fea0fa4511842309161f7c148844f0782176c0ac8619184a17a441844af89ea13e41ae85890f7a11ac3cc872d092a0bec2a183e90a0e0efc5a086190bb60a4425787de8b1313d427c8799033e13ec26a85a3070a16222d1c4f509f21f7c27a84f90f32067c26a85a30a0a20c424c8a490de5168e27c84f50e5a1e645e880fb183e1bca2c7cb3f0aa60efc1dc8831101a319c40b44af89f213d40cf84d509170e1437942fb830213e427a86870d12067c26a8799045a1bcc2398385161e307c3ef80fb0e5a2f442828831093228ac3bb419f89ea13e40cf87f483430bec1598091095d067e0cf848b09ea13e441b85fb102e06841e087de834313d427c84d7154e1ef41ae81a10c32177451185a30b1d068655387bd0342163e1df880c8343121c2d18c671446163c41885d70a0a154c2de8a5303421cb22fdc3b90915067e27c84f5033e205c368848b0bf61f7c17b839f0c262d622fdc4f909ea067c40b848b0da217ec406850706c613261cf84c88bf713d427c835d09f616ac2d182af887627ca0cfc4f509f2135c0cf83a3154e1ef20cfc48b0da21e4c27a84f906ba067c3de84d7074a282427a84f9059a1cb403f8c30833f121c233854307d2091417a8c37055e16842d385a90bf6067c3964793890e0d7427d84f509f2135c2698a7d0c3217743da8aa70f7a09145118423084a1e4c41847b589ea13e43ef479389421e3e125827d13a51e2e26b8aa68da313d427c88368b57128414e84fb09ea135c269826516162bcc1458af48b47108c2128b431061155e2438556891713e427a883709161e2c26b8aa700ae205a245c4f509f21cb427c84f506ba1e2c27d84d709a6122c30887de891720dc24587f50f7a091423382f5052201fc2d1892705b60b6440b83bd04a620344db85130da20dd41ea843b1062094421289c88b4716ac2d183a3186d1e3605483188f1713d427c883c8f1303ec50446f989d2135c37c4783850605e4222477d852e0e623bbc21d15122e8c0a48a58896f12dc2324771874a302c504476b95ca240238fc3a5141112b61dc84c886bb13ec27c84ad06ba20a22bbcb55130d01c650183ad00e21622256c4fb09ea13e441287ed095a01cc1dc84fb09ea13e441287ed095a01cc38f8495073e15da256c4f909f61e2c27c84fb095a03ec60f86e8895b12b427c84fb09ea20943b588290fda1dc430d8585045a13fc09586e900fa1ddc3ea8bd10e3d1dde60f84fb09ae0a741c8898d07b20f5c31f805904fa292a256c4f909f613d4412876b10521dc430b85b70c32172426b8aa70f6a13a426a83bf07821ffc3ea8c67103612343748385104230ec11b84ac8ee308b427f8b4b0e7a154c1df87d51036319c3ff476b89f213ec1aec4d306ba1e2a28ac6190c2e17742db85148c6313fc3188afa8e6710a421288248df710cc26246b185e60a4457b4669874e2bba276c4f10c6d0cce3c884ed08de152c1998783074e1e4228ac4ff0cd113b63c685150ed613b419987830f221ddc1d38bb715de1e241278ade8a2b13b428a879306661e0c63787910eee2f7c3c784ff15f6185c58a877d06420d9453f44ed86661e0c28a879318de1e443bb83a30ed62f7c58a878f0efa13b427f836515f6186430b85dd0b6e148c33484230e661ac2199c7910df613c456083328df71e3c3bb839f0a2a1e4c27f877706d231bc264c22d16250cce3b585150f2631bc1998b3f0df50cce3bb833306d21e3c1b1877d0a1e1e44278839d0a2a1e4c637861b0702) (ReplayFast.packedGroup 6 0x13ec27a84f909ae259c2ad843b08b608bc553870700fe1dac4fc422f83020d741528245045e27520d6c00109a618440c0835d09f613d427c84d70f96259c553822f087631c43cf41a5893629c209bc1ad059a067c0c08369078a000427d84f509f206940df871300fe15dc47d813711b106961db8a570936127c02b8c1b034906b600084f909a6184453680570fb9069628982ae830313e40c087788343140c12a848f0525060600082310ab901c62818a16800301c427c80010fed04ae24884128003067c000812d00e604ac27c835d00e220ec2338181073e030c40781a10fc22a3c17b83d2834313ec27a81a481870e7c3028b1f169d00063c5835d09f204ac038883b08ce06040cf84fb09ea13a426b87bf144609140d685d30bae177c2cc85dd00e61f842de85a70b7617d43048a010c0a0e6c40780c3045e319c21d883513a21404242859b14a6104c1e181a1095605ac13880010b8d06962d5843b13da04dc4c7412b89f201c40cf84e906ba060409587bf035a01cc51185dd0c12181440785d7048a11ac27d84f509b2135c11789d5046a0694125825b13f6319c1848201088203fc025808284971cbc12287e100fe022447841a590fe16f422d8483093a12641cc87e1106a1cbc57282910a0210541f581a511e108d627c80710f3508be27d827d0bd6150a0d6ca230bba18241b4839d154a133451d412b825601c427c86f5030a1e6a095c4d517ce0604038819f09f213a426b8a2b09321e2c039812d0fc220d439783b70a0201fc29186010c16160c1c08229079e04ac1cd8788834f11c41878297074a0b020c0c19f00e213e43fb824b00e60e7c0cf807109f21fdc125812d00e60d74215883b084e20d424c842309a606043f08b4314f2203c3df850307662bfa0c0c19f00e213e43fb824b025a01cc27d84d306ba08bc13e8253085620ec2118427106a2a5424c82d904ba060425e847115da1efa0c0c19f00e213e43fb807309aa069c1db8180834f08d425f418185e20b340ac81ad01520c5c51581810e5e125c03f82dd0b2a069a16cc25309a6126403884f90fee067c1ae84e9101e140c19083af06920cbc2df859f0412173430084710799092e16c824a865f0d942818afe85f7026c5fc42d980e213e40cf835d085620ec18787bf06121f843fb846b05e20b641d18c4485b313e4038872f092e0a44269819f06ba08bc12985a10b5201fc16c424b86ba067c213842b084601c427c883b106a126425e823588e61bd2117c427085620ec41a849918d5082603884f90f7e05162698b0681870dac061833a80e308240cf835d09f2092c0a280710fa208bc37e407189f205143ca82fb028a08241ae824b048a01c426b819f077201cc55383c10a9e13ec27c822d0eea0a744ff825b1802094411a42fb828a01c41df84f90f0108d61198ae9013225e20d5c0e906b10516038819f078213fc27c81450ea61c340cf822d09ae13e427a807107820d74104824b03560efc2748235065e13541c282fa828b135c27c84f500e20f041ae819f0412092c11681ab077e13a411a832f077201cc55386190bba0ff40a283e90d920bee37682fb0dad092e03884d7033e08241dc8073154e0f041df84f509f21e7c3d882fb0f6e08b41254235848a13fc243842b07ee304c2eb85dd13ea182452382350a490cbe40487dd05f620b20d5c1ab0aa50cb621385d885f7319c5a18c5f0ef62bca125c19f06ba109c27f84e909ae134c1254293884e2812104c293041213e43f54293877201c2125cb610aa6094c30b83550b6e2be2104c19f00e213fc1ae84f90e1e30343a9822b0fe6185c2db83bf07821f943e1829d0df20c2424e82e50fde094c2138b6083572b0c571412d86d201ca038c24b033e01c4096807306ba13e427481ab04121e5457d842b0b120cb431886190c2e0d9426785dd0b661e041498b150ed9082619784ae835712bc104824b033e01c4096807309fe0d7427c84e909ae186430b85dd0bca16cc2db833305f60e841e58427091a104c30287b1074a06ac5008a9287971edc4018471061e0e9414b836506422a7416043a1848a2b8c595880285f70ccc30c85dd033e01c4096807304120d7427c8b1505f62b8c0d587248667067c038812d00e6082430c85dd0932134c30b8b4906660d7427d82fb048a288c211878e866713e426a8b1514921b5a17dc20909f206ac3834209894e067c09684ff06ba13e42698209045a1db419985548413067c038812d00e60e9428a41ab8356307c07d8b0f044e186c2c286170b6e18642f2819f06ba136426982fb0ae216c4104815915310bee26a8385033e04b460f80fb161e089c30c85dd09fe0d7427c82fb149212645e887d685f711cc0c28b9f183e2c3c17d814507fa192c1d087b68357185c0cf8071025a01cc27f835d09f2134c1e58423084e1bb45a486d718ce06ac36443cb8c2e16dc30c85dd07950cbe27c835d033e04b40388073065e135c2a8822b07f515460cf8071025a01cc1ae84f909ae134c2b28aa70aa1159630c85dd0c2e30bc571882d18ce128419b880887f70cbc30c85dd07f6154461787dd00fe1bbc6188c1e8aa330343dd43fb89fe30342c787dc865f185c2db86190bba1cac2158c2f0c0a1c1c58a87128497067c038812d00e613fc1ae84f909ae0e6c125832f074628043dd87dd0e3e)) (q (ReplayFast.packedGroup 6 0x210c26788468a0321f41b6864110a2215442984cf85a2133a27dc4f50c82136c270835489f32104081884e89eb0fb413e413190fa0f341b6886500fa218c16881311119133e19f83c9049d04c6431845f10fa0db422c82e90c82219c26d84e1009a0144098835510d20cfc12744c1898221f2266c0511119130604f86f111190dbe07b812e85730ae41b7887d098210521b7c87d06de0f361e6888c86df01f443e845908be0fbc1b682eb14720dbc255c4ab11120b44442436f90fa19041f78a3909c2136c1aa84af068e093c1e283ed10fa0fc4516824c849f21f43e2824f0f950d1e1b78347067e0d0442c434791060d1c42d44af81d22d1a15cc4af00fa21f426d845908be13841f78873109a0ae4175886d14720b4c435864110de2e441aa833f07ca1f12260c3ed07e2017415f8b2117890ae61f683f1050a0db401388710572043c41f44af90fa02bc4468051018d12ae16982d51101125e26d84e1092700cc01b835a890f00c459740ad815a293a242c09f145111ae04c8a28884f109c212824a87d3013c09743ab81322f6a127c3ed07e213541d5824e86db0fb41f8885c80eb01d4449435386860dc203ac8790822221a001c00300e90a26144845309aa18dc543428985120fa44494289890a11ac1a983ed07de05fc2208289051e0db424187f686db1a3c1b684e308c2088c3cd448586a6083c3b3428987da0fbc0bf82890881120e4fb885688d70d4c23084530dea1d9c0cd819903b21084233c84d021a20fa210c0f517390d4e1a98874883b05cc0b2435386a60ebc0748b9c87d7013409743538cde0d4c26d845909c6114c26180a707d62b4c10343eb88a6116425f84c3051a136c1f683ef09aa0fac0b980f70a7611021f5c45907da114c1f784c3097e0a3405381730ada11021f4c42306a6136c22c83ed08a60fbc26a88290d1e1a3441a8427107a12f425f89250a7215bc0548aa8875f0fbc1f98ba916dd0b2e14782ca86a70fb41f783eb075e10ec1a9858b0a6a083c144888f10fa033442b83310ea10ebe1f583af11260fa456683af07da10741f4820f0ec110761f48a7310ee0fd4320887c87d70fac1a9840f157e0fbc1f6843b09b6135429d8415082f0f5c43a441588be13841c8440f87da0fbc1fdc04d009610fa1f5c3af09b6135429c881107d30fbc1f4842b084a20ca1f4c3ed07de207441343d3895221ea1e5c09f17b50ebe1d7876507da208c1f7882f041e0f2a1e7c3d702650ebe1f684db07de13541d7843b06a60f3c29d43af87da208c1f7882f09b613541d743cf851e10fc43a804b025d0f3622f83ed08a60fc414282c7049d0f2e125842710210f0e05a8ba0875f14e4125842711250e86147843e863b0a2c18e438b88ae117425f4385851617f41c5436b85162a6a1b2c07304690d7600a816304d10d262288bf0866f10dc21c8054865f23dc16a89d8862f279c4ee82d111fd0ace2498c7285630a0414582e484bb127414e87590981096e2178c42804b0094513421d85620acc10e825b04ba0efc404425d85ba0c5c56783a709ae153423e83bf0da9096e10e883b10160ecc5358814843b087428e86810d060c8c0e6832f00021d9210ec323043a096c4fd80fd01fe0ee4332866710261fa4527807304ba0cce2788aea84b708741dc83c10f9d087658a832307820ccc19b867f0fba27ec12d80fd01fe293c1a4821d06ba0d94128847917461014268436593f603fc14e867f06462cdc5f283650ec5052e23c814b14cd0d9600081490be50d761e083370ddd0d264fe86ee866f0c8c56783a7147e11542a680010e8d0cce33e8acf0c9d0cbe2688c5504110c5e1df83b90ff10b761df83c10f910ace159879485b311fc31942b385621e5c15983bf0efd0ace15983a705621e5c50183c10ee50ace158879707721e12158c43d05621e141d983b70efe2ab43b942b1887a29a43ca42af949e000427383291606005a149c33f06862522125c25d04960f142b1425d84960ee41d983b71072201c55687da849708d412583a7106d094e60384010839092e41b824b1072094c6028aef18ae1fc4127881f0f7209141d189cc84a70efc1e0880714061f6a125c24b08b629d2125cc05072228fc1ca84dd100e184428987db105609bc12a87290fb62b941de8ae6846b1d6c40b86e10db908be28383bf0ab105162848144841331241cc41ad8a0a15620d0c4dd0ab5067e1598449056106061f783ed088105162478416826f307c0e38b3517322b82061c4210f061072000c1a10002134c30880c3035a051400040c3833e060409b800109ae134c55380730186127c1d9822e818704dc0cf81810002135c553807309f20d7426986110fae109c06141ad833e060409b83650a0600041ae84f909d2134c53682090c0606b2104c4f90f3d06860008bfb09d20d740cf8181026e0d940d082cd000213e426b84d3046a01cc12585d3154e0822125c365160e06b211ac4e906ba067c0c0813706ca0b34281800109f2134c1d78981035a127c117c3370b9a0e7c5a7420989f208243db41ad905a06843ee4137835a00040cf8181026e01cc27c84d3046a08bc5838802845f00040cf835d09f2259c289882d085608ba11ac611160e1f5a0d6c19f030204dc039835d084e103c00084f909ae134c0d6822f154e29b43d885d3101108be00084d30c22) (ReplayFast.packedGroup 6 0xec627c86e486d70ee44c64365887a1aba1a2c36507720e7c1e885cb13ea0d121b2c2f905ee1aec50586c4868b2cfc34e412d8dce0d141b2812d09590d161d38a3f08be121c35441e7838a083c0f3433f80a22c7219ac17902fe079a0c1c18317b108ee11d824c864305ec0bb8192803f0c8c00f430d8d2601fc35a42e987da13cc27342cd82ea078a0d6c48d035909f613e8544857f05bc61f4161893211bc23240d782c210c4335401f9686296c0b9816304ca146c2508c41089e0d5462f80d701da160c1b582ee803b01e403d800b1689006600c801d003e006c48d889b057e245a0fdc50f06ee2b1a0cfc50b0a75053e0518318822b0174080407180e204540a7819f08fa18aa0cfc3a70a95053e0a78bdf003a007c00d84ed08aa11f423784750a2a188431384ef07fa10942eb85df074e29a451f89f50b7a16ec31786251506067c2ec414f8c4611f427641158d0a0cd408a867b0c5a01c41bb86610a120df41bf861d08e6053c328826d04aa07ec31c82b30b1e06dc25f84c5189e126c17886490d160a441dd822b0ac226840d1854285670c4c0dc84c483f718741bf814f0ca2195c1bb866106420d842118439066e0ba42c488df09361a2a0a7c473061a0cdc55941158cae01c400f807d003a006c31681150c3217741a286710c8607ec0a7852906da247208ac3770cc201c408a833f0ca1045603883770cc2142432b837d06fe0d84166825504da0acc08a85b50b3e0ec2159c657003e01f427484ef0ce2190c0fd852903b60aca1d8c3bd14810cd619a8684868b13bc2c6433f8c2a1a2c1df8a82867317bc5288a1a866b2ce432142e9891a09541dd85c08567007400f801b1232100c491425d8a1e15aa0cfc33f068a0ce208ac01f00360d841bb833906421982056c4f10a9101c633b807114d6198a038c071073e194a038c0710cf219dc05686470752067c32683b5022a15f42c089f50baa0acc33a84cf0ce60bdc1e84115822a197412e8652822b19dc05686470752006400d8323022a282212ec19f0c9a01c433c801f00360d8c19a86070b69067e33b80ad0c8e0ea40388679003e006c501865d0a0e0ec43298363066a16d44fa8a6f05d219ca056c0710cf20fdc33a857f0c9a13fc15283c50cee007c03e8019003a194c05685b90b7617742d2860b07fa067c552866d05e20be421184f708ea2834339823904b915fe00c801f05e60acc51e819e87ef01c433c867707ee15fc2e7861909f219cc63a865d0b32284c32645998032006c4fd811581f604521fbc6770032007400f85dd0b4a067c17882f905e619cc326846f093a12f4329843307fa19b2056c01f003604b419a40718cee29a433180ad0cea01c4339846f0936287c2a38c5714ae19b432984d30c8e197430886b10c9902b633b8a690cc613c4594850b0a8e287c323861108a219b43268a570ca61ac432e40718cee29a4331801f003601c433684f715de2b041cd86470ca611a417c812d187a2b6c19a40718cee29a43318019003e13ac1fb842b0bbe16642ee85a70bea182461680710c9a19745018b7d0736191c17c819e8047008c056436b80460daa1e1c02307850e160118384866f008c19b42af80460aba2e6c023170d113e011844e83ab008c0ea45c780461d12131c02304c5171601185fc8b7f008c54f45b380462fa22d8c02317c916ae0118a968b47008c5d8418b8046062a2d0c02314390c9601183248b37008c54442138046084a2c7c0231555162601185f88b07008c52e45778046296209ac023026915c60118a20802f008c00b4055804601522b6c63f15b9061e0cc8187030a04022a1c14514a2317224fc49f02c90c9e011828b151901a6034854283a30744193456980022c6a2b3c0011621078e00081e283d300040f441e58002079227ec00109f9159607880f30a7d15760008a108ab311c45b14555800217ca2a8c0011431153e4be898d024e2362182ca0718690ba624e830508e20a5c1d48c2705820bb41748aef04f90d6e01b80330646143c1ad454d92820b444a1454586062b5c02c82ed02bd150e011818917c5079e00081e68a4b008c5de408d803202342b4452384222da202fcbf700ee064402f45158cf611f431444138826178c16b44cb8046137429b8bdd02fe2c321b6c0f306d90cee0538bda866b0cec26583348a07008c02a8a9702fa14e2280c46d08661022021cba9040d008e011804285730ae447688ef059e23aa27dc0010c69011e24e83091465010e021804709f60704614861e89f713ec23780230a022e7c0c2863a8a03008c30f44fb8046191227cc46f09eb13c42a3425b8932096a267c46f0a89133645d89d5055227a2159c3b50565130646c8939022e2542243c51d0002071461940238002071401143cd82e60a0c20d843e86df08b437f436d96b600040ed42d58efa0eb215cc2b9138e0b444e242b985aa0b4c4e1402180420fcc1f88486849f0f6443a40ad806602b203ec07d10ea21f442584cd05cd04e6053812e8263129c21f4109813e0dba03ec87d08be138415c807d02122e5c1cb410990c2042441f407d857201f443e845908be13041e6864106da13d417484fb026222345bf8139078a0d1c255824e8273013409c43d391260f4c445413190fa01f41e684f5026213ec22f836d08b20ba427c887d06da19042808103108a)))) (q (q (q (ReplayFast.packedGroup 6 0x49c466425787720d92068c0dd01a105861f7816083870ddc12e41c189ba0db20b7c16f093d06ce01883c282fb123c209411f933a255408f89ac82cf160c4dd415784520dba0a0c45f08b20baa09fcc39155e0e5209dc9e7036626b2084c3d30afa043c2bf40df925e043c45c40b787e20fbc22f845918f5016e04b82d900b5023e0d88698811b278428a406f8392055a02fc00d028217da029c951127204644c6401982ba006402f800501ce014c30684c080a7014c00c80f317ea129c28985530af2017e02980190aae03cc097405395aa006422c850b06d9006600c81091756163200cc4a7016e04ec029805f0a260aec176808d05020a941cd80a10212070c0e0801902ce05f40bd80df028e0f14276898504ea023a02fc13b00be129c037405f8276129c05b813f15aa114402984f50759014e084827b00a60c34197405384f602dc09d80a10212129c12b86110946014c26d805f07c5014e164805284af129c17a825684f702dc0848615063904fe1bf80a1038205ec13d413b821202dc25382c5027604fc14c413b858a0c5c1978bad065e128c18b828b016e0b14084813b0a260bb414f432f816e042418ecb7106310c5e162810904ad0c365d68256827f0aec09f429f853e01da162c615016e142c56a84591662042425382c5062e0c342bc852f017a045410d838d05f90c5e15d8186861b185405b8b7102121302162c0b7061a2b5422d8391065610f408a4109821202da029c51300a50a1e246832f062d09ee285837d0a0614140ccc4d9040d023e2468039011e23620afc11112290256047809511c504ee09d80a307c502de25380b704f6057c07685170ab618441c382870331057e25380b700de057c16280b7037e0f5414cc4a70a260a62162c27b02be0b141f1830315960c6649c898d02462362033c8e3135a049c4ce4053811a014c03342f585161e3213dc4a7016e01bc0ae827a85930a2c1c4427b894e02dc13d828b0aae0c62162c0b7037d0a662a9857884f7144c05b84a70aa6057c2bc425787c606fa0afc0b7012703dc2ab812e8123024404989a6827f0a2c1ea8388816f2b7456a80b7094e18540cc813f02be0adc28a415f816e2b540af83a5016e2ca402b875c8333116c22882c9058a0f5412b831c827f116c228813f04ae10142a2413f87ae0f6c0af40b7816e04fc5d58bef03322254086889e833303dc5ce418787aa0c5209fc13f0c2a061c53484a7062a0bd44c24187827e2b5422e8451094e066434f8560827f09ec147838307ae142c05b8ad508b214bc05e8bab08a2144c297853501ee129c0978187180a0fec6158b6b081a04fc256427b8c2a28c405b8bd701ee2b5422e8451026604bc1eb804b03320a64274815704f502de56a845b016e135c1cc40b7816e0c341eb8ab88a070dfc1be8502855b25844968103116d02de30a825715aa116418683ad055a02dc04384c0861b2b5422d839485eb0bd40d8896e84f70a9c186827a852b0b0c23d8aef058e0a54126458d92a2041448a444f889e254223fc47f033112a64a5893b095225122c1c4a913810b2622882c88a07140c01f81c08b032d5c4b7457f915e22ec25488b28afb15f448f4389867e0e222bec931095224a21e9c9e5135612a44f843a1894e0fbc1f683a107a515e6512896e8ac3229408689088533301461541e18586003c14c8b16839307940e481e08abb07140f244ed805613b22abc04d00920e1a2a9c28f0886013c1c3406f80a601bc1c3449f827a127a2a2c31d058902de07680b687eb05f41fa454388a611840cd419180c201da0c6c18d032211922a0c45308c2066205bc0d90a2e02da292c4551649148622887568a2b145444c811312211456088810d11510a06140826c89ff1ccc60c881a89db00bc27640df89fe240c06f890a8537129c34d82f70e6d019e04d8083010e003c033826b18fd023602c828109460bac02c829b04d5020604685790101141601a817100a913fe07180dd126d0fd601883f484f723c4480812d11b509d613d89e904ea276213dc27b04e2277a1fbc51107ed13de08c89ac84c7098c12044ef83621a4a17ac4a70e020bd438244ed8052231a068c0ab01a113a62798a0c897f0d0c32f440581ee2efa128c40504a112ee4c98169133512b629c820707f604f4206449b88a22b52156ca6902650a9e156849b116e0a9c458449b85520aac4e742ad939622cc15689e4891b0c5c16982cf11e911d64c581131159113e4c58107122910c61bb83e4884b00041f7851b16ed100e07a80a70a490ff605484bb051a0c621c1c0f707050bce17986c6873f0be41cf43f5813601520b9c03502e601521c0c3810a810f460868912876b0c2c18380548703143c1ab83810a6e09942c543b1914e043448642f58e2a0bd4385439f85ea1b0a1cec50d087d04b61fa812c8703143c62c853686cb0edc1d987cc868b0ee4290412d8dd21aa40008549025a0e9c36c412d825a1b3211fc49d040104b6374839f025a1aec1d483d1044e0d94375823f0da6280c1a286c50dca318426786e6825b1ba41ce83d1044e0d94375823f0da60ed430d838114261b1400f86e30a0a0d141d8812c87a31abc0e68b890442157435443b586ca1bac2a983d10dc60ed400f86c4839307240a943f78002083c29c43d18ba2154c5a585570d8a1b8c3738a8b0dc9) (ReplayFast.packedGroup 6 0x9403d80d512ee1a9c1d28c650a2e156c565845b0732135c1e5831881ab0e9403d83e5004a25dc5f68c650489028e3ee81b10e1901ee0ae802580f60f9401283a503220c8c1708311014614741e180d706b21c24007801501aa0c142e284fd086a11b4205814d02ea05442c042e1864631940518bed048b2dd40c440a381460b820c8c9fb17da0b8c5bf818880f7009403d83e5074a0c1c1788309032226341df87b1101208b423483510c321724626871283230c34406402580f6091459c8527074a070c11c8025131a0f0463687c2804b2d9c06a81c307ca09fc59c830b13f6084c5f6853f004a16840c8424580f60914183cac9131909161f28511074a0c1c1858213011a2f741b782e9131a0efc3d887e50ffe09144bf407b87e60d5c03d43f387861d9a1abcb390ecd05f6284817c81af0c8c18483110a3a15ac1ac826901aa035a1a3cc47068d028e5bf80a285c70d5c17183188323064c35540a395720e64051819087e31ab418c42e187320b8426043ef95d20c621f6c98d127204944be4007800e12da064c00701910e7e003839e831b001c0c643eb800e297a18ec00706390cce003833280d7001c03543cb800e2eea182c0070609070600381c08787001c243436d800e0db21d7c00717c10e860038c328703001c5f940b1800e02c20eec00703b90d560038566817b001c05e41db800e076a0ebc00703ad07b600381ec8693001c5e64347800e12ca19cc00709f50bf600382fc856b001c15a42dd800e17fa157c00708c90a2600384e684df2dfc02940d781ae1712127c47116c901ee03d89868487001c1e14135801e00541508134841302d451a856b01b101e61fc80788367001c2438748830707f40c14079812e01e20c0cb7f019a032c550804900160cac4ff80850981007600e811282ff001c29581dc80f720f461087f680f301e403d800b00920364260407d869201f20a0c007177102fe00384d0816f001c575408d89b20ce203ec5610859016e181805a80eb071c157406d8a2e15d201ac4d30701008e26b84ca804302342274007882a008401e887500762f2c0108497000e060401b803500660fbc447885f00ea12fc443402190ea04cc1278417074e136c27083ef07e221d401080b701d201f401181b3095e05041aa83eb04d1008e01180e908be1184173806c816f21d403e863f004201f423084e3044602dc359407d804221d422f84e107320e8435984e30a822db40528a2903c90086010807d10e9008643a8021074a1d7a010c8750796008203ec0e90c1d008627084db06b211642ad828909c60fbc1f880bf004205041378347095601f412184830f8102de2a0854317260eba003c8750266136c27084e309aa02dc00380050411001e16e80b709b60fb41f784d50a6e14ec2b7817f01e2162c00385c485bb0b741f240b788be13841c88417016d0e8622f83f307e203fc2d840b7816e0f6416ec4d509b614ec2078536816f119c22f84e10722138455384bb06ee114c26d84590ab60a241ea80b716e6122c1fc804b11be0e8416e8890895712ac1e088488977105426d84d50976027c514853a8977114c5f683e488a7135426d84e309c20822207c0f508b2114c5ce812f0986103a003c007007a031a0c0c041007e0602008c011018d12de25884b684ef09e413b42b7856e0eb20b5c16b097515e65c7858083a7092c3f181d28ac30fbc14e8b508aa71474103416589ca2f4a02fc05f02c9114620f8aa116b603340288368822731444a8411188a2044c088889c8aa30c241ee454b97da06222a4c46d09f9115e22b8ab48a8b12741a484c2883b106c20e453d9256043445a45278a1e01121b4c32306ae0d6428c85ec858b117c1b4425f858a097c02c405b85860c0402d8b8289a7134c26b83588a070f244b5427784e609dc4e1405f827a017a274c655019a2d6c29e80b0893f2e3424f44ad929e04144874429885210ac38c41df84f2077a022c0cd01962d6c02244a385361a6a24fc18508fa1484292846485370f1414d8b32819303bc064448d802a09aa14fc37d0b55098628d87b3175e098414f447b861e11c416342a98552274a22acb730313062448a4451916e0434496442d978e01621e8c4ff18390ce626f853a82fb09540be42d588460ce20e9c0730fd1063e16a839283130434456414387a222aa001c0a1031e000a040c18903a6050a014c0290101104e22a845b0979104600081e5081b137c29c440589ae137429c416782ce26721b4c45508b60a5c60a416b82d605b44c8415182ee05421b1c3630f460da43d743d38642064c0ec821886cf0d9c4c343c78a42064c2398b810aa207ac09e842d0bcd0f0e288831c833314440cc853a873f14c429584e686cf26341e4898486c70d9c1b187a88237254446c811b12f90d161a287fd077a1f4a1c4c6b9073e1b6a1b7c53f0a7613cc34a415f82be262a1b2c0a316e50cbe0268b22863b00045bb4317862e152c23d847d0a92135c2938474862f0a043fd8819061b0efc4c64281861a262a10bc21705010c36186898c84f710dc13d430d878e261a17ac9631172040c49742d9928e23f44af42c993ba27cc2088998858b00c401b8058853f058c00b41b9836e06e402a429988aa116c2614281842a0152006c00d15f909ee2198beb066d097e12f801684eb047446c425d824a)) (q (ReplayFast.packedGroup 6 0x131203cc37f07aa000c12283d7001201e40a1424586da2dd40e08529048906f613f84370989019e0de8066865329541944281850201ca028c04f00a20e742b2432986520e8c63186a48653262c535813282cb05941c842dd800207b42ae4087810e127416e4241865209021dac4d908190cc628e833085bf29a439a424f849e0b7a1a7c3d5069d0ebe07883d2844313941c68220870b0efc01e402f8af600ba1c1c04b07d10d4e07482e68397072c0f1427385160f6c1c1401b81ba006c015827306a50d8e0c389e68273319409c4187862a061c1a743618656005a0efc07f0362122417b81df076e17c42c885a9148606a21adca6100e90d3e1ec8024867b2d6c55183e4866f24bc08688b886630d642728552864f1bf434886e10ded0c761fc8b3885bf03fc1524105929a041448640bd817a0452158c4a703620ac215fc1b10e21066e51782bf033509664b98971079225d2115c51d0639021619387030362129c04281958ed21eac0c2847d04b21eb4381822b064e0b7c3d2819516f61ea216fc769026e1ce212cc15d0662096416f87aa86630c9c3d584a716f613bc042425984b20f7c53487aa84b31c0c19381b1078a129c556800b0f3a0c5412c42df864e0064253879d14d20f7c18a82f706c6278a095c07f092204ac16f8423089a2c9c26243278e721e9c26387aa84fb303c5d5815b865627fa02dc27d00b500c6018815a860f00c41834235806208d2012c031004904d60188134864b00c420142178062085a0dcc03103710c0601883b4804700c40114069806201a2168c031064d0b3e018838480eb00c403a42c1806217320eac03103a90ae601885c6855700c42e242a5806216c214fc0310b550a4e0188ba6850700c42d1418b8062062a13dc031064909c6018859a842700c4109426980621622127c0310aed005e018801680ab00c402a424d92da140c4b4407b80f6057a0fdc1cd040d037e06f89ee83f310141c8403d93d60a4c4ee403b88ee2002019c8dd05a2265a018c03b007a04bc01880330631077e24485728377142c59d41ad91c20b444d241a1837a1a84005415b800216cc144411f872a0e4c22d81a081cb12541174095899212741d78ab6812308b43b74085837a002a033c69f001500e611b800a805f09e40ad400b801625ba016c283083a106c246400b8266002c01689a901ca06b448f402d805a047c00581bb127607e401c80e7005d00e600581bb12760d3c1a582890002107c017c91f01c607cc4cd402d801600b40dd893b005e25bc31f891f01ca038c4d4899b069607cc5008bd700cd00be0dd893b095e25ba005c96f012226a41ed89a7135a06ec49d800b069a268c1678271005e0d2c01689ab078a093c4aa863f123e006c5008bd7012a019c0f981fd02d6021401c41b7814e28a2048c36112de00b41ee80a703762b4c49d4085854a0aac0db402d805a26a41eb896e805b06ec49d803306c20094016833d001706ec49d84af12aa26b4596800b0172093404c89ff010900b60dd893b00660d8401283d9134e03a4134863f095e28d40fd88af01220b9c48f80e5003609e44d68361037624ec1e2802d11c60b4c03381f303fa05ac1b881df007226bc4cf82a5189509a60dd893b00660d840128955049f26b40dd893b01d2047417388e2849b047447141fb8ebe2c5425741ad835a06ee4b781bb09ee25520ddc9ad0972048c47141b78ebe22ba0d6cb7f1275069e2a688ca834b06fc1b34041973a1312004c3770a1e002454284d7092614fc02081a506ee143c0048a8509ae124c29f817b16ce03ac2e283e4834b0ddc004853f08420ddc004853f098a0c4418983ef0425010626283110626084a01fc22d11cd003e3fb81ad0fdd002600181fb086e00fc21c842f06ee070c5b383230bda02d40208269001e301408083a7004a2dfc2df80e90ebe02dc5ce853108ae157c004404196ce00fc1848431099203a404c8336807f0ddc1ad400983921aaa001c009000610cc1d28558801300fc1878009074a0f9a004c0410012000c219863d034d0106001830f007e10e402083e506ee028402fcbc30b0101062c783e4807f000c21b8439061e093c04f803f0082163c02a821301d2017c0cc418d8572230419889da80830e94001803d007e31a404f830f04f60c0201fc0030962027c21c81bb052e0632001c30f08e2313c20983a508f60b0401f80410012093400184f3179d00fe1878413074a11ec62784090a22028423884bd08ba069401f84d9036e06ec53b8bf91736148a0dbcc4f061e104c1d2847b014210240db858f145214fa01fc537053e14e2001c03d007e01040014409989e0c3c20983a508f611c416083e706fe0df4204803f001218f400185008813313c18783a507ce0dfc1be81b9082611ec23882c10142163c0ba8409049a003c5c543f986ee006211ac02507c101ce11a807307bd0fce4dc83ca87df00cc56243df8e9a1fac37086ca86af0db40f242618a1e0e8201bc7b3006e0982186c30d0e750d461d380ac861b1ec437086b6860f00941ef42b18562109c390842b0e450ac638e84290e350a3e147841305610b8e2ab819085c3080402c84a118f10916209839883230fbc029406d8a2601b20a8c189091616020a6c9bd136a0cc449040d783621a5a012c3a70049035628884e880f7152c2c6402587ca) (ReplayFast.packedGroup 6 0x15a40e480bb08da01aa038c0e91142046445c404196ba2e54239838080372e746088133070604bc149801b019a010403883a7014e304414a8aef06520cbc084873e80e3010400d812f014e30441c18133173a0a64262845702c219a4220404198220e0c1498b9d007100fe01f8041023a0bd2026c10b020e2272020c8c30206225a01fc907021a228a01ec8d5024624ca00dc12f18220e0c14980350036033401f819f0a7e13cc55e851307f500e635580270e69006e01a8511003613c429d83cf0159006e0668511025e30441c18293006a2e7401c803d00820f3c046853f17ba0dbc1c782e900360fec026820908320f34101823304e2009c240404d8a7e02342888199040a0f340b182330482093a00dc53f02660e0c004842f095e066400d86aa808330441c18293022100f609983a5022100d601a813314ca00e60ea8734806b0e0c10c803502660d4439a4035973a0e0c10c8c11052600d401386aa806b0ccc1c680ac8067061453d8185004e1d7c4fe8133013e1214569821b0066081c26e803480672ed409e8032806b2a9c0994033858a01e45534027804e075401983cf000a0622019c525004e0e440e08110804f00d42928521008200f40c28ab1032605541118a2901320bac6088133018a00cc5fe855f08fe127c10783ff002a009c01c4041830a2ac40c9803d02aa088c0628188807b1604099803500662ff40c281930abe11fc24f85250a422ac429f808d17ba05e41118c11087e14341aa836f007a12e4175403d954600e601c80a3001500e61ee803914960f043b34039832a002c01c8363055222e201cc21d07820afa01ac033007214fc0db8039006614fc0198bfd030a157c23f8ab10326055410f81f3007a0f8418a8035062d00f60c2847f093e00f201cc03317fa06142af847f093e14942908ab1032605e4146843f0072013418a837b04ca0102026c033030a157c292847f046a00e6146831f064a0d3c5ee8390806700e4019403d804a0eb2019c03d006615a40c2807109be087c0ff893d0b0226c45ed809902462392019c193156207ac0c2807117fa157c23f849f0a4200cc0bc843b0f061114165851918220132019c1850abe002c038803d156200cc11b89b10a360ac410e4071807a064c5588071011607ac20f81fa8117064c2928c1f02920d5403cca15054a0e346024071807a06142af849f0a422ac40c9856903d6030c21d83d10065013611a8041875a0c5a01ec1851562064c0aa821f0abe148401e81f5030a055410f81f1018500f61d781851562064c0aa8223043e0c840fa803d01ea08640eb803f026628a4053838d07b900fe09983d7022100f655881850326055410f822303e607d429285210632064457286ad009a2e3c17280010786034a019c00b046e26ca010c30d077a1e8200dc4730335000e0208003145202642644003808203d4097803f0082029404c807907b2026c2628531001214ac1f9851f085e01c40da86fb01162af40108003007a006c1de83c1074e203a00dc4ed08460f144ed81a71182038405080ab01e206b400d8169006503c64d089d7132a05a413c83708157123c12a85ef11e629140908617045d02861e289db0d2a063413b87e70e220dcc12a81af134100f603c8abd007a0e9c3f0403d80f2002401e83bf074e1f2a01ec041014a01e41ec84c50a62002429583f3085e06d422b809f007a157c360403f8082029404c807907b2026c2628531001214ac1f9851f085e01c40da86fb0116012c55e80f50042000c1e2803f0fb20e143e3403f807e1c9c47c8804807f13b428f83c113b6069c46080ab01c200fc10781ed174a063413b837303ee0d0c4d08169132900fe1e0803e8137010403c83d9014a027c26281ef073e1bec22b820f03e207ac0cb838d044a1a8a03cc07906260f7203cca290083050c183402180420c1c1898311042e1952010c0f10caa05fc10a82ab0081003e010839b000602140078abb04b610bc11c809b0a7e0dfc1be80790a0a0c4c050409b8736003c12d8abb0a1a026c0a18b6508e60bec264812b009a029452683e70a6607bc144412b82862d9423988be8137003c217825b098a06f411f400f80420e6c267800f157a1fda007c39b01360e6c26780210fde00243f287c305aa0e6c2678021001e04ac262853f06fe0df40dc86ce801f04ac1cd84cf001200843f287ef0006021417883090f860a4412a848f157a1fdc1dd817d05ae108c2d685af076a291430c8145001e05641138b6882570e6c267802100121f943f78509157a026c3fb87c3077609540a1822d001e186438785930b5e1794095414386260c4410940a181420a9a04dc009061212740238551180a0a3c135407998b607e2010c09b02860df41bf81b9173a000c1cd84cf00f200840ba852f0a5210e40ed81c90e8105d6001839b099e0dfc5ce8021076a0914134817503c61d02122c40500060e6c2678413072e2dd4208874080430dfc1be81b9073614b40ee80208287050c04d858106fa14d4262823f8626084a0a1c0030736133c004809b07b6131414c8bc30a520e4427283570e81026e59c839b099e000c3a040798006101c1cd8c051856092414283dc80bf0e9c55e83d506fa0dfc004805f037201e404d8ac9101e0ef43f0409b847e0a741fa809b17de0a7c202839880bf00241eb83d500be))) (q (q (ReplayFast.packedGroup 6 0x129c0d04095812a01d2004c00900e9028e25380a2800f001c03a41578a8a01d20a9c55f00e9051e1e3807482870fac03a4047808e01d209ec2b300e904de26480748253129c5ca4113894e110a087c42f00e9042e25880748213127403a4107893201d2082c47300e9040621b807481f7129c25240f3861e01d2072c4a70889034e184807480cf034c07283b900ce043a04bc51d07860c8c04b80be81cb10f408540d3887a042c1df8146818f0bdc1db82da817b0f6c0b4408b8542090202dc3a50116016a058c0010466040203ac0750786050a03ac0c7016203ec08380ff01fa08740798229021208c4069850701ca186430b861b0bca16dc2c281290226092c028814300ea04dc28d810502ae02f419684eb15a1044e05880fd01fe14440a1807500a104260798229043a26fa058c0c70162307c0a140bf86ee02fa080c5110b0e2ce404e83f2815f0ef4084406385da018c1d5811280c71ab41d582ed17de018c0578101004e04f4002802502a609345cc823704b104f61d582ed08e904ee5f78026824326fc47f81211291035606a83a3027902060bc808080430efc01040e782b6039a049c09302660ddc1e18c228127024c1078034824b049409d40a5814e029404c854482eb0c8c264809513f61474031846d015a0c120a4c3c302b5030e22d84630a3a0d7c1ac837506360d7412940a9830a08ac061814904f500f616c80a9007904ae0d8812a822f0fc4029409f92c6252408b88fe80c30134227809f00ee01841ca416f926a048c46b404d809a0ab20b4c53b064a14da01cc1c706b500c61b080308023004401c416380221d720b0c0110e69028e00880a282b70044564415980221aaa0abc01107a10556008818e82a7004436f4151802213fa0a7c0110ecd051e0088712828b00443ba414380221d8a09ec0110fed04b6008878682570044396410f80221c5a086c0110fad042e008872e82130044407410780222022082c011104103ce008872a81cf00443f040d580221efa069c0111075031e0088794817b004441640b380221d52058c0110ddd02b600884fc810f00441d6406f83e6039c2ae404d809a241c08788a280cf14741e18323012e019c501834f13f60f0c28e8045162a10c4037405980b20d3418c406f83122dcc245857880cf019c1e1851d008a2c54191822d012e01bc21881c3030e09fc0a7851480df0c8c1e1851d012e011458a806f010e25f418c81f302a1025e00d8379035501be1e18b15016603c404b801b01d201ba04bc98d0226254404b8274810f2b64540857880cf004428e80090646021c1e08067099227ec03180950a920c12043c00900220f0c228851d162a0c8c3a78741010e03c44c6801b033a06aa043c0b313121d7c29e4067802206ca02ec05d004d015e00886b280a3019c008ca6b0ac601441dc83b7010e29ac099805700221d2c5be8967062a0a6c4c2408780a2015c008810707660edc3a1405194d601cc27c805080ab0bb455c405180a229ac0088087062a04cc02b80ad09460152056ca6b00e6126c27a405194d60044043831500e613c4099805700a2143c05680bd0162128c25640bd94d601cc278826100ae086c39840ad862a128c4bd408794d62ca4039405580aa260a02bc3c3010e000428b8339038a0cac02b8b31041e02b456a80d3040e05bc0f34057810e29ac263813300ae01ca043c3c314d600442638c57062a04cc02a89830dc20e2404386b505ee1af2056c50b0b3a07740dd405584ae0d12028ca6b044e0af40ab801105822b94099854e803b04cc029401194d602b409983a900aa0044039801d154200145ba800114d6151c1b3846f067d00760288a6b015a015409983a90dc20072028c05502b6032a008c05509e213e406a820f002213e42788055017a031c50f80510a7502f6195824280230154535859d000a03cc1a481cb0dc2287c4fd81470021015605e805514d602b409983a9037e2ecc22a89fa80ab0154535813300f50156535813300aa02f60ae80ad017a08cc199838d03a902f628884f114d604cc0848157020a02f41d8410984420cca02bc1bf00ae074c4c340ad94d604cc50180ad14d606fc140410794d6158a07cc05700e502ee05d8c0e81e30dd4608802481c310cc02f8078817702ec05540d38a2207cc1f985e1028102ee27281cf01760ae2066c01704f6098a037c0b307ae0da2008c153002201ba062c38d048502ae28e83a08153046408e88c881430ad41b2409d869608aa04dc38f055d02365518180810f0be4179405586ce01ca025c1c7009602845a6809d00aa02a404680ab068e088c04d834f0199015604e84c7169a028402581c700021604043838b044603140ec8bff16f201544c78965025a25fa02ac28500aa0adc18b40c58b0203142a58316810f02742c0808703b201ea02ac31300a9021e25a8087013a02840e381e901ce0c62066c3e1062d02760538a29067615a2043c09d010d0316189831100a9030e0e38555044502fe0128a3e8157071c054808d188d028600080be81370e3c18b404b80962b740e3804b03ca03e40f48177059d012e079809b059e071c17f804b01e6028414580550b01028604682d0813714441b6408d82f60b3202ac20b041a015201ac0f50069022e58a829d074a11dc3198303058e091c176823c80f3000c29f406b83ca) (ReplayFast.packedGroup 6 0x30441e183dd01ee15b41c340018002008400680b102c1000601081610002003401282bd0032004c0cf4021801600940078005087a00843af863f004e0cda010c00f01fa002c608800d154e135c26e80bd004229dc01c802e8023048412e88e9024624fa006c0250016003c257802902c200040088383001a004e007800b145207b4053838d006500360b081c5001e0034036823280230094005800f095e00a40158161002600141c18c110272015c002800b0ebe0af431f82491632039401683d7071a1094008815109990046008808501220532016c2a70022037a015c161038a003c006800b00262a9c1d284dd065600c41028115182206dc0f04029802e0142012c00b078600541e1817d16cd002e005802506ee08d2012c01f0017002c0028ae5001d008655383a5007608ec161400b80160c62008c0210619002e02e800e800b057401280050022003c054802902ee002c31f812b0466005c0ac8169011e035c2ae8093018100a60028011004a02a40bb800f095e12e414e8383182200a41a7830b14520592014c113095204940b34025800a007e1e18015804a0582008c0d300220c1c052812f0052056400781090052034c00883070c7e013c07a806a802304dc007800500ea155c5744005801e004400283f6802300b401a805f071a007c015837f053a02fc0b08b4701fa03fc0028511039a02dc01b8533040e004425481710252010c00a82e0806b00ac00f83e280570014016834f050628041088404800b00b41be837f000a058401a834f005630141274035853a007c05f802d0a5e14a41bf800502c20f2c1f1838d05fa086c1f64005805a001400f8035018a0f8a01ac02d069e0a0c50084e5066900b600f823480570c2c18081730101007e00f803d02c1007e14e8097001e00fc1c6802b070630440e684af048600d429f801f005a011a01fc00f005603f46028a011406062c26b84dd017a00fc29b402b86ee0f5c602802a807f12e403e401f839a144414e853f17ba0ba4098801f094212bc0168174807b15b4007403381260f72017c0b502c1004630a80cf16ce053c05983bf131a016c007875f097204dc0bb8010805b14440168206805709cc07b82e705c100a60828094803b007407c8178803b05e421e801d063a0b7a00ec179087a18540968145064e077c2248447089606c403f81a90b2a031a007c00f0052046400e802b05da0d4c1d58099025e01c408189048057003c0148119023a233400e80e918220e0c1498b7f007d00a600e802901d22dfc608838305260bd2014c09f003a0bb41d582f4801f003c4b1402781ce056c057400f803a30441c1800f01d20a4c5ce85bf06a62dfc00d88d712b6241c00588a3024e0b4c4ac81f303fa255c4a9816b01c6068c014827912ba0f5c026400f82de007400d800f07ae0d3c1c182ed01320eac2358041025e036c4ae800b126a228c4ab895b120e0d0401580d102da00ba007c01d001e026409f400f801e00f400d8b85023e30e40a480d4801f05840138159002e144400e80c9001e048c49a400f8a3e007400d88c5117a00cc01e800f02ee019c0d888ce806703741e2834f07ae234446982790682170a013c161039a007404c80650105007600d8235003a046c260802703aa0582013c0ed000202740ff83ca804b005c0ac401d84de015200dc1d5003a006c1cc832b064603640758b7f0aba058200dc13300a600945bf829703aa05841e180d9165a0124162801a804b02e40aa401b810e145200bc1cd004e061411180fd0036011400d81cd030a088c07e8a6113fa0164044806f002e04141d280250ae20e342ce8319028206240568077080204f200dc1cd030a088c5308059011201bc00b8105087a009c6118c11070605ec00d80e9011a0d3c1d2809b178200cc083819b02160cc41368287021a039c164408d804e01bc0bd8017014203cc1ee406f887a009c0374017887a009c00b806f826601860b1836b029d0116065815e802f01640138017008a018457280b500ba0c62030c34f067a04d42c68b55182205dc133800b050e028a022c027008a2e140468060808b301402c8ae501fa093c02280b5046a02ec18c404589ae2a9c0a580ac802f01644fe843d039a009c28e804501560c8c58a80ad002e30141c9814b049d005e58a8323039a02ac078806f071e0a8415181d1002e060c061406f88f20c8c1cc859714c2052c2b880fd01f609440664059839a016414e805b01de28fc05589fb069e02b403780fd01fe052c12f40ef830a050c02c80a9016b05dc01940a9846a09f417140a1803603bc024806116e6044202cc0a100b204cc0d2807281430a740998117014230e405a83908143021c0998117004e107c15d80a880b327ec0998027030a01bc18c8163083e02a419180a100b20d9a054c133031101be176813a80bb2eac11a4027804e01742108b9d01de15a202ec033004f009c0c28c1f146e2fbc18c81f316fe15a2013c185146e307c02e802701520bb403783188227055c10084a1022502d605a84d7071a02ec14040a181422fb45e4417d81d2006a0bdc0f7003505d617786ad05c904e6253813880eb05d403a40a5814a01d2028c4a700a105e64bb807482ef129c60b40e181c201d2007c00f00e9012e02580748007000c03a406b80d601d203cc07900e9017e02f807482d3)) (q (ReplayFast.packedGroup 2 0x12bc1d2875f071e038434a808b02c201a40038199028e0562008c0150016003c006838d0c7e00145eb83c3095e0b74008400d8002002c002800f070630445eb800d014e0f6c07983650b7e004c03c802307fa0e442b6846302a60562009c179002208cc00b804b02b10036006800b02f60f72006c00b001e) (q (ReplayFast.packedGroup 1 0x18c18c4003800601cc1b3801f037d000e00e813300c2031400d400180160044007856d00220004005800d07ae01e40808009000a043c1368003001e) (ReplayFast.packedGroup 0 0x5000204cc0af807b000500165bf80010266))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17136 : (runProg 6 (evenMask 217) (s17136,get4 s17136 0) p17136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h64 h78 h79 h87 h91 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u14 Z1503 14) 30) 32)
  have u26 := (R u32 (R u30 (R u14 Z1512 14) 30) 32)
  have u22 := (R u32 (R u30 (R u14 Z1514 14) 30) 32)
  have u62 := (R u32 (R u30 (R u14 Z1516 14) 30) 32)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s17136 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z5808,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u91 Z1387 91),Z2601,Z3858⟩,⟨⟨Z304,Z6630,Z304,Z304⟩,(R u68 Z1853 68),Z2805,Z4718⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z7036 u64 64) u128 128),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,Z2052,(R u57 Z3001 57),(R Z5247 u87 87)⟩,⟨⟨Z1023,(R (R (R Z7473 u16 16) u64 64) u128 128),Z1023,Z1023⟩,(R Z2289 u106 106),Z3458,(R (R Z5557 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5858 u62 62),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R (R Z1496 u94 94) u125 125),Z2665,(R Z4141 u22 22)⟩,⟨⟨(R u68 Z372 68),(R (R Z6763 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u117 (R u109 Z1914 109) 117),(R u117 Z2844 117),(R (R Z5072 u22 22) u87 87)⟩,⟨⟨(R u15 Z722 15),(R Z7142 u111 111),(R u15 Z722 15),(R u15 Z722 15)⟩,(R u57 Z2086 57),Z3072,(R Z5303 u87 87)⟩,⟨⟨Z1134,(R Z7670 u111 111),Z1134,Z1134⟩,(R u14 Z2363 14),Z3671,Z5662⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6002,(R u68 Z163 68),(R u68 Z163 68)⟩,Z1706,Z2716,(R Z4303 u26 26)⟩,⟨⟨Z440,(R Z6898 u111 111),Z440,Z440⟩,Z1971,Z2908,(R Z5139 u22 22)⟩,⟨⟨(R u65 Z849 65),(R Z7275 u111 111),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2196,(R Z3104 u128 128),(R (R Z5361 u26 26) u62 62)⟩,⟨⟨(R (R Z1233 u87 87) u96 96),(R (R Z7796 u64 64) u128 128),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,(R u15 Z2421 15),Z3721,(R Z5708 u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z6234 u16 16),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1803,(R u117 Z2748 117),(R Z4613 u62 62)⟩,⟨⟨(R u4 Z555 4),(R Z6979 u111 111),(R u4 Z555 4),(R u4 Z555 4)⟩,Z2007,(R u121 Z2942 121),(R Z5177 u22 22)⟩,⟨⟨(R u91 Z952 91),(R (R Z7394 u64 64) u128 128),(R u91 Z952 91),(R u91 Z952 91)⟩,Z2242,(R (R Z3263 u111 111) u125 125),(R Z5407 u26 26)⟩,⟨⟨(R Z1335 u94 94),(R Z7834 u111 111),(R Z1335 u94 94),(R Z1335 u94 94)⟩,(R (R Z2503 u111 111) u128 128),Z3784,(R Z5752 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5812 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1394,Z2608,Z3862⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z6662 u111 111),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,(R u68 Z1860 68),(R u53 Z2809 53),(R Z4724 u62 62)⟩,⟨⟨(R u30 (R u14 Z660 14) 30),(R Z7070 u16 16),(R u30 (R u14 Z660 14) 30),(R u30 (R u14 Z660 14) 30)⟩,Z2064,(R u57 Z3013 57),(R Z5259 u87 87)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7483 u16 16) u111 111),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2293,Z3491,(R Z5572 u29 29)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5862 u62 62),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u32 (R u15 Z1561 15) 32),Z2671,(R Z4173 u22 22)⟩,⟨⟨(R u68 Z379 68),(R Z6789 u16 16),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1937,Z2878,(R (R Z5082 u22 22) u26 26)⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R (R Z7162 u64 64) u128 128),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,(R u121 (R u109 Z2126 109) 121),Z3086,(R Z5307 u87 87)⟩,⟨⟨Z1153,(R (R Z7681 u64 64) u128 128),Z1153,Z1153⟩,(R u109 Z2382 109),Z3680,(R Z5669 u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z6090 u111 111),(R u68 Z168 68),(R u68 Z168 68)⟩,(R Z1760 u106 106),(R u53 Z2724 53),(R Z4505 u62 62)⟩,⟨⟨(R Z490 u106 106),Z6913,(R Z490 u106 106),(R Z490 u106 106)⟩,Z1975,(R u57 Z2914 57),(R (R Z5146 u22 22) u62 62)⟩,⟨⟨Z895,(R (R (R Z7291 u64 64) u111 111) u128 128),Z895,Z895⟩,Z2210,(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R Z5371 u26 26) u62 62)⟩,⟨⟨(R u121 Z1270 121),Z7806,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2459,Z3756,Z5721⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z6282 u111 111),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1814,(R u53 Z2756 53),(R Z4666 u62 62)⟩,⟨⟨(R u68 Z577 68),(R (R Z7008 u64 64) u128 128),(R u68 Z577 68),(R u68 Z577 68)⟩,Z2026,Z2946,(R (R Z5181 u22 22) u62 62)⟩,⟨⟨(R u4 Z976 4),(R Z7428 u16 16),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2254,Z3351,(R (R Z5522 u29 29) u106 106)⟩,⟨⟨(R Z1339 u94 94),(R (R Z7842 u64 64) u128 128),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u57 (R u53 Z2512 53) 57),Z3806,(R Z5770 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5841 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1429 91),Z2623,Z3875⟩,⟨⟨(R u4 Z346 4),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u53 Z1874 53),(R u53 Z2819 53),(R (R (R Z5059 u22 22) u29 29) u87 87)⟩,⟨⟨(R u30 (R u14 Z671 14) 30),(R Z7078 u16 16),(R u30 (R u14 Z671 14) 30),(R u30 (R u14 Z671 14) 30)⟩,Z2073,(R u121 (R u91 Z3029 91) 121),(R (R Z5276 u87 87) u106 106)⟩,⟨⟨Z1118,(R (R Z7577 u64 64) u128 128),Z1118,Z1118⟩,(R (R (R u109 Z2342 109) u111 111) u125 125),Z3536,(R (R Z5579 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5866 u62 62),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u91 Z1592 91),Z2699,(R Z4209 u87 87)⟩,⟨⟨(R u65 Z421 65),(R (R Z6862 u64 64) u128 128),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1946,Z2892,(R (R Z5110 u22 22) u29 29)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z7172 u64 64) u128 128),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,Z2151,Z3093,(R (R Z5333 u26 26) u29 29)⟩,⟨⟨(R u32 Z1191 32),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2407,Z3686,(R Z5678 u62 62)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6146,(R u68 Z172 68),(R u68 Z172 68)⟩,(R Z1764 u106 106),(R u117 Z2737 117),(R Z4545 u62 62)⟩,⟨⟨(R Z517 u27 27),Z6926,(R Z517 u27 27),(R Z517 u27 27)⟩,Z1984,(R u57 Z2929 57),(R Z5158 u22 22)⟩,⟨⟨Z911,(R (R (R Z7306 u16 16) u64 64) u128 128),Z911,Z911⟩,Z2230,(R Z3232 u64 64),(R (R Z5381 u26 26) u106 106)⟩,⟨⟨(R u121 (R u91 Z1277 91) 121),(R Z7815 u111 111),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R (R Z2478 u16 16) u64 64),Z3762,(R Z5736 u62 62)⟩⟩,⟨⟨⟨Z264,(R Z6334 u16 16),Z264,Z264⟩,(R u4 Z1825 4),(R u117 Z2782 117),(R Z4685 u62 62)⟩,⟨⟨(R u68 Z586 68),(R (R Z7015 u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,Z2030,(R u121 Z2973 121),(R Z5189 u22 22)⟩,⟨⟨(R u68 Z1002 68),(R Z7438 u16 16),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2267,Z3357,(R Z5537 u29 29)⟩,⟨⟨(R u91 Z1372 91),(R (R Z7851 u64 64) u128 128),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u121 (R u117 Z2550 117) 121),Z3826,(R Z5783 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5852 u62 62),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R Z1446 u96 96),Z2645,Z3884⟩,⟨⟨(R u68 Z365 68),(R Z6733 u16 16),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u117 Z1907 117),(R u117 Z2833 117),(R (R Z5064 u22 22) u87 87)⟩,⟨⟨(R u15 Z718 15),Z7088,(R u15 Z718 15),(R u15 Z718 15)⟩,Z2079,(R u121 Z3039 121),(R Z5298 u87 87)⟩,⟨⟨(R Z1126 u94 94),(R (R (R Z7631 u64 64) u111 111) u128 128),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R (R u109 Z2347 109) u111 111) u125 125),Z3613,(R (R Z5584 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5870,(R u4 Z158 4),(R u4 Z158 4)⟩,(R u65 Z1689 65),Z2710,(R (R Z4245 u62 62) u87 87)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1963,Z2901,(R Z5131 u22 22)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z7201 u16 16) u64 64) u128 128),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,Z2160,(R Z3100 u128 128),(R (R Z5353 u26 26) u106 106)⟩,⟨⟨Z1224,(R Z7784 u111 111),Z1224,Z1224⟩,(R u15 Z2411 15),Z3712,Z5702⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6206,(R u1 Z176 1),(R u1 Z176 1)⟩,Z1790,(R u117 Z2742 117),(R (R Z4582 u62 62) u106 106)⟩,⟨⟨(R Z541 u79 79),(R (R (R Z6945 u16 16) u64 64) u128 128),(R Z541 u79 79),(R Z541 u79 79)⟩,Z2000,(R u121 Z2934 121),(R Z5172 u22 22)⟩,⟨⟨Z917,(R (R Z7369 u64 64) u128 128),Z917,Z917⟩,(R Z2238 u111 111),Z3237,(R Z5399 u26 26)⟩,⟨⟨Z1328,(R (R Z7822 u64 64) u128 128),Z1328,Z1328⟩,Z2495,Z3776,Z5746⟩⟩,⟨⟨⟨(R Z279 u78 78),(R (R Z6446 u64 64) u128 128),(R Z279 u78 78),(R Z279 u78 78)⟩,(R u4 Z1836 4),(R u117 Z2786 117),Z4705⟩,⟨⟨(R u68 Z592 68),(R Z7028 u111 111),(R u68 Z592 68),(R u68 Z592 68)⟩,Z2044,(R u121 Z2979 121),(R (R Z5201 u26 26) u87 87)⟩,⟨⟨(R u68 Z1012 68),(R Z7453 u16 16),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2275,Z3382,(R (R (R Z5549 u29 29) u62 62) u106 106)⟩,⟨(R u91 Z1379 91),Z2582,Z3830,Z5798⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5809 u62 62),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u91 Z1389 91),Z2602,Z3859⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z6634,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,(R u68 Z1854 68),Z2806,Z4720⟩,⟨⟨(R u14 Z657 14),(R Z7038 u16 16),(R u14 Z657 14),(R u14 Z657 14)⟩,Z2058,(R u57 Z3002 57),(R (R Z5248 u87 87) u106 106)⟩,⟨⟨(R u117 Z1056 117),(R (R Z7476 u16 16) u111 111),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2290 u106 106),Z3460,(R Z5567 u29 29)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5859,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R (R Z1498 u94 94) u125 125),Z2666,(R (R Z4149 u22 22) u106 106)⟩,⟨⟨(R u68 Z373 68),(R (R Z6778 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u117 (R u109 Z1917 109) 117),(R u117 Z2846 117),(R (R (R Z5074 u22 22) u26 26) u29 29)⟩,⟨⟨(R u15 Z723 15),Z7145,(R u15 Z723 15),(R u15 Z723 15)⟩,(R u121 (R u109 Z2121 109) 121),(R Z3073 u64 64),(R Z5304 u87 87)⟩,⟨⟨Z1135,(R (R Z7672 u64 64) u128 128),Z1135,Z1135⟩,(R u14 Z2366 14),Z3672,(R Z5663 u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z6006,(R u68 Z164 68),(R u68 Z164 68)⟩,Z1712,Z2717,(R (R Z4305 u26 26) u62 62)⟩,⟨⟨(R u14 Z453 14),(R (R Z6900 u64 64) u128 128),(R u14 Z453 14),(R u14 Z453 14)⟩,Z1972,(R Z2909 u128 128),(R Z5141 u22 22)⟩,⟨⟨Z859,(R Z7280 u111 111),Z859,Z859⟩,Z2198,(R u57 (R u53 Z3116 53) 57),(R Z5364 u26 26)⟩,⟨⟨(R Z1234 u96 96),Z7797,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R Z2422 u45 45),Z3725,(R (R Z5715 u62 62) u106 106)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6266,(R u65 Z212 65),(R u65 Z212 65)⟩,Z1805,(R u117 Z2751 117),Z4653⟩,⟨⟨(R u4 Z560 4),(R (R Z6981 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,Z2010,(R u121 Z2943 121),(R Z5178 u22 22)⟩,⟨⟨(R u91 Z958 91),(R (R (R Z7396 u64 64) u111 111) u128 128),(R u91 Z958 91),(R u91 Z958 91)⟩,Z2243,Z3337,(R (R Z5413 u26 26) u62 62)⟩,⟨⟨(R Z1336 u94 94),(R (R Z7836 u64 64) u128 128),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R (R Z2504 u111 111) u128 128),Z3787,(R Z5757 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5813,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u91 Z1422 91),Z2609,Z3863⟩,⟨⟨Z334,(R (R Z6670 u64 64) u128 128),Z334,Z334⟩,(R u68 Z1862 68),(R u53 Z2810 53),(R Z4729 u62 62)⟩,⟨⟨(R u14 Z661 14),(R Z7071 u16 16),(R u14 Z661 14),(R u14 Z661 14)⟩,Z2065,(R u121 Z3026 121),(R Z5261 u87 87)⟩,⟨⟨(R u117 Z1069 117),(R (R (R Z7485 u16 16) u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2294 u106 106),Z3498,(R (R Z5575 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5863,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u32 Z1562 32),Z2677,(R Z4177 u22 22)⟩,⟨⟨(R u1 Z389 1),(R (R Z6790 u16 16) u111 111),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1939,(R Z2880 u64 64),(R (R (R Z5086 u22 22) u26 26) u62 62)⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R Z7167 u111 111),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,(R u121 (R u109 Z2128 109) 121),Z3087,(R (R Z5308 u62 62) u87 87)⟩,⟨⟨Z1155,(R (R Z7684 u64 64) u128 128),Z1155,Z1155⟩,Z2388,Z3682,(R (R Z5670 u62 62) u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z6098 u64 64) u128 128),(R u68 Z169 68),(R u68 Z169 68)⟩,Z1761,(R u53 Z2725 53),(R Z4508 u62 62)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z6914 u111 111),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,Z1976,(R u57 Z2917 57),(R (R Z5150 u22 22) u106 106)⟩,⟨⟨Z897,(R (R Z7292 u64 64) u128 128),Z897,Z897⟩,Z2219,(R (R (R Z3208 u94 94) u125 125) u128 128),(R Z5372 u26 26)⟩,⟨⟨(R u121 Z1271 121),(R (R Z7807 u64 64) u128 128),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2465,Z3758,(R Z5723 u62 62)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z6322 u16 16),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1815,(R u53 Z2759 53),(R Z4668 u62 62)⟩,⟨⟨(R u68 Z580 68),Z7009,(R u68 Z580 68),(R u68 Z580 68)⟩,(R Z2027 u111 111),(R u57 Z2948 57),(R Z5182 u22 22)⟩,⟨⟨(R u4 Z978 4),(R Z7429 u16 16),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2258,Z3352,(R Z5527 u29 29)⟩,⟨⟨(R Z1340 u94 94),(R (R (R Z7847 u64 64) u111 111) u128 128),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u57 (R u53 Z2518 53) 57),Z3808,(R (R Z5772 u62 62) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5848 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z1430 91),Z2634,Z3880⟩,⟨⟨(R u4 Z347 4),(R (R Z6710 u64 64) u128 128),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u117 Z1900 117),(R u53 Z2820 53),(R (R Z5061 u22 22) u87 87)⟩,⟨⟨(R u30 (R u14 Z672 14) 30),(R (R Z7079 u16 16) u111 111),(R u30 (R u14 Z672 14) 30),(R u30 (R u14 Z672 14) 30)⟩,Z2076,(R u121 Z3036 121),(R (R Z5283 u62 62) u87 87)⟩,⟨⟨(R Z1123 u94 94),(R (R Z7587 u64 64) u128 128),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R (R u109 Z2344 109) u111 111) u125 125),Z3540,(R Z5580 u29 29)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5867,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R (R (R Z1603 u79 79) u87 87) u96 96),Z2703,(R Z4210 u87 87)⟩,⟨⟨(R u65 Z422 65),(R (R Z6873 u64 64) u128 128),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1950,Z2895,(R (R (R Z5113 u22 22) u29 29) u62 62)⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z7184,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,Z2157,Z3094,(R (R Z5335 u26 26) u29 29)⟩,⟨⟨(R u32 Z1200 32),(R (R Z7732 u64 64) u128 128),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u15 Z2408 15),Z3696,(R Z5691 u62 62)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6150,(R u68 Z173 68),(R u68 Z173 68)⟩,Z1765,(R u117 Z2738 117),(R Z4569 u106 106)⟩,⟨⟨Z523,Z6927,Z523,Z523⟩,Z1986,(R u121 Z2930 121),(R Z5159 u22 22)⟩,⟨⟨Z913,(R (R Z7331 u64 64) u128 128),Z913,Z913⟩,Z2235,(R Z3233 u64 64),(R Z5383 u26 26)⟩,⟨⟨(R u121 Z1279 121),(R (R (R Z7816 u64 64) u111 111) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2480 u16 16) u64 64),Z3763,Z5737⟩⟩,⟨⟨⟨Z270,(R (R Z6338 u16 16) u111 111),Z270,Z270⟩,(R u4 Z1827 4),(R u117 Z2783 117),Z4693⟩,⟨⟨(R u68 Z587 68),(R Z7019 u111 111),(R u68 Z587 68),(R u68 Z587 68)⟩,Z2032,(R u121 Z2974 121),(R (R Z5190 u22 22) u62 62)⟩,⟨⟨(R u68 Z1006 68),(R Z7439 u16 16),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2268,Z3359,(R Z5538 u29 29)⟩,⟨⟨(R u91 Z1373 91),(R (R (R Z7852 u64 64) u111 111) u128 128),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u121 (R u117 Z2551 117) 121),Z3827,(R (R Z5784 u62 62) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5855 u62 62),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1485,Z2649,Z3885⟩,⟨⟨(R u68 Z366 68),Z6734,(R u68 Z366 68),(R u68 Z366 68)⟩,(R u117 Z1909 117),(R u117 Z2834 117),(R (R Z5066 u22 22) u87 87)⟩,⟨⟨(R u15 Z719 15),Z7091,(R u15 Z719 15),(R u15 Z719 15)⟩,Z2080,(R u121 (R u91 Z3040 91) 121),(R Z5299 u87 87)⟩,⟨⟨(R Z1127 u94 94),(R (R Z7642 u64 64) u128 128),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2348,Z3620,(R (R Z5586 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5871 u62 62),(R u68 Z160 68),(R u68 Z160 68)⟩,(R u65 Z1694 65),Z2713,(R (R Z4258 u26 26) u29 29)⟩,⟨⟨(R u65 Z430 65),(R (R Z6883 u64 64) u128 128),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1965,Z2904,(R Z5132 u22 22)⟩,⟨⟨(R u1 Z814 1),(R (R Z7237 u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2162,(R Z3101 u128 128),(R Z5354 u26 26)⟩,⟨⟨(R (R Z1229 u87 87) u96 96),(R (R Z7786 u64 64) u128 128),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,Z2418,Z3713,(R Z5703 u62 62)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6214,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1796,(R u117 Z2744 117),(R (R Z4584 u62 62) u106 106)⟩,⟨⟨Z546,(R (R Z6958 u64 64) u128 128),Z546,Z546⟩,Z2001,(R u121 Z2936 121),(R Z5174 u22 22)⟩,⟨⟨Z924,(R (R Z7387 u64 64) u128 128),Z924,Z924⟩,Z2239,(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z5400 u26 26)⟩,⟨⟨Z1329,(R Z7824 u111 111),Z1329,Z1329⟩,Z2498,Z3778,Z5747⟩⟩,⟨⟨⟨(R Z280 u78 78),(R (R Z6490 u64 64) u128 128),(R Z280 u78 78),(R Z280 u78 78)⟩,(R u4 Z1837 4),(R u117 Z2787 117),(R Z4713 u62 62)⟩,⟨⟨Z599,(R (R Z7030 u64 64) u128 128),Z599,Z599⟩,Z2046,(R u121 Z2981 121),(R (R Z5230 u29 29) u87 87)⟩,⟨⟨(R u68 Z1013 68),(R Z7455 u16 16),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2278,Z3422,(R Z5552 u29 29)⟩,⟨(R u91 Z1381 91),Z2584,Z3831,(R Z5800 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5810,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u91 Z1390 91),Z2606,Z3860⟩,⟨⟨(R Z329 u79 79),(R Z6642 u111 111),(R Z329 u79 79),(R Z329 u79 79)⟩,(R u68 Z1857 68),(R u53 Z2807 53),(R Z4721 u62 62)⟩,⟨⟨(R u30 (R u14 Z658 14) 30),(R (R Z7052 u64 64) u128 128),(R u30 (R u14 Z658 14) 30),(R u30 (R u14 Z658 14) 30)⟩,Z2059,(R u57 Z3010 57),(R Z5251 u87 87)⟩,⟨⟨(R u117 Z1058 117),(R (R (R Z7478 u16 16) u64 64) u128 128),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2291 u106 106),Z3465,(R Z5568 u29 29)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5860 u62 62),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R Z1499 u125 125),Z2667,(R Z4153 u22 22)⟩,⟨⟨(R u68 Z377 68),(R Z6781 u16 16),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1924,(R Z2857 u87 87),(R (R (R Z5078 u22 22) u26 26) u106 106)⟩,⟨⟨(R u15 Z724 15),(R Z7155 u111 111),(R u15 Z724 15),(R u15 Z724 15)⟩,(R u121 Z2123 121),(R Z3074 u64 64),(R (R Z5305 u62 62) u87 87)⟩,⟨⟨Z1141,(R Z7675 u111 111),Z1141,Z1141⟩,(R u109 Z2376 109),Z3675,(R Z5666 u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z6010,(R u68 Z165 68),(R u68 Z165 68)⟩,Z1729,Z2718,(R (R Z4306 u26 26) u62 62)⟩,⟨⟨(R Z487 u78 78),Z6901,(R Z487 u78 78),(R Z487 u78 78)⟩,Z1973,(R Z2910 u128 128),(R Z5142 u22 22)⟩,⟨⟨Z864,(R (R Z7282 u64 64) u128 128),Z864,Z864⟩,Z2200,(R (R Z3205 u125 125) u128 128),(R Z5366 u26 26)⟩,⟨⟨(R u121 (R u91 Z1265 91) 121),(R Z7800 u111 111),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2454,Z3729,Z5718⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6270,(R u65 Z213 65),(R u65 Z213 65)⟩,Z1808,(R (R u117 Z2752 117) u125 125),Z4658⟩,⟨⟨(R u4 Z561 4),(R (R Z6991 u64 64) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,(R Z2024 u111 111),(R u121 Z2944 121),(R Z5179 u22 22)⟩,⟨⟨(R Z966 u87 87),(R (R (R Z7410 u16 16) u64 64) u128 128),(R Z966 u87 87),(R Z966 u87 87)⟩,Z2245,Z3339,(R Z5414 u26 26)⟩,⟨⟨(R Z1337 u94 94),(R (R Z7839 u64 64) u128 128),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R Z2505 u111 111) u128 128),Z3789,(R (R Z5759 u62 62) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5814 u62 62),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u91 Z1423 91),Z2611,Z3866⟩,⟨⟨(R u4 Z335 4),(R Z6678 u111 111),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u68 Z1863 68),(R u53 Z2817 53),(R Z4730 u62 62)⟩,⟨⟨(R u30 (R u14 Z669 14) 30),(R Z7073 u16 16),(R u30 (R u14 Z669 14) 30),(R u30 (R u14 Z669 14) 30)⟩,Z2066,(R u121 Z3027 121),(R (R Z5266 u62 62) u87 87)⟩,⟨⟨Z1105,(R (R (R (R Z7487 u16 16) u64 64) u111 111) u128 128),Z1105,Z1105⟩,(R u109 Z2328 109),Z3501,(R Z5577 u29 29)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5864 u62 62),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u32 (R u15 Z1563 15) 32),Z2693,(R (R Z4181 u22 22) u62 62)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z6792 u16 16) u64 64) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1942,(R Z2881 u64 64),(R (R Z5108 u22 22) u29 29)⟩,⟨⟨(R u15 Z731 15),(R (R Z7169 u64 64) u128 128),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2138,Z3088,(R (R Z5310 u62 62) u87 87)⟩,⟨⟨Z1182,(R (R (R Z7686 u64 64) u111 111) u128 128),Z1182,Z1182⟩,(R (R Z2400 u78 78) u106 106),Z3683,(R Z5671 u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z6110 u16 16),(R u68 Z170 68),(R u68 Z170 68)⟩,(R Z1762 u106 106),(R u53 Z2735 53),Z4533⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z6916 u64 64) u128 128),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,Z1977,(R u57 Z2921 57),(R (R Z5151 u22 22) u106 106)⟩,⟨⟨Z903,(R Z7298 u16 16),Z903,Z903⟩,Z2224,(R (R Z3209 u94 94) u125 125),(R (R Z5375 u26 26) u106 106)⟩,⟨⟨(R u121 (R u91 Z1274 91) 121),(R Z7812 u111 111),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R Z2475 u64 64),Z3760,Z5724⟩⟩,⟨⟨⟨Z225,(R Z6326 u16 16),Z225,Z225⟩,Z1816,(R u117 Z2780 117),Z4673⟩,⟨⟨(R u68 Z581 68),Z7010,(R u68 Z581 68),(R u68 Z581 68)⟩,(R Z2028 u111 111),(R u57 Z2949 57),(R (R Z5185 u22 22) u62 62)⟩,⟨⟨(R u4 Z987 4),(R (R Z7431 u16 16) u111 111),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2264,Z3353,(R (R Z5530 u29 29) u62 62)⟩,⟨⟨(R u91 Z1368 91),(R (R Z7848 u64 64) u128 128),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u121 (R u117 Z2538 117) 121),Z3809,(R (R Z5777 u62 62) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5849,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1435,Z2635,Z3881⟩,⟨⟨(R u4 Z353 4),(R Z6716 u16 16),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u117 Z1903 117),(R u53 Z2821 53),(R (R Z5062 u22 22) u87 87)⟩,⟨⟨(R (R u14 Z674 14) u16 16),(R (R (R Z7081 u16 16) u64 64) u128 128),(R (R u14 Z674 14) u16 16),(R (R u14 Z674 14) u16 16)⟩,Z2077,(R u121 Z3037 121),(R Z5294 u87 87)⟩,⟨⟨(R Z1124 u94 94),(R Z7615 u111 111),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R (R u109 Z2345 109) u111 111) u125 125),Z3542,(R (R Z5582 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5868 u62 62),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u32 Z1611 32),Z2705,(R Z4211 u87 87)⟩,⟨⟨(R u65 Z424 65),(R Z6878 u111 111),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1954,Z2897,(R Z5127 u22 22)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z7187 u64 64) u128 128),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,Z2158,Z3098,(R (R (R Z5338 u26 26) u29 29) u62 62)⟩,⟨⟨(R u32 Z1202 32),(R Z7773 u111 111),(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2409,Z3707,(R Z5696 u62 62)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z6158 u111 111),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1782,(R u117 Z2740 117),(R Z4579 u106 106)⟩,⟨⟨(R u91 Z529 91),Z6928,(R u91 Z529 91),(R u91 Z529 91)⟩,Z1995,(R u121 Z2932 121),(R Z5161 u22 22)⟩,⟨⟨Z914,(R (R Z7342 u64 64) u128 128),Z914,Z914⟩,(R Z2236 u111 111),(R Z3234 u64 64),(R (R Z5388 u26 26) u62 62)⟩,⟨⟨(R u121 Z1280 121),(R (R Z7817 u64 64) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2491,Z3764,(R Z5741 u62 62)⟩⟩,⟨⟨⟨(R Z275 u78 78),(R (R (R Z6346 u16 16) u64 64) u128 128),(R Z275 u78 78),(R Z275 u78 78)⟩,(R u4 Z1828 4),(R u117 Z2784 117),Z4697⟩,⟨⟨(R u68 Z589 68),(R (R Z7021 u64 64) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,Z2033,(R u121 Z2976 121),(R (R Z5192 u22 22) u62 62)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7441 u16 16) u111 111),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2273,Z3372,(R (R Z5540 u29 29) u62 62)⟩,⟨(R u91 Z1374 91),Z2576,Z3828,(R (R Z5786 u62 62) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5856,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1487,Z2660,(R Z3966 u62 62)⟩,⟨⟨(R u68 Z367 68),(R (R Z6747 u64 64) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u117 (R u109 Z1911 109) 117),(R u117 Z2835 117),(R (R Z5067 u22 22) u87 87)⟩,⟨⟨(R u15 Z720 15),(R (R Z7094 u64 64) u128 128),(R u15 Z720 15),(R u15 Z720 15)⟩,Z2081,(R u121 (R u91 Z3041 91) 121),(R Z5300 u87 87)⟩,⟨⟨(R Z1128 u94 94),(R (R Z7659 u64 64) u128 128),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2359,Z3645,(R Z5653 u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5872 u62 62),(R u68 Z161 68),(R u68 Z161 68)⟩,(R u65 Z1698 65),Z2714,(R (R Z4275 u26 26) u106 106)⟩,⟨⟨(R u65 Z431 65),Z6885,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1966,(R Z2906 u128 128),(R Z5134 u22 22)⟩,⟨⟨(R u65 Z840 65),(R (R Z7247 u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2189,Z3102,(R Z5356 u26 26)⟩,⟨⟨(R (R Z1230 u87 87) u96 96),(R Z7788 u111 111),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,(R u15 Z2419 15),Z3716,(R Z5705 u62 62)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z6222 u111 111),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1799,(R u117 Z2745 117),Z4601⟩,⟨⟨(R u4 Z548 4),(R Z6968 u111 111),(R u4 Z548 4),(R u4 Z548 4)⟩,Z2002,(R u121 Z2937 121),(R Z5175 u22 22)⟩,⟨⟨(R Z938 u27 27),(R (R Z7391 u64 64) u128 128),(R Z938 u27 27),(R Z938 u27 27)⟩,(R Z2240 u111 111),(R (R Z3259 u125 125) u128 128),(R (R Z5401 u26 26) u62 62)⟩,⟨⟨Z1330,(R (R (R Z7831 u64 64) u111 111) u128 128),Z1330,Z1330⟩,(R (R Z2501 u111 111) u128 128),Z3780,(R Z5748 u62 62)⟩⟩,⟨⟨⟨Z281,(R (R Z6626 u64 64) u128 128),Z281,Z281⟩,(R u68 Z1848 68),(R u117 Z2788 117),(R Z4714 u62 62)⟩,⟨⟨(R u109 Z644 109),(R Z7031 u111 111),(R u109 Z644 109),(R u109 Z644 109)⟩,Z2047,(R Z2998 u106 106),(R (R (R Z5233 u29 29) u62 62) u87 87)⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z7460 u16 16) u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2285,Z3451,(R Z5554 u29 29)⟩,⟨(R u91 Z1384 91),Z2585,Z3837,Z5801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5811,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1391 91),Z2607,Z3861⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R (R Z6650 u64 64) u128 128),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,(R u68 Z1859 68),(R u53 Z2808 53),(R Z4722 u62 62)⟩,⟨⟨(R u14 Z659 14),(R (R Z7067 u64 64) u128 128),(R u14 Z659 14),(R u14 Z659 14)⟩,Z2061,(R u57 Z3011 57),(R (R Z5256 u62 62) u87 87)⟩,⟨⟨(R u117 Z1059 117),(R (R (R Z7482 u16 16) u64 64) u128 128),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R Z2292 u106 106),Z3489,(R (R Z5570 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5861,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1553,Z2668,(R Z4165 u22 22)⟩,⟨⟨(R u68 Z378 68),(R Z6784 u16 16),(R u68 Z378 68),(R u68 Z378 68)⟩,Z1935,Z2859,(R (R Z5081 u22 22) u26 26)⟩,⟨⟨(R u15 Z725 15),(R Z7160 u111 111),(R u15 Z725 15),(R u15 Z725 15)⟩,(R u121 Z2125 121),(R Z3075 u64 64),(R Z5306 u87 87)⟩,⟨⟨Z1152,(R (R Z7677 u64 64) u128 128),Z1152,Z1152⟩,(R u109 Z2377 109),Z3677,(R Z5668 u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z6018 u111 111),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1750,(R u53 Z2721 53),Z4493⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z6910,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,Z1974,(R Z2911 u128 128),(R Z5144 u22 22)⟩,⟨⟨(R Z887 u22 22),(R Z7287 u111 111),(R Z887 u22 22),(R Z887 u22 22)⟩,Z2207,(R (R (R Z3206 u94 94) u125 125) u128 128),(R Z5369 u26 26)⟩,⟨⟨(R u121 Z1268 121),(R Z7805 u111 111),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2455,Z3754,Z5720⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6274,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1813,(R u53 Z2754 53),Z4660⟩,⟨⟨(R u68 Z574 68),(R Z7006 u111 111),(R u68 Z574 68),(R u68 Z574 68)⟩,(R Z2025 u111 111),(R (R u121 Z2945 121) u125 125),(R Z5180 u22 22)⟩,⟨⟨Z970,(R (R (R Z7422 u16 16) u64 64) u128 128),Z970,Z970⟩,Z2248,Z3341,(R (R Z5417 u26 26) u62 62)⟩,⟨⟨Z1338,(R (R (R Z7841 u64 64) u111 111) u128 128),Z1338,Z1338⟩,(R Z2506 u128 128),Z3801,(R Z5760 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5816 u62 62),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u91 Z1424 91),Z2613,Z3868⟩,⟨⟨(R u4 Z341 4),(R (R Z6686 u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u68 Z1864 68),(R u53 Z2818 53),(R Z4732 u62 62)⟩,⟨⟨(R u14 Z670 14),(R Z7076 u16 16),(R u14 Z670 14),(R u14 Z670 14)⟩,Z2070,(R u121 Z3028 121),(R (R (R Z5275 u62 62) u87 87) u106 106)⟩,⟨⟨Z1114,(R (R (R Z7488 u16 16) u64 64) u128 128),Z1114,Z1114⟩,(R u109 Z2330 109),Z3505,(R Z5578 u29 29)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5865,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u15 Z1573 15),Z2697,(R Z4185 u22 22)⟩,⟨⟨(R u65 Z418 65),(R (R Z6828 u64 64) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1945,(R Z2883 u64 64),(R (R Z5109 u22 22) u29 29)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z7171 u64 64) u111 111) u128 128),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,Z2147,Z3092,(R (R Z5312 u62 62) u87 87)⟩,⟨⟨(R u32 Z1187 32),(R (R Z7687 u64 64) u128 128),(R u32 Z1187 32),(R u32 Z1187 32)⟩,Z2406,Z3684,Z5677⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6142,(R u68 Z171 68),(R u68 Z171 68)⟩,(R Z1763 u106 106),(R u53 Z2736 53),Z4538⟩,⟨⟨Z493,Z6920,Z493,Z493⟩,Z1982,(R u57 Z2928 57),(R (R (R Z5155 u22 22) u62 62) u106 106)⟩,⟨⟨Z908,(R Z7301 u16 16),Z908,Z908⟩,Z2225,Z3211,(R (R (R Z5380 u26 26) u62 62) u106 106)⟩,⟨⟨(R u121 (R u91 Z1276 91) 121),(R (R Z7814 u64 64) u128 128),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R (R Z2477 u16 16) u64 64),Z3761,Z5734⟩⟩,⟨⟨⟨(R Z251 u22 22),(R Z6330 u16 16),(R Z251 u22 22),(R Z251 u22 22)⟩,Z1817,(R u117 Z2781 117),Z4683⟩,⟨⟨(R u68 Z583 68),(R Z7013 u111 111),(R u68 Z583 68),(R u68 Z583 68)⟩,(R Z2029 u111 111),(R u57 Z2954 57),(R (R Z5188 u22 22) u62 62)⟩,⟨⟨(R u68 Z999 68),(R (R (R Z7433 u16 16) u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2266,Z3355,(R Z5531 u29 29)⟩,⟨⟨(R u91 Z1369 91),(R (R (R Z7850 u64 64) u111 111) u128 128),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u121 (R u117 Z2544 117) 121),Z3823,(R (R Z5781 u62 62) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5850 u62 62),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1436,Z2639,Z3883⟩,⟨⟨(R u68 Z361 68),(R (R Z6730 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u117 (R u109 Z1905 109) 117),(R u53 Z2822 53),(R (R (R Z5063 u22 22) u87 87) u106 106)⟩,⟨⟨(R u15 Z716 15),Z7087,(R u15 Z716 15),(R u15 Z716 15)⟩,Z2078,(R u121 (R u91 Z3038 91) 121),(R (R Z5296 u62 62) u87 87)⟩,⟨⟨Z1125,(R Z7620 u111 111),Z1125,Z1125⟩,(R (R u109 Z2346 109) u125 125),Z3543,(R Z5583 u29 29)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5869 u62 62),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u32 (R u30 Z1617 30) 32),Z2709,(R Z4212 u87 87)⟩,⟨⟨(R u65 Z427 65),(R (R Z6880 u64 64) u128 128),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1961,Z2898,(R Z5129 u22 22)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z7191 u16 16),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,Z2159,(R Z3099 u128 128),(R Z5352 u26 26)⟩,⟨⟨Z1221,(R Z7779 u111 111),Z1221,Z1221⟩,(R u15 Z2410 15),Z3710,(R Z5700 u62 62)⟩⟩,⟨⟨⟨Z175,(R (R Z6166 u64 64) u128 128),Z175,Z175⟩,Z1787,(R u117 Z2741 117),(R (R Z4581 u62 62) u106 106)⟩,⟨⟨(R u91 Z535 91),(R (R Z6931 u64 64) u128 128),(R u91 Z535 91),(R u91 Z535 91)⟩,Z1998,(R u121 Z2933 121),(R (R Z5163 u22 22) u62 62)⟩,⟨⟨Z916,(R (R Z7352 u64 64) u128 128),Z916,Z916⟩,(R Z2237 u111 111),(R Z3235 u64 64),(R Z5397 u26 26)⟩,⟨⟨Z1316,(R Z7820 u111 111),Z1316,Z1316⟩,Z2493,Z3775,(R Z5745 u62 62)⟩⟩,⟨⟨⟨(R Z276 u78 78),(R (R Z6398 u64 64) u128 128),(R Z276 u78 78),(R Z276 u78 78)⟩,(R u4 Z1833 4),(R u117 Z2785 117),(R Z4701 u62 62)⟩,⟨⟨(R u68 Z590 68),(R (R Z7026 u64 64) u128 128),(R u68 Z590 68),(R u68 Z590 68)⟩,Z2038,(R u121 Z2977 121),(R (R (R Z5194 u26 26) u29 29) u87 87)⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z7443 u16 16) u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2274,Z3375,(R (R Z5546 u29 29) u106 106)⟩,⟨(R u91 Z1375 91),Z2581,Z3829,(R (R Z5788 u62 62) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5857,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R (R Z1495 u94 94) u125 125),Z2661,(R (R Z4126 u22 22) u26 26)⟩,⟨⟨(R u68 Z371 68),(R Z6749 u16 16),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u117 Z1913 117),(R u117 Z2843 117),(R (R (R Z5071 u22 22) u62 62) u87 87)⟩,⟨⟨(R u15 Z721 15),(R (R Z7117 u64 64) u128 128),(R u15 Z721 15),(R u15 Z721 15)⟩,Z2082,Z3052,(R (R Z5301 u62 62) u87 87)⟩,⟨⟨Z1132,(R (R Z7666 u64 64) u128 128),Z1132,Z1132⟩,(R u14 Z2361 14),Z3647,(R Z5661 u62 62)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5970 u16 16),(R u68 Z162 68),(R u68 Z162 68)⟩,(R u65 Z1700 65),Z2715,(R Z4291 u26 26)⟩,⟨⟨Z436,(R Z6886 u16 16),Z436,Z436⟩,Z1968,(R Z2907 u128 128),(R (R Z5136 u22 22) u62 62)⟩,⟨⟨(R u65 Z845 65),(R (R Z7264 u64 64) u128 128),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2194,(R Z3103 u128 128),(R Z5359 u26 26)⟩,⟨⟨(R (R Z1232 u87 87) u96 96),(R (R (R Z7795 u64 64) u111 111) u128 128),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,(R u15 Z2420 15),Z3719,(R Z5707 u62 62)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z6230 u64 64) u128 128),(R u65 Z207 65),(R u65 Z207 65)⟩,Z1802,(R u117 Z2747 117),Z4604⟩,⟨⟨(R u4 Z554 4),(R (R Z6970 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,Z2003,(R u121 Z2938 121),(R (R Z5176 u22 22) u62 62)⟩,⟨⟨(R Z941 u27 27),(R Z7392 u111 111),(R Z941 u27 27),(R Z941 u27 27)⟩,(R Z2241 u111 111),(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z5402 u26 26)⟩,⟨⟨Z1334,(R (R Z7832 u64 64) u128 128),Z1334,Z1334⟩,(R Z2502 u111 111),Z3782,(R Z5750 u62 62)⟩⟩,⟨⟨⟨(R u15 Z301 15),(R (R Z6627 u64 64) u128 128),(R u15 Z301 15),(R u15 Z301 15)⟩,(R u68 Z1851 68),(R u117 Z2789 117),(R Z4716 u62 62)⟩,⟨⟨(R u109 Z645 109),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u109 Z645 109),(R u109 Z645 109)⟩,Z2050,(R u57 Z3000 57),(R (R Z5234 u29 29) u87 87)⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z7467 u16 16) u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2287,Z3455,(R Z5555 u29 29)⟩,⟨(R u91 Z1386 91),Z2600,Z3854,(R Z5805 u62 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17136 ok17136)
