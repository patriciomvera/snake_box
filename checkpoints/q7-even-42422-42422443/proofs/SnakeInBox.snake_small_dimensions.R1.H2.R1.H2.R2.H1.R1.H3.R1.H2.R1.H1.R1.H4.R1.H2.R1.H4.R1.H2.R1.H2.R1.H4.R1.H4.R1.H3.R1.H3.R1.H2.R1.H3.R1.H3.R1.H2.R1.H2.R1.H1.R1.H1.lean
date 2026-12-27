import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s36676 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522847) (lf 7010555466210603302938) (lf 90117)) (node (lf 10847144907794660253702) (lf 15301927012) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6778560579) (lf 8855446063959214129210) (lf 6778560579) (lf 6778560579)) (node (lf 8781695141208057757862) (lf 1044959921273897028) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1384593) (lf 3178841) (lf 999917875270189088) (lf 1384593)) (node (lf 130304007577765) (lf 1135043454599921784) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124504285802479684) (lf 139653278580836) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 8389501029) (lf 9395732492) (lf 8389501029) (lf 8389501029))) (node (node (lf 10134659219) (lf 3441023) (lf 8117504237917893689392) (lf 10134659219)) (node (lf 1482931) (lf 9298194935630231552044) (lf 1482931) (lf 1482931)) (node (lf 135804653068439) (lf 16845471756) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007267) (lf 936826793187835918) (lf 2007267) (lf 2007267))) (node (node (lf 14832377997) (lf 1008905281637974068) (lf 127556503011396) (lf 14832377997)) (node (lf 1515689) (lf 8855274923874838855732) (lf 1515689) (lf 1515689)) (node (lf 139653010940122) (lf 1022418281220735008) (lf 139653010940122) (lf 139653010940122)) (node (lf 2056315) (lf 114359142055956) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335431) (lf 3457325) (lf 118757591285786) (lf 1335431)) (node (lf 3825541157) (lf 17046757502) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 15301640270) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835916005) (lf 16846028880) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11476787339) (lf 3514795) (lf 8560118002699601379364) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 8043591158634331406380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436465225) (lf 9298276023513268551766) (lf 5436465225) (lf 5436465225)) (node (lf 7584211023) (lf 7674512145478718750734) (lf 7584211023) (lf 7584211023))) (node (node (lf 810731505810817156) (lf 11543085061) (lf 999907981276004408) (lf 810731505810817156)) (node (lf 93091568025198314593337380) (lf 8043618181331607306286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509769) (lf 138003608616974) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121131109) (lf 108861181181966) (lf 8121131109) (lf 8121131109))) (node (node (lf 4228079631) (lf 102259816349703) (lf 14899937368) (lf 4228079631)) (node (lf 94905178115550791936065562) (lf 138550545711156) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025179297) (lf 124805576097828) (lf 123710025179297) (lf 123710025179297)) (node (lf 139105000128748) (lf 84672461881366) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1613957) (lf 3309881) (lf 792721499374354464) (lf 1613957)) (node (lf 3154485291) (lf 1117012563415990362) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 1135033558256894030) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579048063144) (lf 999877191997177868) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 81605370723237347941498886) (lf 3457387) (lf 14899511332) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 9371783753541599313964) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131955422724240) (lf 9298194964217533874272) (lf 131955422724240) (lf 131955422724240)) (node (lf 62129454063665) (lf 6125012664882062114830) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5973155865) (lf 11678031918) (lf 122059078811708) (lf 5973155865)) (node (lf 12416606359) (lf 131953073193006) (lf 12416606359) (lf 12416606359)) (node (lf 12765696388745191374874) (lf 15234924564) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8523800679) (lf 999883789603913748) (lf 8523800679) (lf 8523800679))) (node (node (lf 15100813457) (lf 638981) (lf 15100813457) (lf 15100813457)) (node (lf 4228341807) (lf 8855473082258443518004) (lf 4228341807) (lf 4228341807)) (node (lf 1859779) (lf 124806381404208) (lf 1859779) (lf 1859779)) (node (lf 3260675) (lf 8117396137233185439766) (lf 3260675) (lf 3260675)))) (node (node (node (lf 335889) (lf 3162439) (lf 1044923081459990560) (lf 335889)) (node (lf 1417261) (lf 1080990363466727526) (lf 1417261) (lf 1417261)) (node (lf 6107521091) (lf 125358956118106) (lf 6107521091) (lf 6107521091)) (node (lf 1941707) (lf 87970325725196) (lf 1941707) (lf 1941707))) (node (node (lf 9731956877) (lf 3408249) (lf 114360350015526) (lf 9731956877)) (node (lf 132503030849709) (lf 138550008840236) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 9372081032898448162936) (lf 1761367) (lf 1761367)) (node (lf 1085498367919390896) (lf 7674566188674247294990) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 50031738707979) (lf 1135002772669693998) (lf 114361960628286) (lf 50031738707979)) (node (lf 1107986675349635222) (lf 8855473078959908634670) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510321755) (lf 1022408385213284378) (lf 6510321755) (lf 6510321755)) (node (lf 13872496543863466164280) (lf 91269397528596) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99517413499043) (lf 138546787237893) (lf 99517413499043) (lf 99517413499043)) (node (lf 12416589985) (lf 119859250413626) (lf 12416589985) (lf 12416589985)) (node (lf 9003056068993060733092) (lf 15235219512) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162383) (lf 118757322850326) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155659) (lf 3359011) (lf 122056125939738) (lf 155659)) (node (lf 15503532199) (lf 16107217008) (lf 15503532199) (lf 15503532199)) (node (lf 109964384813188) (lf 9150611983537613340730) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129454243941) (lf 1022438074980466758) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1646761) (lf 3293529) (lf 14899478560) (lf 1646761)) (node (lf 1062946280693907596) (lf 6862972516317008347180) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12249124504285399777292) (lf 139653412798566) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 8389500973) (lf 999906878811570188) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403111059) (lf 98965106622469) (lf 120958090969136) (lf 10403111059)) (node (lf 1532083) (lf 9372062976718496792620) (lf 1532083) (lf 1532083)) (node (lf 9076798002144061571222) (lf 720654012348891150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023651) (lf 7305766415188206534670) (lf 2023651) (lf 2023651))) (node (node (lf 120957017735316) (lf 1035926879268028468) (lf 118760544075846) (lf 120957017735316)) (node (lf 16711622809) (lf 981883680853704756) (lf 16711622809) (lf 16711622809)) (node (lf 53332555800657) (lf 1022425977802244128) (lf 53332555800657) (lf 53332555800657)) (node (lf 1007675) (lf 14899380244) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597579) (lf 3211569) (lf 127553684439066) (lf 1597579)) (node (lf 7046897705) (lf 1080981565829988357) (lf 7046897705) (lf 7046897705)) (node (lf 1035945575462789254) (lf 17046683726) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789404873) (lf 1044959922616074328) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7453250302387237781643) (lf 3457381) (lf 990882084149493796) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 8855247897879028072492) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750412361) (lf 9371972930014716657754) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927727) (lf 6124994650483552600078) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429642899) (lf 1026915282100977708) (lf 999917876880801848) (lf 14429642899)) (node (lf 101716973740181) (lf 11677581358) (lf 101716973740181) (lf 101716973740181)) (node (lf 136903762043033) (lf 1022399588717477908) (lf 136903762043033) (lf 136903762043033)) (node (lf 7852564533) (lf 114358739402766) (lf 7852564533) (lf 7852564533))) (node (node (lf 1288063580436086798) (lf 12483354682) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 1126004372998078634) (lf 8855419039062914973748) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709890896033) (lf 1022431475628900388) (lf 123709890896033) (lf 123709890896033)) (node (lf 1720444884832141422) (lf 7010483406417541988374) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 319495) (lf 3473723) (lf 7969786161343779700768) (lf 319495)) (node (lf 3154468875) (lf 1080987064931844192) (lf 3154468875) (lf 3154468875)) (node (lf 15638012103) (lf 1144046255204073550) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052578913616040) (lf 666609714691473420) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 95667109314694) (lf 3375473) (lf 8560081975002093977638) (lf 95667109314694)) (node (lf 1450033) (lf 1026915279751987244) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 9298194966416557129828) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 7674539167076483022862) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563877015) (lf 1008901983103090734) (lf 13959299132) (lf 14563877015)) (node (lf 12416508055) (lf 8855401021365870575662) (lf 12416508055) (lf 12416508055)) (node (lf 122610379350227) (lf 1022407285433204758) (lf 122610379350227) (lf 122610379350227)) (node (lf 16712130791) (lf 6789122476433113088020) (lf 16712130791) (lf 16712130791))) (node (node (lf 11208532131) (lf 119855827861582) (lf 11208532131) (lf 11208532131)) (node (lf 1564859) (lf 9150666023434607001652) (lf 1564859) (lf 1564859)) (node (lf 57731139018789) (lf 1022435874480783408) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 10066821142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598057) (lf 3375437) (lf 8117423164328507850784) (lf 598057)) (node (lf 33538393350181) (lf 1117024657037197317) (lf 33538393350181) (lf 33538393350181)) (node (lf 119860392116362) (lf 138553095848026) (lf 119860392116362) (lf 119860392116362)) (node (lf 1958091) (lf 999889286625263628) (lf 1958091) (lf 1958091))) (node (node (lf 10805715085) (lf 3187075) (lf 127554489745446) (lf 10805715085)) (node (lf 11879686313) (lf 8486484153190006341676) (lf 11879686313) (lf 11879686313)) (node (lf 12617969311018801217558) (lf 1022405085738827788) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 958563) (lf 8560009904213916385294) (lf 958563) (lf 958563))) (node (node (lf 14698111115) (lf 837768495663366196) (lf 120959030493246) (lf 14698111115)) (node (lf 66524279119913) (lf 9150666020136072118318) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103322218715) (lf 1022438072027676698) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905775456441) (lf 101165002326036) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 125905692598437) (lf 139647037456462) (lf 125905692598437) (lf 125905692598437)) (node (lf 12752126112) (lf 131953878499386) (lf 12752126112) (lf 12752126112)) (node (lf 61029942616103) (lf 124808529051708) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227925) (lf 127553416003606) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548899) (lf 3227941) (lf 999903581216161818) (lf 548899)) (node (lf 15503581351) (lf 16644104312) (lf 15503581351) (lf 15503581351)) (node (lf 125357748953220) (lf 9298239979323086733370) (lf 125357748953220) (lf 125357748953220)) (node (lf 66528037642343) (lf 15235334214) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812045835) (lf 3440987) (lf 6789194542823244169252) (lf 1812045835)) (node (lf 26941189349391) (lf 8486285994806401679404) (lf 26941189349391) (lf 26941189349391)) (node (lf 43435743043599) (lf 138555109113976) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177901) (lf 999913475881435148) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161240211) (lf 810742494416699397) (lf 990893079265771576) (lf 14161240211)) (node (lf 12550824083) (lf 98967723868206) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1022413881966198798) (lf 1777753) (lf 1777753)) (node (lf 2056403) (lf 999903580410855438) (lf 2056403) (lf 2056403))) (node (node (lf 2214813719) (lf 1080962874132037639) (lf 999917878491414608) (lf 2214813719)) (node (lf 16711622825) (lf 1144013269854961716) (lf 16711622825) (lf 16711622825)) (node (lf 1585320401323098192) (lf 138003608764448) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2056379) (lf 6493947550754970746902) (lf 2056379) (lf 2056379)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 999889287967440928) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 1008926169741606919) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 1144034160575987790) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803301) (lf 15235514460) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11610988683) (lf 3408231) (lf 8560145024297365651492) (lf 11610988683)) (node (lf 131403519221927) (lf 837764093925867564) (lf 131403519221927) (lf 131403519221927)) (node (lf 7584096337) (lf 9371981937213971415130) (lf 7584096337) (lf 7584096337)) (node (lf 16175194343) (lf 7231799294908138962958) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214797335) (lf 1116987274648551468) (lf 127555697705016) (lf 2214797335)) (node (lf 134702591025301) (lf 1080959575597367342) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008925627905540248) (lf 1022418280415428628) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980549861) (lf 999920073085517838) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509830161) (lf 1026922978682372154) (lf 6509830161) (lf 6509830161)) (node (lf 9224227823600260169882) (lf 8855446060660679245876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1013431976446263456) (lf 1022413883576811558) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 14093884496544902529086) (lf 8117288050842128351254) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1368199) (lf 3244349) (lf 7674674284960909033504) (lf 1368199)) (node (lf 11611234467) (lf 1080989263820882020) (lf 11611234467) (lf 11611234467)) (node (lf 14564335817) (lf 119861129461846) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 999881590043754508) (lf 909387) (lf 909387))) (node (node (lf 3288473615) (lf 3482023) (lf 122056931246118) (lf 3288473615)) (node (lf 62125695688745) (lf 1144008871808450604) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107586627) (lf 9372063007504822370404) (lf 6107586627) (lf 6107586627)) (node (lf 132507191877809) (lf 8559982882616152113166) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416458905) (lf 1035923580867362862) (lf 1818684) (lf 12416458905)) (node (lf 12013854871) (lf 9298140893534214635566) (lf 12013854871) (lf 12013854871)) (node (lf 122610245066907) (lf 1022431474689376278) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114783959) (lf 999887088138846228) (lf 17114783959) (lf 17114783959))) (node (node (lf 8338730055520019054755) (lf 125353386082382) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 2089151) (lf 981886979388588090) (lf 2089151) (lf 2089151)) (node (lf 130307766132933) (lf 15235153968) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227913) (lf 999903580947726358) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253511) (lf 3408207) (lf 8117450185926272122912) (lf 1253511)) (node (lf 59926672416781) (lf 1135039055815114759) (lf 59926672416781) (lf 59926672416781)) (node (lf 5033730061) (lf 131956428636256) (lf 5033730061) (lf 5033730061)) (node (lf 2056363) (lf 999895883695128588) (lf 2056363) (lf 2056363))) (node (node (lf 14027071633) (lf 3416479) (lf 122057602334768) (lf 14027071633)) (node (lf 132503030833297) (lf 9371927868729675431980) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748119) (lf 1022418279878557708) (lf 119311441748119) (lf 119311441748119)) (node (lf 974931) (lf 6789149494732342476814) (lf 974931) (lf 974931))) (node (node (lf 10805797013) (lf 12080021509) (lf 999907982081310788) (lf 10805797013)) (node (lf 1405189058262892568) (lf 9372062977818008420398) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 138553499295962) (lf 16845586458) (lf 138553499295962) (lf 138553499295962)) (node (lf 136905641107641) (lf 1044916484390223892) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8412526037914533249156) (lf 14630821978) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13356277955) (lf 8412679170193105797178) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 1859644) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162391) (lf 7674566195271317061658) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 7969930273233320935450) (lf 1335429)) (node (lf 3288670247) (lf 16912539772) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 9372080998813587701818) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 122059750137936) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403029131) (lf 3318163) (lf 8560081973902582349860) (lf 10403029131)) (node (lf 34637770743847) (lf 9371729710346070769708) (lf 34637770743847) (lf 34637770743847)) (node (lf 12322920481182758551566) (lf 9298140915524447191126) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1135039063399366828) (lf 999920072951300108) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1243006692703223812) (lf 837764092583575557) (lf 104465953177656) (lf 1243006692703223812)) (node (lf 33538930286629) (lf 9150395804158429397038) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691792317210438467608) (lf 1022431474152505358) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1728691) (lf 999906878945787918) (lf 1728691) (lf 1728691))) (node (node (lf 4228128791) (lf 1135006071070359604) (lf 14899871824) (lf 4228128791)) (node (lf 34638710399003) (lf 125356405981236) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025212121) (lf 16845635616) (lf 123710025212121) (lf 123710025212121)) (node (lf 14020088513050675216444) (lf 7969687076654419230742) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 565253) (lf 3178809) (lf 999890387479085088) (lf 565253)) (node (lf 12416589993) (lf 1035947770123173978) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 1117018059967332430) (lf 5973286981) (lf 5973286981)) (node (lf 136904835899561) (lf 15571116136) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3154255887) (lf 3309929) (lf 108862657576996) (lf 3154255887)) (node (lf 105015105872015) (lf 8412553061706957799468) (lf 105015105872015) (lf 105015105872015)) (node (lf 132506252353737) (lf 9298276025712291807322) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040911023) (lf 999881590177972238) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410069) (lf 810743599364210734) (lf 12751192124) (lf 3825410069)) (node (lf 9002839869819446395028) (lf 117659421818926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867454455960) (lf 1022425976996937748) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2023543) (lf 5903633724897170210836) (lf 2023543) (lf 2023543))) (node (node (lf 1319057) (lf 1135009369605242938) (lf 1319057) (lf 1319057)) (node (lf 68723570810925) (lf 8855464075059188760628) (lf 68723570810925) (lf 68723570810925)) (node (lf 811075) (lf 1022431475763118118) (lf 811075) (lf 811075)) (node (lf 1148555360443547838) (lf 6789149499130388987926) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 335879) (lf 3178821) (lf 855771894291857440) (lf 335879)) (node (lf 11745452171) (lf 1135032459349426276) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 136353804124246) (lf 1663051) (lf 1663051)) (node (lf 109412288176133264657432618) (lf 7231844329804901122060) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957261) (lf 3424627) (lf 999906880556400678) (lf 5435957261)) (node (lf 11216124826914795126800) (lf 125355869110316) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 9372063008604333998182) (lf 14430134419) (lf 14430134419)) (node (lf 132506789224625) (lf 6493974567954688507918) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269787) (lf 1080959577141149742) (lf 999907981678657598) (lf 1269787)) (node (lf 16577257623) (lf 9371954891426951331886) (lf 16577257623) (lf 16577257623)) (node (lf 9224371956933029609626) (lf 1044959918186889238) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023639) (lf 7010501419716539875348) (lf 2023639) (lf 2023639))) (node (node (lf 88253503491431971867082756) (lf 131950321729614) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 1116994970222968890) (lf 17114325167) (lf 17114325167)) (node (lf 134705543946405) (lf 1022425979412856888) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195149) (lf 108861718052886) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253509) (lf 3244369) (lf 7969930276531855818784) (lf 1253509)) (node (lf 90673421238059478307651596) (lf 1144046255808168048) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7315628113) (lf 126459138850916) (lf 7315628113) (lf 7315628113)) (node (lf 7584194661) (lf 7305739392490930634764) (lf 7584194661) (lf 7584194661))) (node (node (lf 1543675923) (lf 3539325) (lf 104465416306736) (lf 1543675923)) (node (lf 1466419) (lf 9298185928430976794668) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 1022431474018287628) (lf 119311441649815) (lf 119311441649815)) (node (lf 679987) (lf 7674638246268285353998) (lf 679987) (lf 679987))) (node (node (lf 14832328853) (lf 963869285364187188) (lf 118760409858116) (lf 14832328853)) (node (lf 1515701) (lf 7896044232040197341236) (lf 1515701) (lf 1515701)) (node (lf 140202699612375) (lf 1022408385615937568) (lf 140202699612375) (lf 140202699612375)) (node (lf 1121531563521802424) (lf 7674728321559367811092) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 56628003282983) (lf 15033171975) (lf 56628003282983) (lf 56628003282983)) (node (lf 14161600707) (lf 8855419042361449857082) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 1022431477373730878) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293463) (lf 87971265249306) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 90119) (lf 3211553) (lf 96767358402586) (lf 90119)) (node (lf 10847144907794593103878) (lf 15435874309) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6778593349) (lf 9298167921729048674362) (lf 6778593349) (lf 6778593349)) (node (lf 9076843046387410583718) (lf 15235317828) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1646737) (lf 3211609) (lf 118757993938976) (lf 1646737)) (node (lf 792728653582860428) (lf 1144050653720461432) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12249052440094292082700) (lf 131956831289446) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 893029) (lf 7674701295563557027852) (lf 893029) (lf 893029))) (node (node (lf 10403094675) (lf 3473791) (lf 114361021104176) (lf 10403094675)) (node (lf 12550840499) (lf 9371981911925203976236) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 1022398488803180558) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007251) (lf 122055320633358) (lf 2007251) (lf 2007251))) (node (node (lf 14832279693) (lf 1026919680013271092) (lf 999913479773749318) (lf 14832279693)) (node (lf 1515673) (lf 9150422829054728552500) (lf 1515673) (lf 1515673)) (node (lf 139653010940118) (lf 124805307662368) (lf 139653010940118) (lf 139653010940118)) (node (lf 1024123) (lf 999917874464882708) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597575) (lf 3522861) (lf 999920073890824218) (lf 1597575)) (node (lf 7046766629) (lf 981902372551442437) (lf 7046766629) (lf 7046766629)) (node (lf 963880284776317062) (lf 16107044942) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108608659657) (lf 1022438076188426328) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 13624270987) (lf 3375461) (lf 101166076067876) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 8264952087519248678956) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223439) (lf 9372081014206750490710) (lf 6510223439) (lf 6510223439)) (node (lf 7584210991) (lf 81373390077966) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 11543814188) (lf 108863999754296) (lf 1237015)) (node (lf 93091568007182266614972436) (lf 8855274920576303972398) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 136904298930391) (lf 1044959917650018318) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121131061) (lf 7969930266636251168782) (lf 8121131061) (lf 8121131061))) (node (node (lf 4228046863) (lf 102263641718842) (lf 14899970140) (lf 4228046863)) (node (lf 94905178124557991190806554) (lf 139650057355316) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025113761) (lf 137999715631140) (lf 123710025113761) (lf 123710025113761)) (node (lf 139105000128732) (lf 6125039690877872898070) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 1105927) (lf 3359035) (lf 7010555469509138186272) (lf 1105927)) (node (lf 3959791659) (lf 1144034160575987719) (lf 3959791659) (lf 3959791659)) (node (lf 13490512069) (lf 1144040757645852750) (lf 13490512069) (lf 13490512069)) (node (lf 8855486620552901755048) (lf 78074720927756) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 783705509597364358) (lf 3506539) (lf 127554355527716) (lf 783705509597364358)) (node (lf 8781505959783715651726) (lf 11543363628) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131956429430928) (lf 9298240000213807661152) (lf 131956429430928) (lf 131956429430928)) (node (lf 13577312605488510992464) (lf 6493947546356924235790) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268893333) (lf 963865983540641797) (lf 13288128572) (lf 10268893333)) (node (lf 12819308711) (lf 136351119769646) (lf 12819308711) (lf 12819308711)) (node (lf 12765696388745191309338) (lf 16845537300) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8523800663) (lf 84672327663636) (lf 8523800663) (lf 8523800663))) (node (node (lf 2617548835) (lf 1105998) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 9150620987438333214772) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 138000520937520) (lf 1859747) (lf 1859747)) (node (lf 3326211) (lf 101165136543766) (lf 3326211) (lf 3326211)))) (node (node (node (lf 598033) (lf 3227975) (lf 10737909792) (lf 598033)) (node (lf 26941055131685) (lf 1117019160485757030) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107521035) (lf 126458467762266) (lf 6107521035) (lf 6107521035)) (node (lf 1941675) (lf 738667308729532428) (lf 1941675) (lf 1941675))) (node (node (lf 10805715087) (lf 3424633) (lf 999917875672842278) (lf 10805715087)) (node (lf 11879702697) (lf 139649520484396) (lf 11879702697) (lf 11879702697)) (node (lf 48934106587207) (lf 1022395190134030348) (lf 48934106587207) (lf 48934106587207)) (node (lf 1085498367650955440) (lf 7969714093854136991758) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12550627475) (lf 1144009971319816197) (lf 999917877283455038) (lf 12550627475)) (node (lf 1107989974287171734) (lf 9150620984139798331438) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 68725987057755) (lf 1022421579353014298) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872496543863466033208) (lf 96766955749396) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 125905692565667) (lf 138547391594574) (lf 125905692565667) (lf 125905692565667)) (node (lf 104465954111648) (lf 123157785346106) (lf 104465954111648) (lf 104465954111648)) (node (lf 9003074083391570215076) (lf 16845832248) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244303) (lf 999920073622388758) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286731) (lf 3457315) (lf 10335256602) (lf 286731)) (node (lf 11745419427) (lf 16643981317) (lf 11745419427) (lf 11745419427)) (node (lf 1026930679425286276) (lf 9298185936127558189114) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755045) (lf 124809469542470) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7379454317793767374980) (lf 3342681) (lf 127554087092256) (lf 7379454317793767374980)) (node (lf 1062944631225090188) (lf 783720898397323308) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124504285802430476) (lf 136355548954736) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 892973) (lf 107761535320076) (lf 892973) (lf 892973))) (node (node (lf 12013723795) (lf 139647037456389) (lf 14899609648) (lf 12013723795)) (node (lf 1466531) (lf 9372080991117006307372) (lf 1466531) (lf 1466531)) (node (lf 9076770979996205891734) (lf 1022405085873045518) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023635) (lf 7674701296663068655630) (lf 2023635) (lf 2023635))) (node (node (lf 120957017735308) (lf 1035926879402246196) (lf 120959567364166) (lf 120957017735308)) (node (lf 12416622761) (lf 1008905279020580916) (lf 12416622761) (lf 12416622761)) (node (lf 53332555800609) (lf 1022431475360464928) (lf 53332555800609) (lf 53332555800609)) (node (lf 2072827) (lf 127553281785876) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335443) (lf 3244337) (lf 6493992592248802672672) (lf 1335443)) (node (lf 11342766245) (lf 1080981567239487574) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575395639430) (lf 1135024762163740750) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 15235481688) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155085) (lf 3506533) (lf 122056797028388) (lf 1155085)) (node (lf 97318524510351) (lf 9150395803058917769260) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192783) (lf 8855473103149164445786) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735119) (lf 6493929531958414721038) (lf 8523735119) (lf 8523735119))) (node (node (lf 963853893275631750) (lf 1035922481355735084) (lf 118759604551736) (lf 963853893275631750)) (node (lf 99517816152213) (lf 981880382318821422) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930377) (lf 1022405086275698708) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980582645) (lf 8117540248023215046670) (lf 16980582645) (lf 16980582645))) (node (node (lf 1288063580033433614) (lf 963872580610506757) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 1126004372998078618) (lf 9150566944242804670516) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709622460577) (lf 1022435873675477028) (lf 123709622460577) (lf 123709622460577)) (node (lf 14093884496544902529086) (lf 7231844335302459260950) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 581639) (lf 3506491) (lf 8560081971703559094304) (lf 581639)) (node (lf 3959775267) (lf 1035953267547095140) (lf 3959775267) (lf 3959775267)) (node (lf 14027399365) (lf 1135043453861691470) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 7674512144379207122956) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 3408241) (lf 96768163708966) (lf 1187857)) (node (lf 26941189365801) (lf 1080958476085739564) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107619411) (lf 9371981942711529554020) (lf 6107619411) (lf 6107619411)) (node (lf 13577312604388730732592) (lf 7969687072256372719630) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805780629) (lf 1026916381478387758) (lf 14496235580) (lf 10805780629)) (node (lf 16577405079) (lf 9298122879135705120814) (lf 16577405079) (lf 16577405079)) (node (lf 122610379350171) (lf 1022413882503069718) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712130775) (lf 720657308266528788) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476967587) (lf 123154362794062) (lf 11476967587) (lf 11476967587)) (node (lf 12819325103) (lf 9372062981116543303732) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280644) (lf 1022438073504071728) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3383707) (lf 7674701301061115166742) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760605869320014184452) (lf 3457357) (lf 999903581618815008) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 1117024657037197319) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241787979) (lf 139652607492186) (lf 6241787979) (lf 6241787979)) (node (lf 1958059) (lf 90169349013516) (lf 1958059) (lf 1958059))) (node (node (lf 11879456909) (lf 3219847) (lf 8560118009296671146032) (lf 11879456909)) (node (lf 132503030833321) (lf 8855419034664868462636) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104419007622332438) (lf 1022407284762116108) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 958547) (lf 87970459942926) (lf 958547) (lf 958547))) (node (node (lf 14698373275) (lf 98964972617780) (lf 1044957172092174398) (lf 14698373275)) (node (lf 66524279119897) (lf 9298239972726016966702) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101305051) (lf 138003608715290) (lf 15101305051) (lf 15101305051)) (node (lf 136905775325369) (lf 855765297222090772) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 125906229502117) (lf 14362001413) (lf 125906229502117) (lf 125906229502117)) (node (lf 104465954111648) (lf 136351925076026) (lf 104465954111648) (lf 104465954111648)) (node (lf 57731273252903) (lf 124809065988156) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277077) (lf 6125039693076896153626) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 8560145018799807512602) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 16912449541) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 9372026955618059157562) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 16845946950) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2885787659) (lf 3473755) (lf 792723698397610020) (lf 2885787659)) (node (lf 34637904994343) (lf 8855220876281263800364) (lf 34637904994343) (lf 34637904994343)) (node (lf 61028197523471) (lf 139654620758136) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980484325) (lf 114358605185036) (lf 16980484325) (lf 16980484325))) (node (node (lf 7748434236364146507923) (lf 810742499852582956) (lf 122058139205688) (lf 7748434236364146507923)) (node (lf 1482805) (lf 8264952088618760306734) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 124804099702798) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056371) (lf 8560145012202737745934) (lf 2056371) (lf 2056371))) (node (node (lf 2214813711) (lf 1080962875676033076) (lf 118761215164496) (lf 2214813711)) (node (lf 16711622809) (lf 117659824472116) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401323098144) (lf 1044923081460310048) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 2072701) (lf 7010456384819777716246) (lf 2072701) (lf 2072701)))) (node (node (node (lf 106501) (lf 3424565) (lf 8560027928508030550048) (lf 106501)) (node (lf 11879653541) (lf 1026940568519524357) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 1080987063388209230) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388489) (lf 16846127196) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11611021453) (lf 3424615) (lf 104464611000356) (lf 11611021453)) (node (lf 105015240155279) (lf 102266124582956) (lf 105015240155279) (lf 105015240155279)) (node (lf 7583965201) (lf 9150666044325327929434) (lf 7583965201) (lf 7583965201)) (node (lf 17114734831) (lf 7305586271203111387150) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825410071) (lf 1135001673023848492) (lf 882809985133166652) (lf 3825410071)) (node (lf 828761849185206420) (lf 1116988373153202222) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1117015867454570648) (lf 124804502355988) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980549813) (lf 120955809267726) (lf 16980549813) (lf 16980549813))) (node (node (lf 1297089471455625232) (lf 1080966174076698682) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 33539064504365) (lf 9298167918430513791028) (lf 33539064504365) (lf 33539064504365)) (node (lf 1013430876934635680) (lf 1022418281623388198) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 140203773386943) (lf 999887088273063958) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1630343) (lf 3309885) (lf 999900283083882528) (lf 1630343)) (node (lf 12550774955) (lf 1080989262411497479) (lf 12550774955) (lf 12550774955)) (node (lf 15638077641) (lf 123159664394326) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 82472767504396) (lf 909355) (lf 909355))) (node (node (lf 5435957263) (lf 3506545) (lf 11140562982) (lf 5435957263)) (node (lf 62125695688721) (lf 117659287601196) (lf 62125695688721) (lf 62125695688721)) (node (lf 6107586579) (lf 9372081021903331885156) (lf 6107586579) (lf 6107586579)) (node (lf 132507057856721) (lf 84671925010446) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14563942553) (lf 1080959575597105157) (lf 15570108476) (lf 14563942553)) (node (lf 12819161239) (lf 9371927869829187059758) (lf 12819161239) (lf 12819161239)) (node (lf 122610245001371) (lf 1022435872735952918) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089207) (lf 8560009907512451268628) (lf 2089207) (lf 2089207))) (node (node (lf 1351717) (lf 126452763508814) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 1008908577555464250) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132901) (lf 16845766704) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260681) (lf 8560145016600784257046) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384583) (lf 3440975) (lf 107762877497376) (lf 1384583)) (node (lf 33538124849165) (lf 1135039056553410672) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241738765) (lf 136354475212896) (lf 6241738765) (lf 6241738765)) (node (lf 1663147) (lf 8560081960708442816524) (lf 1663147) (lf 1663147))) (node (node (lf 14027202705) (lf 3441021) (lf 1044931877553012784) (lf 14027202705)) (node (lf 16174686377) (lf 8855446056262632734764) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881991) (lf 124803965485068) (lf 122610110881991) (lf 122610110881991)) (node (lf 974899) (lf 7674593210272011567118) (lf 974899) (lf 974899))) (node (node (lf 10805797005) (lf 12080685108) (lf 108864805060676) (lf 10805797005)) (node (lf 11511308765289616048152) (lf 9372080992216517935150) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123710025195735) (lf 738678306463055904) (lf 123710025195735) (lf 123710025195735)) (node (lf 136904835801273) (lf 9932603412) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8412526040113556504708) (lf 14630838362) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624713411) (lf 8855401027962940342330) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 1007676) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211543) (lf 7969714100451206758426) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 8117504225823265783834) (lf 1597573)) (node (lf 3825541159) (lf 17046683653) (lf 3825541159) (lf 3825541159)) (node (lf 118210990497987) (lf 14362001486) (lf 118210990497987) (lf 118210990497987)) (node (lf 66528037642281) (lf 124809469624400) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476770955) (lf 3375457) (lf 96768029491236) (lf 11476770955)) (node (lf 25841409253391) (lf 6862999537914772619308) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920481182758518798) (lf 9298167937122211463254) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1957999) (lf 120955675049996) (lf 1957999) (lf 1957999))) (node (node (lf 1243022086067363844) (lf 837764097616855084) (lf 7305793459875714990136) (lf 1243022086067363844)) (node (lf 33538930286613) (lf 9297969756748374245422) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900403601495359512) (lf 1022435872199081998) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9224480056518695862450) (lf 107761669537806) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4228128783) (lf 1135006071204577332) (lf 127557308317776) (lf 4228128783)) (node (lf 94905178124558541550665770) (lf 126455917625396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025212113) (lf 1022408385884373028) (lf 123710025212113) (lf 123710025212113)) (node (lf 14020088513050138345532) (lf 8117261029244364079126) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1155205) (lf 3211577) (lf 8560036935707285307424) (lf 1155205)) (node (lf 15637815465) (lf 1080983764853276677) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 1135032458745249870) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803273) (lf 5903597691702104670220) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5301739535) (lf 3359083) (lf 114360215797796) (lf 5301739535)) (node (lf 131403384938639) (lf 8855274919476792344620) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353681) (lf 9372063002007264231514) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718383) (lf 8559964868217642598414) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893717) (lf 837765197128482862) (lf 936856480001851452) (lf 5972893717)) (node (lf 1098977826827436180) (lf 119858445107246) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1794139) (lf 1022435872601735188) (lf 1794139) (lf 1794139)) (node (lf 8523817079) (lf 7969669061156398088212) (lf 8523817079) (lf 8523817079))) (node (node (lf 15100813457) (lf 1144016568389681157) (lf 15100813457) (lf 15100813457)) (node (lf 1423171021246464044) (lf 9150611980239078457396) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 811043) (lf 1044959919260631078) (lf 811043) (lf 811043)) (node (lf 9408965512754617893054) (lf 91269531746326) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 598023) (lf 3195205) (lf 936836688792485920) (lf 598023)) (node (lf 12550758563) (lf 1135032459483644004) (lf 12550758563) (lf 12550758563)) (node (lf 647243) (lf 138552827412566) (lf 647243) (lf 647243)) (node (lf 1958125) (lf 7674566187574735667212) (lf 1958125) (lf 1958125))) (node (node (lf 3288604689) (lf 3473779) (lf 999907980068044838) (lf 3288604689)) (node (lf 11216124826914795094032) (lf 126455380754476) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569923) (lf 9372081023002843512934) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919587536) (lf 720654009731645454) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3959644179) (lf 1116988373152940039) (lf 108864402407486) (lf 3959644179)) (node (lf 855785096216887446) (lf 9150611976940543574062) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9224362949183415074970) (lf 15234940950) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2039929) (lf 8117306064141126238228) (lf 2039929) (lf 2039929))) (node (node (lf 88255274414891845003001860) (lf 131950455947342) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819308721) (lf 1135009369000886330) (lf 12819308721) (lf 12819308721)) (node (lf 9003074085041039229124) (lf 1022431476971077688) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244301) (lf 7969930271034297679894) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384581) (lf 3260753) (lf 8117504229121800667168) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 1135043453861691397) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6241787917) (lf 131956697071716) (lf 6241787917) (lf 6241787917)) (node (lf 8389533805) (lf 7674674273965792755724) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812111379) (lf 3359103) (lf 107763951239216) (lf 1812111379)) (node (lf 3959857203) (lf 9371972904725949218860) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631447) (lf 1022438071088152588) (lf 122609976631447) (lf 122609976631447)) (node (lf 111830139851395718072385586) (lf 96766553096206) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832328845) (lf 981883683739484212) (lf 999920076709396548) (lf 14832328845)) (node (lf 12416622761) (lf 8043618184630142189620) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621479638) (lf 792721501991600160) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9187586568371679461560) (lf 107762072190996) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10846892702916925472774) (lf 15033491552) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14161633475) (lf 9150566947541339553850) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 138003609010238) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326231) (lf 90170288537626) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155655) (lf 3244321) (lf 999900282681229338) (lf 155655)) (node (lf 11342766243) (lf 15436128358) (lf 11342766243) (lf 11342766243)) (node (lf 11953940559313576148996) (lf 9371954898024021098554) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870067985174806694) (lf 16845930564) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1384601) (lf 3227993) (lf 999920074293477408) (lf 1384601)) (node (lf 1062946280693907620) (lf 1144050653250650119) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12249124497688330010636) (lf 136354877866086) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 7315693613) (lf 999903580276637708) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013707411) (lf 3506559) (lf 999917876343930928) (lf 12013707411)) (node (lf 12148170915) (lf 9372026947921477763116) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571270) (lf 1022399588314824718) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007219) (lf 9529950222) (lf 2007219) (lf 2007219))) (node (node (lf 87971266199692) (lf 1026919677798285319) (lf 114362497499206) (lf 87971266199692)) (node (lf 2039993) (lf 9371783757939645825076) (lf 2039993) (lf 2039993)) (node (lf 139652943790294) (lf 882793494539173920) (lf 139652943790294) (lf 139652943790294)) (node (lf 1040507) (lf 118757188632596) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1204363) (lf 3457327) (lf 1044957169676255258) (lf 1204363)) (node (lf 3825606697) (lf 1026938369496236037) (lf 3825606697) (lf 3825606697)) (node (lf 1035937878814244998) (lf 16643981390) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608659625) (lf 124809469689944) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11476885643) (lf 3391845) (lf 855774093315112996) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 8412526040109193527340) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965263) (lf 8855464095949909688410) (lf 7583965263) (lf 7583965263)) (node (lf 8523735143) (lf 5682272792713718054926) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256777027746147745798) (lf 11543085063) (lf 8117504242315940200504) (lf 10256777027746147745798)) (node (lf 93091568025196665124454420) (lf 9150422825756193669166) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709622509721) (lf 15234875406) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389566565) (lf 8117504219226196017166) (lf 8389566565) (lf 8389566565))) (node (node (lf 1288063580436119574) (lf 12482723845) (lf 127558113624156) (lf 1288063580436119574)) (node (lf 105015911276699) (lf 9298122882434240004148) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709890961617) (lf 1022424878559035428) (lf 123709890961617) (lf 123709890961617)) (node (lf 139105000063196) (lf 6493974572352735019030) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 122887) (lf 3391803) (lf 7231916398394055458848) (lf 122887)) (node (lf 3154468899) (lf 1035951068658057312) (lf 3154468899) (lf 3154468899)) (node (lf 14027399367) (lf 1117024657037197390) (lf 14027399367) (lf 14027399367)) (node (lf 9150634525732254580904) (lf 6051198665889813790732) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 79174434898054) (lf 3539307) (lf 6789194543922755797030) (lf 79174434898054)) (node (lf 8781505959783715618958) (lf 981879282807193644) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080987069898621072) (lf 9372026976508780085344) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13577312605488510992432) (lf 7010456380421731205134) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805780631) (lf 963865986829303854) (lf 972891874627551292) (lf 10805780631)) (node (lf 12819308695) (lf 138550143057966) (lf 12819308695) (lf 12819308695)) (node (lf 104576584816600607743361050) (lf 1022401787874983958) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 7986798679) (lf 6051252713483388846100) (lf 7986798679) (lf 7986798679))) (node (node (lf 2886000675) (lf 117656804573262) (lf 2886000675) (lf 2886000675)) (node (lf 8523341883) (lf 9298194940028278063156) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 1022425978875985968) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 855766396733718550) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335897) (lf 3293511) (lf 7674701306558673305632) (lf 335897)) (node (lf 26941055131661) (lf 1135033558995271782) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 131956025983066) (lf 14698504387) (lf 14698504387)) (node (lf 1958115) (lf 7010501415318493364236) (lf 1958115) (lf 1958115))) (node (node (lf 11879456911) (lf 3449251) (lf 118758396592166) (lf 11879456911)) (node (lf 11879702673) (lf 9298122878036193493036) (lf 11879702673) (lf 11879702673)) (node (lf 48934106488855) (lf 1022399588180606988) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085497268139327664) (lf 8117288046444081840142) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14698111123) (lf 1144009971790233646) (lf 118760007204926) (lf 14698111123)) (node (lf 1107989973884518550) (lf 9298194936729743179822) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8389369947) (lf 1022431474957811738) (lf 8389369947) (lf 8389369947)) (node (lf 113643491687329514818043960) (lf 7010591491709087449108) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 125906229436579) (lf 138547525812302) (lf 125906229436579) (lf 125906229436579)) (node (lf 12752191664) (lf 125356808634426) (lf 12752191664) (lf 12752191664)) (node (lf 1892455) (lf 124807723647036) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 120956346138646) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286739) (lf 3178789) (lf 7674701303260138422298) (lf 286739)) (node (lf 127005338427555) (lf 16644087928) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026930679425286276) (lf 9371972912422530613306) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498697) (lf 138003609075782) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1138699) (lf 3359067) (lf 7674593222366639472676) (lf 1138699)) (node (lf 1062946280693858444) (lf 95669054717996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535523139599) (lf 138554572243056) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175177957) (lf 999907978323214348) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161207443) (lf 783720902088310828) (lf 127555160834096) (lf 14161207443)) (node (lf 1466515) (lf 6862999539014284247086) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061472918) (lf 1022407284896333838) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023603) (lf 7969849201842958352398) (lf 2023603) (lf 2023603))) (node (node (lf 120956615032972) (lf 1080962874132037637) (lf 14899789894) (lf 120956615032972)) (node (lf 12416622745) (lf 1080962874132250676) (lf 12416622745) (lf 12416622745)) (node (lf 53332555735073) (lf 1022435873407041568) (lf 53332555735073) (lf 53332555735073)) (node (lf 2089211) (lf 5903651740395191353366) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597587) (lf 3260721) (lf 6789140497428692369440) (lf 1597587)) (node (lf 11879653543) (lf 1080981567373705302) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 1080983764853276750) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 16846094424) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3020038157) (lf 3539301) (lf 11006345252) (lf 3020038157)) (node (lf 105015240155303) (lf 9297969755648862617644) (lf 105015240155303) (lf 105015240155303)) (node (lf 6510223433) (lf 9150621008329054142554) (lf 6510223433) (lf 6510223433)) (node (lf 8523735087) (lf 675618013457858574) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253401) (lf 1080958477495304236) (lf 120958627840056) (lf 1253401)) (node (lf 101716973625493) (lf 1008901980485697582) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930329) (lf 1022407285298987028) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712114405) (lf 999917874062229518) (lf 16712114405) (lf 16712114405))) (node (node (lf 1318945) (lf 1008908577555300359) (lf 1318945) (lf 1318945)) (node (lf 1126004372998013082) (lf 9298140896832749518900) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1013431976714764448) (lf 1044959919126413348) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1720444884832141374) (lf 7674566193072293806102) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1171591) (lf 3522875) (lf 96767761055776) (lf 1171591)) (node (lf 3959775243) (lf 1035953267681312868) (lf 3959775243) (lf 3959775243)) (node (lf 14564270277) (lf 1144050653250650190) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 81373255860236) (lf 893003) (lf 893003))) (node (node (lf 1140973581) (lf 3441009) (lf 8560118003799113007142) (lf 1140973581)) (node (lf 26941189365777) (lf 1116987273641574444) (lf 26941189365777) (lf 26941189365777)) (node (lf 5839151171) (lf 9298240002412830916708) (lf 5839151171) (lf 5839151171)) (node (lf 132507192074449) (lf 8117261024846317568014) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416393365) (lf 1026916381612605486) (lf 122060555386940) (lf 12416393365)) (node (lf 12819259559) (lf 8855419035764380090414) (lf 12819259559) (lf 12819259559)) (node (lf 121510733439179) (lf 124804636573718) (lf 121510733439179) (lf 121510733439179)) (node (lf 2040055) (lf 7674566191972782178324) (lf 2040055) (lf 2040055))) (node (node (lf 12013838499) (lf 125351037091845) (lf 12013838499) (lf 12013838499)) (node (lf 17114325179) (lf 9372080995515052818484) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280612) (lf 1044959919931719728) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178761) (lf 7969849206241004863510) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1106053) (lf 3490125) (lf 104464342564896) (lf 1106053)) (node (lf 33538393350157) (lf 1135039055815114757) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436432397) (lf 125359358771296) (lf 5436432397) (lf 5436432397)) (node (lf 1859787) (lf 999890386136907788) (lf 1859787) (lf 1859787))) (node (node (lf 14026940557) (lf 3375485) (lf 101166881374256) (lf 14026940557)) (node (lf 11879686289) (lf 9150566939844758159404) (lf 11879686289) (lf 11879686289)) (node (lf 122610110882003) (lf 1022408384273760268) (lf 122610110882003) (lf 122610110882003)) (node (lf 958515) (lf 7674584203072756809742) (lf 958515) (lf 958515))) (node (node (lf 120409073868939) (lf 98961281417223) (lf 14899724350) (lf 120409073868939)) (node (lf 1405154423310975000) (lf 9372026949020989390894) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 16980353243) (lf 1044959918455324698) (lf 16980353243) (lf 16980353243)) (node (lf 136905641238745) (lf 990873288056471572) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6641602578041397330052) (lf 14362402902) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12349472928) (lf 138550948364346) (lf 12349472928) (lf 12349472928)) (node (lf 108203214782563847118798918) (lf 127558583386172) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293461) (lf 7010483408616565243930) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 104463939911706) (lf 1138821)) (node (lf 1384489) (lf 16912523388) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 9298276008120105762874) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642341) (lf 1022435876628267088) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033271307) (lf 3490139) (lf 7010555471708161441828) (lf 5033271307)) (node (lf 26941189316623) (lf 9150368781461153497132) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758551622) (lf 139654889193596) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15906676909) (lf 999917873928011788) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 810742494416699399) (lf 12348522552) (lf 1220629)) (node (lf 33538930286643) (lf 8412526041208705155118) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769417) (lf 1022425976594284558) (lf 66526963769417) (lf 66526963769417)) (node (lf 1859795) (lf 104463134605326) (lf 1859795) (lf 1859795))) (node (node (lf 4228128795) (lf 1116991672560844852) (lf 999920077514702928) (lf 4228128795)) (node (lf 1531963) (lf 119858847760436) (lf 1531963) (lf 1531963)) (node (lf 1585320401323032608) (lf 1044959918857977888) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 14020088513050675347548) (lf 7231817313704694988822) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 172037) (lf 3473717) (lf 90170691190816) (lf 172037)) (node (lf 12416524453) (lf 1026940570734198874) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 1135030259721961550) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388457) (lf 1859806) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 774698310208405636) (lf 3457383) (lf 7674728330355460833316) (lf 774698310208405636)) (node (lf 131403519221903) (lf 8043618180232095678508) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192777) (lf 9298239996915272777818) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194287) (lf 7674521152677973508110) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972893719) (lf 1144008871808172037) (lf 122058541875260) (lf 5972893719)) (node (lf 1098979476296319140) (lf 1135002771931119662) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1117012018962432152) (lf 1022421578950361108) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16443547829) (lf 14899331086) (lf 16443547829) (lf 16443547829))) (node (node (lf 1319065) (lf 1080966174210916410) (lf 1319065) (lf 1319065)) (node (lf 68723570860085) (lf 9371954894725486215220) (lf 68723570860085) (lf 68723570860085)) (node (lf 827491) (lf 124805710315558) (lf 827491) (lf 827491)) (node (lf 1148555360443678942) (lf 87970996813846) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 139271) (lf 3350935) (lf 8560118000500578123808) (lf 139271)) (node (lf 11745452195) (lf 1080989263955099748) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 125358687682646) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 84671790792716) (lf 811051) (lf 811051))) (node (node (lf 2214731789) (lf 3539313) (lf 999903582021468198) (lf 2214731789)) (node (lf 62125695672361) (lf 119858310889516) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698602707) (lf 9298240003512342544486) (lf 14698602707) (lf 14698602707)) (node (lf 132507057856689) (lf 6051252710184853962766) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14564139161) (lf 1080959577006932014) (lf 999906882167013438) (lf 14564139161)) (node (lf 16577454247) (lf 8855446057362144362542) (lf 16577454247) (lf 16577454247)) (node (lf 9224371956933029675210) (lf 1022438071759241238) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781975) (lf 87970862596116) (lf 16577781975) (lf 16577781975))) (node (node (lf 55528894275619) (lf 126452897726542) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325103) (lf 1026922976333381690) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644005) (lf 124806918275128) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293449) (lf 104463671476246) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646727) (lf 3457359) (lf 999907979665391648) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 1144046255204073477) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6241787973) (lf 138553498501216) (lf 6241787973) (lf 6241787973)) (node (lf 9224444023323630321834) (lf 96766418878476) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7674638256168252850316) (lf 3473789) (lf 11811651632) (lf 7674638256168252850316)) (node (lf 16174686353) (lf 9298167914032467279916) (lf 16174686353) (lf 16174686353)) (node (lf 135804653084887) (lf 1022421578413490188) (lf 135804653084887) (lf 135804653084887)) (node (lf 811091) (lf 91268994875406) (lf 811091) (lf 811091))) (node (node (lf 14832378011) (lf 12080021511) (lf 999913479639531588) (lf 14832378011)) (node (lf 1405189058262794264) (lf 837768491972378676) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 140202833862875) (lf 1022407286104293408) (lf 140202833862875) (lf 140202833862875)) (node (lf 1121531563521933528) (lf 999903580813508628) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8412526040113757855876) (lf 15033171973) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161584323) (lf 9298122885732774887482) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 2056252) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227927) (lf 8117288053041151606810) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 114359544709146) (lf 1138823)) (node (lf 7046766631) (lf 17046741118) (lf 7046766631) (lf 7046766631)) (node (lf 127007083520195) (lf 14630469710) (lf 127007083520195) (lf 127007083520195)) (node (lf 108807751488355205487591464) (lf 1044959922079203408) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624254603) (lf 3408225) (lf 7010591500505180471332) (lf 13624254603)) (node (lf 34637770711055) (lf 810742496161595436) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920480632667160590) (lf 9298194958719975735382) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584211047) (lf 14899314700) (lf 7584211047) (lf 7584211047))) (node (node (lf 12147925139) (lf 837764092583575559) (lf 7674728341350577111096) (lf 12147925139)) (node (lf 31339638464533) (lf 9371756733043346669614) (lf 31339638464533) (lf 31339638464533)) (node (lf 103972048137830297584074776) (lf 1022438071222370318) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007157) (lf 7674737325460087685134) (lf 2007157) (lf 2007157))) (node (node (lf 1812127759) (lf 1144013270325116980) (lf 999920078051573848) (lf 1812127759)) (node (lf 94905178124558541550665754) (lf 131953475846196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025212065) (lf 1022413883442593828) (lf 123710025212065) (lf 123710025212065)) (node (lf 114852565098911132447113276) (lf 999883789738131478) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1220741) (lf 3227961) (lf 91270202834976) (lf 1220741)) (node (lf 15637881001) (lf 1080983766262743130) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 1144039658134208590) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803241) (lf 7010402336126691033100) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5301723147) (lf 3391851) (lf 999917875538624548) (lf 5301723147)) (node (lf 7010555477762724118670) (lf 9150422824656682041388) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131956429430984) (lf 9372081016405773746266) (lf 131956429430984) (lf 131956429430984)) (node (lf 1144046262788341934) (lf 82472901722126) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3825475609) (lf 837765197262700590) (lf 1044942872669356092) (lf 3825475609)) (node (lf 1098979476296204436) (lf 123156980039726) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 51133398278171) (lf 124809469132820) (lf 51133398278171) (lf 51133398278171)) (node (lf 8121147495) (lf 999881590580625428) (lf 8121147495) (lf 8121147495))) (node (node (lf 1843361) (lf 1144016568860000314) (lf 1843361) (lf 1843361)) (node (lf 1423205656064065580) (lf 9298185932829023305780) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1876195) (lf 15235072038) (lf 1876195) (lf 1876195)) (node (lf 3162371) (lf 7010555464011580047382) (lf 3162371) (lf 3162371)))) (node (node (node (lf 335877) (lf 3260741) (lf 990879885126238240) (lf 335877)) (node (lf 12550758539) (lf 1144039658134208517) (lf 12550758539) (lf 12550758539)) (node (lf 745547) (lf 139652339056726) (lf 745547) (lf 745547)) (node (lf 1941731) (lf 8117288045344570212364) (lf 1941731) (lf 1941731))) (node (node (lf 5436088337) (lf 3252619) (lf 108862791794726) (lf 5436088337)) (node (lf 11216124826914660876304) (lf 131952938975276) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569875) (lf 9298276037806919712880) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919587504) (lf 7010483402019495477262) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6107389979) (lf 1116988374160179246) (lf 7969930293024530235454) (lf 6107389979)) (node (lf 1107989974287270054) (lf 9298185929530488422446) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9224371956382669815962) (lf 16845553686) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66527500640313) (lf 8560027921910960783380) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88255274414894044227608580) (lf 136348368306254) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819308705) (lf 1144016568389845050) (lf 12819308705) (lf 12819308705)) (node (lf 9003074085041039229092) (lf 1022435875017654328) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260685) (lf 114359276273686) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646725) (lf 3424599) (lf 999913477223612448) (lf 1646725)) (node (lf 97318390292645) (lf 1135043454465704056) (lf 97318390292645) (lf 97318390292645)) (node (lf 7315628101) (lf 136354743648356) (lf 7315628101) (lf 7315628101)) (node (lf 925805) (lf 101164465455116) (lf 925805) (lf 925805))) (node (node (lf 5570207763) (lf 3383707) (lf 999907980739133488) (lf 5570207763)) (node (lf 3959840803) (lf 8855473077860397006892) (lf 3959840803) (lf 3959840803)) (node (lf 118211661586583) (lf 1044959917515800588) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023669) (lf 101164599672846) (lf 2023669) (lf 2023669))) (node (node (lf 10805747853) (lf 981883683873701940) (lf 120959433146436) (lf 10805747853)) (node (lf 12416622745) (lf 8264979113515059462196) (lf 12416622745) (lf 12416622745)) (node (lf 123160269373654) (lf 1022413883174158368) (lf 123160269373654) (lf 123160269373654)) (node (lf 1121531562716496056) (lf 999907978860085268) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 88859811084653856798556166) (lf 15301640197) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8338874188302428700867) (lf 9298140900131284402234) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 1022425980218163268) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408159) (lf 999890387076431898) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 286727) (lf 3277089) (lf 101165404979226) (lf 286727)) (node (lf 11745435815) (lf 15436144742) (lf 11745435815) (lf 11745435815)) (node (lf 125907571876035) (lf 8855464078357723643962) (lf 125907571876035) (lf 125907571876035)) (node (lf 1908841) (lf 1022435875957178438) (lf 1908841) (lf 1908841))) (node (node (lf 1646745) (lf 3277145) (lf 120957017227296) (lf 1646745)) (node (lf 8707655931444491223180) (lf 6641611587432091074604) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124504285802479628) (lf 138553901154406) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1024109) (lf 104463000387596) (lf 1024109) (lf 1024109))) (node (node (lf 14161191059) (lf 3539327) (lf 118759067680816) (lf 14161191059)) (node (lf 12148170899) (lf 9298276000423524368428) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 1022401787338113038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056439) (lf 7231979438893234110478) (lf 2056439) (lf 2056439))) (node (node (lf 990879889287708812) (lf 1026919680147488820) (lf 999917877820325958) (lf 990879889287708812)) (node (lf 16711622825) (lf 12080234548) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 1022424878290599968) (lf 1843297) (lf 1843297)) (node (lf 1007707) (lf 120956211920916) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1335435) (lf 3522863) (lf 14899429402) (lf 1335435)) (node (lf 7046832169) (lf 1035945571099918422) (lf 7046832169) (lf 7046832169)) (node (lf 8486466154191170060422) (lf 16912449614) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 138003609223256) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3424613) (lf 882795691481989156) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 8486313016404165951532) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436465169) (lf 9298185953719744233562) (lf 5436465169) (lf 5436465169)) (node (lf 7449927759) (lf 5903633721598635327502) (lf 7449927759) (lf 7449927759))) (node (node (lf 14429659287) (lf 1026915281966759980) (lf 114361557975096) (lf 14429659287)) (node (lf 101716973740197) (lf 9297996778346138517550) (lf 101716973740197) (lf 101716973740197)) (node (lf 136903762043081) (lf 16845488142) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389566517) (lf 999913476015652878) (lf 8389566517) (lf 8389566517))) (node (node (lf 1288063580436119566) (lf 12483338298) (lf 15571075176) (lf 1288063580436119566)) (node (lf 105015911211163) (lf 8412697181293080428596) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890961569) (lf 1022425978070679588) (lf 123709890961569) (lf 123709890961569)) (node (lf 2089087) (lf 720658407778156566) (lf 2089087) (lf 2089087)))) (node (node (node (lf 188423) (lf 3440955) (lf 7674638256163890004000) (lf 188423)) (node (lf 3959808043) (lf 1080987064797626464) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 1135039055815114830) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579047833768) (lf 6493920523659648335884) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 95667176464518) (lf 3285391) (lf 999895885439959078) (lf 95667176464518)) (node (lf 8781505959233624260750) (lf 1008900880974069804) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1080987069898621072) (lf 9372081019704308629600) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 111225344864161882050265136) (lf 7231817309306648477710) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12416393367) (lf 981880382318559237) (lf 990906273405468732) (lf 12416393367)) (node (lf 16577454265) (lf 139649654702126) (lf 16577454265) (lf 16577454265)) (node (lf 12765696388194831515674) (lf 1022405086409916438) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114800375) (lf 6493974571253223391252) (lf 17114800375) (lf 17114800375))) (node (node (lf 87650737709102135901454371) (lf 119852807864325) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8523341871) (lf 9371981916323250487348) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971941) (lf 1022431476434206768) (lf 59930430971941) (lf 59930430971941)) (node (lf 3514795) (lf 122055857504278) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598041) (lf 3342663) (lf 7969849211738563002400) (lf 598041)) (node (lf 33538124898341) (lf 1144040758115811430) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698504331) (lf 136354072559706) (lf 14698504331) (lf 14698504331)) (node (lf 2056431) (lf 7674584201973245181964) (lf 2056431) (lf 2056431))) (node (node (lf 14026940559) (lf 3473785) (lf 14899527718) (lf 14026940559)) (node (lf 16174686383) (lf 8265123224305089069100) (lf 16174686383) (lf 16174686383)) (node (lf 12618104419557713788998) (lf 1022401787203895308) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 974965) (lf 999887087736193038) (lf 974965) (lf 974965))) (node (node (lf 12550627467) (lf 1144009971924451374) (lf 999920076306743358) (lf 12550627467)) (node (lf 1515577) (lf 9371981913024715604014) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 1022435873004388378) (lf 8389402717) (lf 8389402717)) (node (lf 136905775456473) (lf 8117396136133673811988) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 99517413531813) (lf 139646433083397) (lf 99517413531813) (lf 99517413531813)) (node (lf 12752191648) (lf 126456320278586) (lf 12752191648) (lf 12752191648)) (node (lf 65428391796839) (lf 124807857881148) (lf 65428391796839) (lf 65428391796839)) (node (lf 3195157) (lf 14899396630) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 7969849208440028119066) (lf 548883)) (node (lf 15503515811) (lf 16643981319) (lf 15503515811) (lf 15503515811)) (node (lf 125357547602052) (lf 8855473085556978401338) (lf 125357547602052) (lf 125357547602052)) (node (lf 57731273498665) (lf 1044959921408114758) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1006739467) (lf 3391835) (lf 91270471270436) (lf 1006739467)) (node (lf 1433647) (lf 8043564137036567134252) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 139654083887216) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980517101) (lf 8117504218126684389388) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013756563) (lf 783720902222528556) (lf 855785088431390776) (lf 12013756563)) (node (lf 12550824099) (lf 810743595673223214) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 1022408384407977998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056419) (lf 8117423154432903200782) (lf 2056419) (lf 2056419))) (node (node (lf 120957017686156) (lf 1080962875541815348) (lf 127556637229126) (lf 120957017686156)) (node (lf 16711622837) (lf 1135006070466002996) (lf 16711622837) (lf 16711622837)) (node (lf 53332287299617) (lf 1022438072430329888) (lf 53332287299617) (lf 53332287299617)) (node (lf 2056411) (lf 6125012669280108625942) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597603) (lf 3309873) (lf 738678303845810208) (lf 1597603)) (node (lf 12416524455) (lf 1135024762902249558) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 1135026961187029070) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915945) (lf 124809469722716) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887652990688889487364) (lf 3359079) (lf 999903581887250468) (lf 9887652990688889487364)) (node (lf 97318524477583) (lf 9371756731943835041836) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965257) (lf 9298194960918998990938) (lf 7583965257) (lf 7583965257)) (node (lf 7449731119) (lf 7010438366023221690382) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677910037) (lf 1080958477629521964) (lf 14899675192) (lf 1677910037)) (node (lf 134702591025317) (lf 1026916379263615022) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117015867454570696) (lf 1022413882368851988) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712114357) (lf 118756785979406) (lf 16712114357) (lf 16712114357))) (node (node (lf 6509830169) (lf 1026922978548154426) (lf 6509830169) (lf 6509830169)) (node (lf 1126002723126591642) (lf 9371927873127721943092) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1013431976714698912) (lf 15235055652) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1720444884832075838) (lf 7969714098252183502870) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1237127) (lf 3178813) (lf 828750296393383968) (lf 1237127)) (node (lf 11745468587) (lf 1080989262411497477) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 1144052852273938510) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 7010438364923710062604) (lf 892971) (lf 892971))) (node (node (lf 2214731791) (lf 3457393) (lf 101166210285606) (lf 2214731791)) (node (lf 62125695688749) (lf 1135001672419491884) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839151123) (lf 9298276031209849946212) (lf 5839151123) (lf 5839151123)) (node (lf 132507192074417) (lf 999883789201260558) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14563877013) (lf 1035923580733145134) (lf 14764703804) (lf 14563877013)) (node (lf 12819259543) (lf 9150566940944269787182) (lf 12819259543) (lf 12819259543)) (node (lf 121510733373595) (lf 1022425977131155478) (lf 121510733373595) (lf 121510733373595)) (node (lf 17114783975) (lf 7969714097152671875092) (lf 17114783975) (lf 17114783975))) (node (node (lf 11476983971) (lf 125353251864654) (lf 11476983971) (lf 11476983971)) (node (lf 1564847) (lf 12482887738) (lf 1564847) (lf 1564847)) (node (lf 107598678076771388835266596) (lf 11811971120) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211529) (lf 8117423158830949711894) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1187975) (lf 3359055) (lf 7674728328156437577760) (lf 1187975)) (node (lf 59927477755949) (lf 1135039056419192944) (lf 59927477755949) (lf 59927477755949)) (node (lf 6241738821) (lf 126458870415456) (lf 6241738821) (lf 6241738821)) (node (lf 1859755) (lf 91268860657676) (lf 1859755) (lf 1859755))) (node (node (lf 11879587985) (lf 3391869) (lf 990888681219260464) (lf 11879587985)) (node (lf 16174686381) (lf 9298140892434703007788) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748167) (lf 1022413881831981068) (lf 119311441748167) (lf 119311441748167)) (node (lf 974947) (lf 90169483231246) (lf 974947) (lf 974947))) (node (node (lf 981886983751221386) (lf 98965106835508) (lf 127556100358206) (lf 981886983751221386)) (node (lf 1405189058262892584) (lf 9298276001523035996206) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 16980386013) (lf 15234973722) (lf 16980386013) (lf 16980386013)) (node (lf 136905641238713) (lf 122055723286548) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8412490009117514285188) (lf 14630469637) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4765294659) (lf 139650460008506) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 811068) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326229) (lf 7231844337501482516506) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 999907979262738458) (lf 1204357)) (node (lf 2751782949) (lf 16912449543) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 9372062984415078187066) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 1022438075651555408) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9597722763) (lf 3539291) (lf 999895885305741348) (lf 9597722763)) (node (lf 34637904994319) (lf 9297942734051098345516) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364581849158054887438) (lf 8855419057754612645974) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980484269) (lf 118756651761676) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182836929063844724740) (lf 810742499986800684) (lf 999903583229427768) (lf 10182836929063844724740)) (node (lf 31339638579237) (lf 8855247898978539700270) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526963769369) (lf 936826794463068174) (lf 66526963769369) (lf 66526963769369)) (node (lf 1859763) (lf 7674728318260832927758) (lf 1859763) (lf 1859763))) (node (node (lf 2214780943) (lf 1135006070465789957) (lf 120960238452816) (lf 2214780943)) (node (lf 34638710399019) (lf 123157382692916) (lf 34638710399019) (lf 34638710399019)) (node (lf 1585320401054597152) (lf 15235022880) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 14020088513050675347516) (lf 7674539171474529533974) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 303109) (lf 3522869) (lf 6789149504627947126816) (lf 303109)) (node (lf 15637749925) (lf 1026940570868416602) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 1144037459110920270) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 2056414) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171471) (lf 3506535) (lf 999907979933827108) (lf 1171471)) (node (lf 105015105904807) (lf 8264979109117012951084) (lf 105015105904807) (lf 105015105904807)) (node (lf 101553901350691461298454544) (lf 9372026973210245202010) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718439) (lf 8117243010447808053262) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797333) (lf 1144008871808172039) (lf 1044939574134423612) (lf 2214797333)) (node (lf 1098979476296319124) (lf 1144009971320078382) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9150593986187843141784) (lf 1130511268542185492) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1135043461982748852) (lf 127552879132686) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 15100813465) (lf 1116994971229945914) (lf 15100813465) (lf 15100813465)) (node (lf 68723570860077) (lf 8486529193584326639668) (lf 68723570860077) (lf 68723570860077)) (node (lf 843875) (lf 1022425978204897318) (lf 843875) (lf 843875)) (node (lf 1148555360443678910) (lf 90170020102166) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 204807) (lf 3547567) (lf 101165807632416) (lf 204807)) (node (lf 12550791339) (lf 1117018060974129252) (lf 12550791339) (lf 12550791339)) (node (lf 8560262142083443769540) (lf 131955757547606) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 614443) (lf 7010483400919983849484) (lf 614443) (lf 614443))) (node (node (lf 3288473613) (lf 3359091) (lf 104464745218086) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 123156845821996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 9298276032309361573990) (lf 14430134467) (lf 14430134467)) (node (lf 132507057660081) (lf 6125039686479826386958) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7969822190145161576596) (lf 1080959575597105159) (lf 107764890763326) (lf 7969822190145161576596)) (node (lf 16577454231) (lf 9298167915131978907694) (lf 16577454231) (lf 16577454231)) (node (lf 9224371956933029675162) (lf 124809469149206) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023655) (lf 6493992585651732906004) (lf 2023655) (lf 2023655))) (node (node (lf 55528894341157) (lf 131948912164869) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 1080966172667134010) (lf 17114325179) (lf 17114325179)) (node (lf 128108474179749) (lf 1022424879901212728) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326217) (lf 107762206408726) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187973) (lf 3490127) (lf 108862389141536) (lf 1187973)) (node (lf 90673421184014633310388236) (lf 1144046255204073479) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436383245) (lf 139653010145376) (lf 5436383245) (lf 5436383245)) (node (lf 1941613) (lf 7231952416195958210572) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3506557) (lf 999903582692556848) (lf 1204243)) (node (lf 8855234388183685070992) (lf 8855464070661142249516) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122610110881943) (lf 1022425976460066828) (lf 122610110881943) (lf 122610110881943)) (node (lf 811059) (lf 7010555459613533536270) (lf 811059) (lf 811059))) (node (node (lf 10403094669) (lf 963869285229969460) (lf 114362363281476) (lf 10403094669)) (node (lf 11511308765289616048152) (lf 102266661453876) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140202833862871) (lf 747685505717813280) (lf 140202833862871) (lf 140202833862871)) (node (lf 1121531563521933496) (lf 104463537258516) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1368103) (lf 15033475168) (lf 1368103) (lf 1368103)) (node (lf 13624729795) (lf 8412697184591615311930) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 936853182742134846) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277079) (lf 999887088541499418) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204359) (lf 3440941) (lf 999917874867535898) (lf 1204359)) (node (lf 3288670245) (lf 17046683655) (lf 3288670245) (lf 3288670245)) (node (lf 127008023060679) (lf 15033172046) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404901) (lf 15235416144) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403045515) (lf 3490145) (lf 8117396144929766834212) (lf 10403045515)) (node (lf 61027123585063) (lf 98967589650476) (lf 61027123585063) (lf 61027123585063)) (node (lf 1712209) (lf 9298239994716249522262) (lf 1712209) (lf 1712209)) (node (lf 8523751535) (lf 127552744914956) (lf 8523751535) (lf 8523751535))) (node (node (lf 12147957909) (lf 94567060324396) (lf 7674737348549831868472) (lf 12147957909)) (node (lf 33538661720085) (lf 102266258800686) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691900407449987383320) (lf 122055320952846) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8389599349) (lf 999907978457432078) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228079639) (lf 102259816349701) (lf 120960775323736) (lf 4228079639)) (node (lf 94905178124558541550600218) (lf 136351522422836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123710025179345) (lf 1022418281489170468) (lf 123710025179345) (lf 123710025179345)) (node (lf 1139548161054703836) (lf 8559982887014198624278) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1351813) (lf 3277113) (lf 6789194540624220913696) (lf 1351813)) (node (lf 1400875) (lf 1080983766396960858) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 1117019159478976590) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052579048063176) (lf 7674485122781442850828) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5301985295) (lf 3441003) (lf 118758262374436) (lf 5301985295)) (node (lf 8781505959783715651750) (lf 9297996777246626889772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123159329702032) (lf 9298185957018279116896) (lf 123159329702032) (lf 123159329702032)) (node (lf 1974385) (lf 5903651735997144842254) (lf 1974385) (lf 1974385))) (node (node (lf 5972959257) (lf 95666571952174) (lf 13153894460) (lf 5972959257)) (node (lf 12416606375) (lf 125356003328046) (lf 12416606375) (lf 12416606375)) (node (lf 12765696388745191374922) (lf 1044959918052671508) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8121147479) (lf 82473304375316) (lf 8121147479) (lf 8121147479))) (node (node (lf 15100813465) (lf 1144016568389681159) (lf 15100813465) (lf 15100813465)) (node (lf 1564735) (lf 9371972909123995729972) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 16845684774) (lf 1892579) (lf 1892579)) (node (lf 3227907) (lf 96767089967126) (lf 3227907) (lf 3227907)))) (node (node (node (lf 204817) (lf 3342661) (lf 122056528592928) (lf 204817)) (node (lf 6862972516324592599178) (lf 1144039658604183652) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107553867) (lf 123159932829786) (lf 6107553867) (lf 6107553867)) (node (lf 2056429) (lf 8560009903114404757516) (lf 2056429) (lf 2056429))) (node (node (lf 5436219409) (lf 3375481) (lf 999913477626265638) (lf 5436219409)) (node (lf 11879702701) (lf 136350985551916) (lf 11879702701) (lf 11879702701)) (node (lf 981902380672499858) (lf 9372081028500401651824) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8892402629997261095088) (lf 7231844330904412749838) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 50031738707987) (lf 1135002772535476270) (lf 999913479236878398) (lf 50031738707987)) (node (lf 1107989974287270038) (lf 9371972905825460846638) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1810525) (lf 1022405086678351898) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164312) (lf 90169885884436) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 125905424130211) (lf 136348502523982) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819243169) (lf 117660227125306) (lf 12819243169) (lf 12819243169)) (node (lf 8707908163813707907236) (lf 1044959920468590648) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293453) (lf 999917874599100438) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1253521) (lf 3490135) (lf 114359947362336) (lf 1253521)) (node (lf 97318390243469) (lf 1135043453861691399) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241689613) (lf 138553766936676) (lf 6241689613) (lf 6241689613)) (node (lf 7584194605) (lf 122055186415628) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812127763) (lf 3408255) (lf 108863462883376) (lf 1812127763)) (node (lf 3959840787) (lf 9150620983040286703660) (lf 3959840787) (lf 3959840787)) (node (lf 122609976533143) (lf 15234859020) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056437) (lf 855761998687207438) (lf 2056437) (lf 2056437))) (node (node (lf 14832378005) (lf 1008905281503756340) (lf 14899773508) (lf 14832378005)) (node (lf 16711622837) (lf 8412553066105004310580) (lf 16711622837) (lf 16711622837)) (node (lf 1144037465621479638) (lf 1130500274231050272) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1121530463204868280) (lf 108861583835156) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10847144904496058220550) (lf 15301910628) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1613893) (lf 9371927876426256826426) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 1022431477776384068) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490079) (lf 91269800181786) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p36676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x54c0a783371a860c6c5de8b7f07da0edc1778aa4a5ef1c1c37f877502aa1dda55cc3b9157128de6b881911ab928d651b8a3501154bd64d889af25d54bce40787ce8fa71f4c08c88c70fd548fe035923f110d4bc63e888dd10f10bc6178808a9023237440852ef81ce022a976c15501154bae17a82f301154ba612183b7073d4b9e17086b505854b961cf854725c7213442b8896a4e71e343a786b70f6d0ea61d487b690fb239443e48bb8cb21b0c93988baa5c31a842528659117a125296fc8a110ed4b7631f91a6a5b703cc04552d990ae213296bc2df058522d646888b4a4b7196492d884891f723ec42187ab8f0a1eac379839aa5ab47fc47652d38d8a0b2415f52d1899614fa967c78902ba150a966c4171c214b2e478889c90df23f443752618b6e4982964c7410d4a1ea2963c21105814b1633687150ab54a2620b85eca503227c94051df8f22095c8ef51f781ca03128e2c68f0f4146be3c891c48f5f0f1c3568785113e1eba1d7c44f01150c463c891ad075e46bc187831125111e8e3c887a30f4a1c148fb52c3a47e01aa8d6c7910ce6096c12e91aca583201441ec8dd10794afe05f8f34917b22f44788870a57b2224420c89910814aee0de85aca57317dc322488d8d3e22321d4c70d07514ade34f87a8a56b1ad437048c191821962959c5690f461c0c2aa52b18ea21ed2943c7910e320c3c18892870ab91f163e288eea55f129436452718f0e117434392708f971f2c4768796875b1e4412b83cb075922363c3889f250222343d487cb0dce23b43ca52ad91fa2232940c7870a8615043289280a5571e143d7416d8f2209740b683aea5531aac3d752a787924a963c883090755227e3c188fb11fe1f2c3e288ed111e4a923e3c7c7113d4906035924106ed4a962a185410c9a1bac3ca52a38f220eb294ec3670a670b241f1452f8d124a743d4450d8a5e021c29945078a1a1c2c28352a18f0a1e54413929f8f0a1d0435287aa8be316dc2f8529d904e1e6a94dc2310456177294cc5bf0b86084a94bd1bd0f514a560df838307cd494e243925310d21bd4949c7cb11761962948c79d251f196447688fd117522563e38894a51b1e441d751ef8d0e15943c2928d0f2a23b43e5888d11f647ba946c45f0d561e1437386eb0f52130c29f528b91e2223a944c467250f11940185285894a121a261c4c3111d4a0e9358900a5031bc43d4527f8b82170c018527d8e861ea293dc8f510d7234443551df8796477a93cc6c524ef23bc47888caa4eb46cc464527391fa2322938c8ff0f8a223c47d87cb11da15943ca86eb0a7d49be34f926d8f0a1eaa413d24f11f51f263e48826a4b30c2492c526b91ca22ca934c2470541499e12082cf05414996335865b0509498e3358667075146ee8dd8658a4c3105c2f8525f8f62492c150525d8cb2224c92dc8d111814966335866707920ea292bc2ef05094956332865b24a91ea63c287a8a4ab1cc42ee52538a7e121c44688fd10d14946446924f91fa23b2412c8d1104949363c2824707860a9c3d8924b904a234448152498192031c012807f0255491e0808120a48b1d341c2877aa4870dd40359241907e48fe46387d2a47b0c3438d810d06bd48ee1f88424856301442fa82b104250cf601f822b039207c2199c3330e0a0cf291cc4d50aad041608381050e350176030805d012202ba91bc303075148d63ac812aa4670c041af51a98eae46a2918c03d029a022a2fcc5bf0bf219d2917c1c903de07b439a8336a45b07240f7522580a64892915c3b723a148a62cf84bea44f014412782510425102e2de85c1081548961fb8422856f0adc1d381cf04bd488e112836c8003002c000822103b148862a98674a43f23ac414521d80a61124045521ba1161b0483f521987b6413290bc17d0675203e475880e90c323a443052158f1a1d1c9065213874606ac422c84511e21ff2908c783241e150c1ce888d0dda1f2c476879ca41f1e0c421884b0f961f1c47688950a82150c375864d0f39483635d83d30f6d482e1e080bf034d48263c586930e621e82903c78b0ade1cac3d1439187220e4c0455205870a0f3c1f3520388a6022a900c07f0a6147fe47e8842a3fb479c2c844c38f8a23fa25ec4bd0106130a8fdc4a308b6121a8d5d1ab0ab947e634b8288a3ab16d4394868523a947de33183a8a3eb0c0c19d51f38b7a176a8f8c7590e3547be3c286ab08be1ea4378853ea3db0e3c19b51eb8e561e2c2b687a2a3d305741d151e7a366226a8f2c72b23c71e2c3d151e18e4e1a241dc8796a3bf0c241d451d98f0a477a8e8c78523b21f2c47691d1108a1f1447f91df8f5a1ebc373864b0f2d47461ce86ed23a1477647f91db91e221128ecc785108623ec1ce86f30f59475e17d839aa3ab075c2e751d3894616428e8c39f0c9e1e5a8e7c309239b1e441d451cb889e191a8e4c785111a223c3e587c511da23fc3ca864b0f51471e0ae82470a821be41d151c586120eba8e1c7850f5a23fc3e2888f08ba1a2c8df86f50a7d470639d878504860bec1d983c5073621143e288ff0f5946fe3c286ad04821eac8dec65911fe46ee47888bca3731c7c3438796a36f0fc4221872d081946d63c3815d073d46ce47e88faa3631f1c48251af8ab61c641d751ad8ab646ae26d84dd006146a62df86b904221812320c7530f7518fe31f80890c81) (ReplayFast.packedGroup 6 0x1e963c587a48f431e2c3d0479f8f161e7a9a3c04d268d4cde3c193369f5700fc7d545db8d1a176a962c78f25894a6602892988817010420551b7808246da9afc3b726bd22f645e8658a6bf057490791b4a6bb09b41348e6aa6b702fc20b8f208f7b1ef4009535983263bea9abc0c301424d5605186749fff3ffc81e81931de94d4e79b819320514d4621385c107f21c6a9a7c66f04ba096c38d934d89ae1364018534ba0c645242c7914aa69319bc33680a924fd46c60c78189013202d243bc6a50bdd1ec63c286ab09321ec48d88876a68f039c9a0534587ee10929a1c7010e121dd29a0c0a301894cfe026805105814c7e2df8211263d4cf639686310ee94cee1d38674a6731a140eb8274a66f1e1c3c28cbca667014c283533188b6128c24c532f8e821d0c64e53239e2a0a5486b43898712049c1b0477f8d5a1a945b2477d8efa1bf43bf530d8ede1db40ab52fb888e11341fe52cb8a564bea7fac149028e1de27f7c74d0c7a0e1c3bb4fab80e600840f84edf9dbe3eac0ce8fee937b3fd47d8819d1dc91f2e3c187ca80db01b44d7c2e7070a261e1e783e4927746cc451406d807a00fc9868667142a01b402085db130e4c8c993893b1272260c4b4899d0d022596392824712c924ee3339323264e285403689870082176c39392cb0d1224ec4a589af14be09044b2c3c3266d24ee3338a1500da261c99192cb03ae4c9c4de893b12ca0f1499749bd8cce4c9c99883c1078e26f2998c03f03ae42ca965c03b007e4cc499c48efa59623ba998c06d26620f049995323942a01b44c39322a6734c644865333807600fc98c891a930f00ec01f9319130e25a41dc891aa6470efc03680410bb64ccc34493231272260c4b482410e4a0f444ce93378d5a23ee3c188faa66b04e49215323870a4c8a999c03b007e4ccc98c8912a6670efc998c06d007600fc98c87270f0601042ed890d1236249c8eb86810f954ca638184f10ef101b6036807b003201f400d9328a65f00fc85948318b6a228c41885cd0642181c1b38776a65b1c9434087978f061e5a995c5bf263d4ca63a6838506120f24702835f2532084c31386b10efa17f427c8422a64f1d1c45953258b36061a41ac835104323444105323807a00fc990d0ad1ee60c7488a47998f061e628ebc24723ad4c7e313874910e54c7616482a0a49f1ac436e51378996150247dc797249e23ea899d133226d21d64688874a2671724899531b807a00ec00b8015031e0614421c54b02dd1f2e3e58842a6330bbc1464929807600fc4945317879e0fa298ac03d007e4c328fac03d007e47d2989c321115322a44688834a623229c472881ea61f2664986c38f06654c2e33586e0a613075c6d05291842e36ea702c38507920d72494c253051522ce35987b690e71ac42ff47818d6a0b9c36e470f870a1d343bb45db8b7a176a338c8b311ca21ca2edc72d0c62176a333c667007600fc494870f0ce2381436c82870c4e285434185b50f1e1e343c087910e4a4a4297cc8d111513816333803b00823812948c9a71246287450289f1076e090c352845d0aca4a42702ce211c0a11dc68052f38d4a17b23e8c8dd0fa201aa978c4b725e201aa90fc06b25e607624d8c8a711ca23ca388c1470115199e494921f0e22199c37089b10f1e1e3438386ff05ea4bac1c887790a5214b497c52fd855a084a3f8c8e90fe14bee296808a8e23013402992fd0ee64bec3888e211c26123c69347118e22013c02987070a16271471684e51c254bee0278d5ca43f24a44d8921f0e0e1bfc97d87790db24c241c847d38fa601aa984ce2d1ba61c4438386710cce013c026805100a635746938dbf0582384c285829509ca251297fc8830fcf23ac3f3521f93621c3c07684bb25fd1f663ec921f05b92ade1da8ab6a60f2abc982c3b515814bfe2e292ff1a014c0e03580af15721f3a442c88511ba4c0640281b2a5ff1e3c20885711c0a11fc71952fba5f612ec71b878f0f1a160297dc7730c7a4bec97e8dc2a5f74bec97ec051009e1c1c3898360a5f71e3c3c6808b0a524be62bd8e36a5ef31a42b08c74a5eb20f44154dc38a5a368e25d808a997f013c028836491b3239446c86fa994f237444247e191d21f8257cc3850ef12ae647587d8954b054c077808a930f0edc1da891292531bfc38383850eed1c3e4d8870f0e0e199c37f92f7125218c436e86db0bb61ddc2ee823901e60104045802104720e3c17781ec925326c43338929130e08e431e86dc93631c1c33386ff0c761b6c2288774930f24a497b89b125ea1e446fa82f5130d26c649492f70ce2199c3c886e10dba189c57c8df5130e03b4144838f13622ae45bf49b1876a2a924c3c38f130e0e444d783b51305261e4d883b5130d2be624f878f0f1a1e04338879119a6329c6058a5914b63324045838f0d4a03b425d8bbd051232fc61d8af903ea117c2b0868b04860ecc6d1925304d6370a494d2f70e0e1bfc3bb863d0c7624a297aca5914b64baa494cde31bea4bd449483b3076a0c6c57c92f91a854bd63338791136226bc97a92fb011524a638986710cce1bfc5528337007a24a452d808b25d64bee37080f107d924a61db803d25f224a404592eb03720fb297cc67105de0fb40be8288954b261c5de8983076e022c9758aa501660a2297bc7130e0e1e4437f92f70c6237d41c987791bc6)) (q (ReplayFast.packedGroup 6 0x1abc1514fcd832206547e6541b8e3e322aa0cc089010a14e2a0bc0bf0d5e4cc2a0ad2e30a85504e38f937ca3db1cbc8f654118ce60a22a07d409184550362658c56a817117c05f86af0931502622f92ce8753196c33183a8a80f1bf43829263a4c61edaa02d2510a85500e12d91cca5eb4bd416e540180fe131a9ffc303066d4ff61e683aaa7f704540c253f987a61eea9f5c6ab2552128c9f59330a7ef1f9c3e653f583d64fce34a85e2a7e3090c17d83a0a7df1a5c3cf53ed84a647329f5c19b0b294fa644a89050f59472639d871f23914f9e34087250f294f9605080c8a7c70fd420453e18e9e1adc3da53df87964e4a8e4d1c90a7e193432893dd8f2a209c3d453db871e1dda9ecc607082617f29ebc8270f2d4f560e681eca7a705ac18853d182d6156a9e7c2fb076a4f2a9e6c3f108454d9e2b3937d09464d9c47b53cb8f2e4b541ce53c988aa17f29e3c6f711d14f160dd85b2a78714ac3168774a78306447ea53bfa0fe41dc2478eeaa77b23dc3ca53bb821248d29dcd28b0a7d4ede0de85b0a76b1a4c398879ea76721ec46f53b1871e1df29d7d08320ee13947da53ad86ce0cd29c6c69327194eae04f80c2a7531cac98c93a788aa1de29d2c7c511c122de390860b0ec122c6129928c90ff117c26588b1116e4a2c96f887f0a8e12740ce84eaa74720bc3e75395a72a150a9d0c3c5109a223a9cfc2fb07394e7604f80c8a737422c841875d20ad4e663e7882f05b54e5e0f58334a49349248d35395a4a21e729c9c25723994e463978336a71f04943f887c2a71b1cc48f9538b813e47da9c4c09f01894e1e305916aa70b1d1c3da42e585ca0b8c04548c58ac2117446253838ac24d7a9bfc7310d264dfa9c0c2fb07454dfe2b6879ea6fb159c9bdc6870f294de63a8920ca6ef49443cc53758e3e4dce343856526ca49443ca537181ce031a9b7c87511254db628991a0a6d7064c2ca536989e614da9b3c7c70b214d96265856526bf117429f53579dd6066475e5329846607d298cc72b0eed4bf611d8642a5e7117c29f52e985da0ba404552e588ba150a970c7cf105e0b72968c6870ace4a82959c57309aa1552944c6810f39499e289875ea4bf091c1d1525381ca031a926c241117d4926897875d234120c63948830a45f1e1c92952298f124b9290cc45b25c1484e3c2925e8a5f1e0c29751e98f12484a8e3c3c1238d475e121935ea35701349ab4dc38972370a89bc78f2355381601f922e91fb1d1494448f18f1e4aca1d4c78d075123ae356924c91d31e248f448778b6e21da1c4c74b07112396385932891c71e248eb48dd8b6e4bca46dc6912631235e02892fc91a30c2470248cf8f0a44da463c78925d123163c392d091871a8c93348c1809e4922457c451245122961ee9218873f1e241cf45cb8b6a172a08bc035022d17b62db85ec83b700dc0ed41d9806e0762202c039080902be01980ae824b011c09240c1808a03020fec04903f907fe02481fe83f701240fd42038092080a08dc0350235077601b81dc840301241004119806a046220cc04b08311eb63c287ac8bdf16dc2f748a191e22292405c8fd10151f5647e87d490f723f445747c1918e1f0242ec8c710b9204e46388128fbb231c3ee482d918e20b2431c8c710f51efe46e87be8feb23743fa47e991ba1fa242bc8dd10c520de42b88369047215c411480190ae200243fc8a110fd21b6450886c8fff22843ff48bf91a223020e3c8d1038d22e646888ce914f2394471483391ca20ca42fc8e5114d215642a885e91172154445486790aa219a44cc8991171214e44c8852905f226441748199132206240ac8991029216e475885a8f7b23a43de481791d2205a37dc8db0df5202e46b86fa8cb3231432c4809918619623ebc8bf0cb1071e40581c68fab20240e3406b8fae01aa3e7c7d500d51f363e7806a8f871f3403540138f86004a3e0c7c100251efe3df8012909b213442b9363920e49b2447c3c502ba0e7437c8785073e195c379865324da23fc478888f0a8d4aa63c292a887371e241cd43a38f120e8a1cec78907390e863c483a08f2b1e0c3ca479d8f061e723cdc7830f3546e63c191b88a871e1c2a145478f0e151a29fc7870a7d15063c385408a8b1e1c2a245cd8b6a17322e7c5b50b9d4d160299344a68301349a052fb8b824bea993c78d264d22ce3c688b2a3ef01348fb48738b7e21ca333c78b0ccd4b9e12792e6a38b1e2c8e252b18f1a4ac291ac04f24690ac611682b0a53716f494d5247807a491a91dc05324754d86355927ca4731e3c91c52378f2248da916c22b24590ade05282b6a41b1e34906421380a2084a213c053084d10ae029842a884b014c212442380a6108a214c05308511ee63c687b88f6f1e343db47b58f1a1ed23ddc78d0f7519063c6864083df00fc0f745598f1e15622abc78f0aad0ec63c883b08abb1e3c2ae45558f1e15522adc78f0ab507462e181d087fb17041fe40c9809a0322302c5bf0c0904ae027812a818f013406340c3809a030a062c04d018902d601d80b4824300f409045dd8b7a17722f0c5bd0bc1180e2df86028c0316fc30045ff8b7e17fa2fec5bf0bf907b601f81ec83eb00fc0fa41f1807e07c20f9c03f03e510260208408881f0104207440d80821032208c04108210eae3c883aaa3c31e0c8f045df8b7a177a2f1c5bd0bc5) (q (ReplayFast.packedGroup 6 0x1d9e3b687670e35545618e81d8aa270434085871aaa231ae415f54d38292534aa1dc64328761922a87c30f04b64a32a86c11706da542e42087ec83fb17ac0fe481b90ce206aa84c81703f60a3c06146d381aa00cc02380f90fa51b3636986cd0ce9541e034806500c222164428518a9e71dcca7995058d1a1912a81c5a50dc11fee43387faaa031adc3dd54ff8b1e4682263c0f3098d53f603f8536a9f7112421454f990aa1fbaa7bc1530a6d53d636091a6a9e71dcc32352798cf649e2a78c4350fa152ce18094b2a9df1d5c35c82110bfd53b63308673050953ae34b94e98e661e7a1b1c221006e011c09992c286b70d8c386835aa9cf04ec07c84e50249539620884090a6214d40118639259552ae07094aaa9c7175c20654e1821e1c6aa6fc0f9023153760e681f0a9b7169429854d98baa07c2a6bc5d70c912056033806300d2076440a87ed0fbe535608b8009015d534e27c812aa9a30d2c1a0871aa99f0d4438d54cd8fb602baa65c0fb0231532627f8422a98f1f9c08c480d83fe205c40654c5902a1fb2a61c08f0181530604b80e101891eae8d991ff0f5552fe38b870906c152ee3c494bb297b22fc42489030f5552ee37786f7297349b4a5bd1dd073552d611981f0a4f349e43ca54b38e9a0d72a58c563284d52be0e181db03fe17142f28644875f01041d752f1887a163c06e92f09a6f00d401c8d36a95b175c20854ab812e02d2a54c4d50a11529e4538760a94b1ca43908b9ea9471bcc1cd504781a2033c82354a181ba034c76c549f8d5a091c47d549d99261c8c5d1549b8e824a7c94188dca9331c642845497848e0a8aa4ac8a71201524e0e181d8a92309fc0f7548f9a7e0c7c6d651e7a556479c2ca426f84de152c953548d84a652349c951f18f220c248f8548d8e0a4a3265bc8270f3532ce07180c68fe7045c3f387f284df09bc9318cb7196615bc2c04cb38abe32d418491df254e0f249f68b4d02ea0f9c57583c710020e143448ba919661c9c58b548b84324b82a44c6ad24d93b760ce8edca90f21bc434548591ea520e05f86af10ea4cc2a40c74324d951fe38f8798a7fb0c249fe547d8fba1faaa3cd2c328f151ee39d87aca8f3221c28d547798ae144c64551cda69e4732a3ac74d285d51ce1088364a8e31a1c3cd5469821204aaa2cc241283926361bf898ca88b241447b9439a5561eb432594318dce1e52a0dc3d70f6d46d612391b4981f0c2438d4b178e76511a137cc0f162e09ba535c897112a4b644828a6aa7271a5c3d04b178ade2c5a909c6ad24254e4618483c92399337e11f928c96d3074c2e64a7183ae1ca42e6426f981e09bc5388b68988b195c1d14b698abe50c2538ca7119192c5e29d858094ef0f24a2b4a7186120f242af83ab02b24a046474a6d878e1eb2535c3c525561eb432986f3074526461e3899094d30ed447149918d5a4aaa4c6c301272120061e482dd86f20f9a137c895120a14ec60785810b0a16642ce939305ba304466f8a7114da311c1e2826f0d562dac93692050e76337216ec89511ee157c4c6941b0f322fa444a88f7076e0b741f3837928b10b765f483bf079e29dc16e873b28890b7644b8801112621d44128a6b14d2311416e8b68931b225447b943328722fa43cc88971002224c43a8825240a2c5c1da83b71322263416e8b8c94ef225c400889310ea209453a8a771892304c16e8b6ca7270c241e493ed0eb232fc3c8889511ee157c8e6939307d20f9c11c82f700ee4d3c38e937b19be51a41e38b6aa8d30f2444a89051126209466f8c470d5649b43a0873b19aa3374468838503ee08441f58b6b059202fc1525457870a0f9aa03c6070b990ea61e6940707521e82137c89725b2516c37b83c1048e46d4400889310ea20943c3845f05ba5074137924ca89f1d4c9064c0f8ea60f443db869b0cb649cc906944f24c6157ca188893112e200496c8c0f28d215bca2b546f870a1cac3bc5457a8d6157ca18889725b2224c43a8b4128b60beca2b8bb0a8db1cf446c546b8e661e82a34c875104a1e1c5388a6d16d6335462383c1048e16dc22f80bf05ba46d445f826f0545303e2af875307a21edca18889310ea1a6c939920d16462f5c22f80bf181e15dc9988c00a8cf0c2c1095459a8b24deaa2dc3c1048e23a2607cbd717e62c8ca2d8c0ea8cb0f04123889725b223a2a31c30106fe0cd2a30c24f0511517e12782c285bb0f0416e544fa4c6513a16ec24702ba117c35780bf2816482c24e941d03560a9c06e843104320b7409893a2a8bb05741d0544f8abe0f44a18889511ee513c2ce83e7070a0de4a0d945f0f31513e3c9945ca86350c4a27545f973a0ed45f44b1796460ed458b545d8a7615c2931c3d706121d4c931545b817e105c24e54598e4e1c7c5e45457a82e2e32a2ac1eb0675514e2518b8ca8a3117c357849ca89f150c22f8c22a89b130c2a1544b817e116c15394498f9219629cbc735272d511e3ca88270f595116a189426a887148ca1954418e6a47caa14c7270d1250a2a1fc7470f7150f604b8030a7f31aec9fc543b8e921812a1cc727173950de3a4942ea83f0f2ca0f543585be0fa2a19c74b285d50c60ae8be8a85f1cbc1c78778a85b0c0c946542b83d61772a14c3b90f39509e44f87aca49b1abc926542584ba4a8aa11c6070bfd5086164941ca83f095c91b541d817e) (ReplayFast.packedGroup 6 0x58963a987b8a9e3012ca784017802e007c045432f802a00740454327865e0c9c38d54d595725352b11c1390636488ca85d50b0235588622894ceac3f0fcc206561d864e07c2198c23d0c890ca6090832906621c6ab0dc1372995027604d809d0ce9586627b9616a9c7113ca715589845656223e9c0350fa5585e0a49468ac2b00ec074808aac271c7c3cb561187ea103a97bd61125ee159c62f56118aca4bdab07d2090ae10aae15582b50ce9583607d831d022d582e03f8087097d582604280870bee191aa6bc44f29ad581e2ea833cac0b052427b812aac071f3c420836cac03012421a85eb0f9e206640c81feabff03ec97fc13b02324bfc28c55fd89f6043409555fb84420db2900c083240157e60de83d10b0557de10b81c303b54f3622193cca40703cc90155f5855e57ce1098027018557c622984c0abdf00e421c92c2abdb13946ac55eb813e49fa6b3cd670b1e35926eac66f2bd5367e0278051297d34ce6998d9f1baa0c7c69855eb851652d414455e98d82362aaf3cd2b02763632af2c6970e021e82af1c61118f1578618d8139022d577e45c8892ab6716fcad986152bbb182c64152918b7a16fc5ddcbb7177618445dc4e1d901e380641d836c9bff37fc70084371c39366e6cd92911b59576e18f9492abb304fc09b8d3aabaf19bcae987150e2e16f43808051067a49fc19b8349022557563f58118ab770384add55d3807e00ec14555d1a5861d7441f8376ab9f0354ae6c091015d52d62de85c32969572e0a78538ab93037c0688d1897932f245e155c7863e2e62699d5c71a660c6469655c786360c746d04d9b844608746cd55c5807200dc6d24dff887e10ec6ff521f8386487aadfd5bf0f99570e06a80dd19f157063e887cd0fb653563f394d4ab7f1f9c08d55bd865a375a687c049008a343aaddc097018556e6adc8dcd043236eaadcc227043a36c2ad2c4472b4956de0aa84470a7134e669c84e51a5156d645f88490741546e33c951aab6716f42df8c8b2b6331f43048c84979318245e44ddb9772182c5e04dd78b7a170c7124cf19bb6375c23b8cf09b0f17246c34d4f8096011c6a755af81b64b82ad6c7090e2a16fc2e084250a1556ae71c8e2b0eba3782ad4c4550c89569e2de85c3046e07c244cc8990f9d56962df85c109e6109aad1ce2b1c3e163c6cb42eb85d608f436e55a19b5a34fc18e8ddeab3f367c2e48dd6ab3b4e8c16b559b867a0afaaccc0ed097d565e40b87c29c4b08d40f84e0b8e5217241904d579c1638942728d56ab2b114c36c84c6ab2705a40b28030ab231a7c39d926ca8571cd4a1545fb808e17ec75e523fa47e146295ec375257a146a95cc7cf1082488a8dbc65b0cc60b0a507c33d2b12256e34a91f28bf7012477a804b1e4217ec1a48efd12b61cbc8db8f2f2572112450752b98e6a1cbc0248ef500963c8495c8a0ea36f052427c8975888e14d24adc0491dea0d2477e85fb00963c84ac58ea312ea3cbc0a484f9088e14d48db872d0eda3c6c19e895b1e6d25d6ac58ea300923bd41a48efd0bf6012477a8975063a3bbc19e85d50e5a283e79b875d141d533e07884bea57308c495c535187e21032542c85d110d256e777831d0b9226122fdc0491dea012c7908d270bf6052427c84470a6a013c1ac835106921ddc2fb93508a0713f4281871a8bf7012477a804b1e42349c69285fb09fa140ca6745fb9e5e012477a804b1e4256442fb85fb1e6e0d4c1a482111e2a49cc77e875d12b60f1c542559180923bd40258f211a4e34941ac83510e36563e1fc842a8bf717dc2fd8774ab1b48d4a67558b8286491aac4c1c903d9561e184875706bd500e1879402ab0b178c11b91f2aa5b1c84a96558381e203cc1f450f19cfe42ac13590f0ab03038c9d552878e324a1a89bc67304b6097489b557f8996151aabec5b1037e0704abc863b2af71b8c1f0877caaf30e44045863d0ef955de17786dcaa43548446f5575846a07d2a03c6e303a6501aab9c6810c164eb2ab8c68f28d54dde9b2856526ed55be9eb87a8aadb55b43be852b0a5a1b9697586e38dca196c371556d8976167c25c83910ef923f62db88fcaad71cac8e2556983463b6a8d6c1450255152638c85490aa246b41d85251a4a21512ab3c7952acb4e943af536b8956117c350867b0ac61e5447a88ed11ee21d495687c709324dac2a155638af21eeaab0d54f0d85557e47a88b90d854a1e2ae8467250d557626a8504a6031f44980555b88b61252aacc6150ebd303e3c88c0eaaaf2404453875ea47315cc91c555584260d72414c0d705ae02bc55c8828aaa71d7c9d985ecaaa31d84aa7c8a71199553630f86b10db5552e35992b08df722fc37d5549a92a49b2455c86d1155551e2ba87b4aa8b08dc0fa5543889e1032aa0c875092954fe3c687532a7b0c0438d553b8d3e19f425886c2aa73090c1cd55378c0e54d616486c4aa671d5c38d551b8d3e1cec30a951b24d94eb6481890125f2229c2e6876103a64eb2a92d525120554c60f586950509228645088caaa5f529c480552d8c2a172aa95c8a111c12da697c8b68aa53208c46a5527860e047419b552591721b12a91c74d06fe48caa90d1b30f51547e39383b50f2d547693a87a8a8571a54a15551ba4ea1b0aa8bd517029204ac278834f0ecd546656b8ad50ac62b82036c63d00da022aa8bc10b021a)))) (q (q (ReplayFast.packedGroup 6 0x4aba943c6110d8944de12b92a299bb44dc943928c999b3374666860b19a95d0630a8cd6ae7f0fcc33a573d8d461b12b9dc18f01d646c2b9cd5852e4e1022b9bc14f02415cd630a8ccaae67014c2108030a79308bc10949758a6a25d49e4573190f62322b97d38905795cb60a4812aae570844a8854738eae51ca665c61119950fee1fd84deae530afc8fb82c6a4ab00a406245dd8c8e17722fad5890bea4952b93d5850112113cb93529ba536084ab93c1ed0bb94ece39e869d0c2217bc9d98760ae4b1a9c20b887f0be15c8e01484deae4344dc94383b0ab0b178cac281ecae3f1cec3a18c58a77349f426593b911fd5c7694988c896d3185439086792a4a5644164890316d20a12b8dc23d08921922b8cc2ef2e2f1a443705715a16609cc7435713a5f222e42e682690d895c46108963906ca0d74016970f828e04aab86c2110eae53bc1ae860706ce1d82a9bc6b9057e54dc2ff570b8c0e1b12b84c6b505c21a4436e82850c0e074cb81570784aa082c0e8570585921b8ab81c6810e4a17322acc56b09bb5bfcac985570ab21374b80c46700615bfe26d84650aa9501622e8565280a4f9ab7ec1e103a15bee2df8a0724fd5be618188b0adef19e430a92f9117254b423a86c2adeb11942339593006204740c4542782ba1594a1356f3866653b414181770ab5512622f944928395bc6348825305095bbe30a96edaa5e5642adac7892b69549634f86792b221854a9252d38d7253bc108860725a55b3e47686532d9d5bae12991ceadd3093c3488674a453057495587ad0ca619443789228ac7346a4b1c94eeadcf15ac9e956e5a3c2209c4c8539588ba15949ca56e38d461ab464756e18f4a478c32d86fd0f6d23c63d2866111e15b7e1d186f90a895546aa886c4adbb0ee412082cf23c24ce4b6dc82311f14f5e9eb926c9b4712e46d156d98cf61c9c39d95910c2a240c48088ff25f2229c3e285cd0ec20c643cb56b3aa3e4b54534553985f60ecca9c55e38c2a578aa57c217295d512e357944aa57b050495e406d8c7601b2a72c44d29c947363c891cca45f117491756938f0a5a4a441c13b1105580610e96008653053419455d78cba575aa86c1392a194bc609f92f0a69f1e449a752198cfa48628e3c789238d2a162198a84ad570504b5954c7a532531ab2fc73b2cbd1b4e09886d29c0b08ac70256a184765aaab4ec4412d415a6e09c969cad0f112cb4d560d86f25a1aa7ec23929f957d609c960c8beb08c42fa55db842e576aa8ac0e52be90bae34882ea83fb08740fe54f3844254529e1c45529e522de3a493c28b771cf445b41c78b76071a3eac5bb0fa95b5e2268534ac8708dcb2156a7846e5a9aa6cc23729b1587611a961cac4f050cb1354d7846e535aaa6c5ab2c41524e10b9492aa5b19e4a964dd58cba3752a59c37f296523f635388fca9931a34aa654c3888a5322a50c0cd298552461199490a08f034c823535181be528243bc74110ed23763a088dc91af08b446b48d18e9a23422fdc0450bf5110e22193508817113420555018e9e54029fac73527e95b5622293448ccf197c333523b888648ea916c03f24595a4e2db91bd253d0c1e1839692ada70b84a3056d1a5b223e43cc56cfa3fe0e6ab64d6c90d0e31d2b64c6832d9231b2b66d2e307415b2e261926cad931cc48e2867d18e15b1e325864f29715b161808379272d5b0e31896c18e5a1c3ab5fc7570c095af605f86af078e49b4481882510ea0a9c32b849ca5db08e497656bb846607b2b5cc4530db208ec3244a85826a0fbc2728405150a146ab5bc4510a695ad62228428ac87113cb2156b38eba0dd2301c7550c055ac602381350fa151060f6944103dd5abe04480830d721ac417b56ad8e5a1772b55c6d505020bdab54c0e7271152b622794acad4f175c0f856a581f604ec08c56a382821f42b50c1410eba147ab4fc0e527555a7618e811aad370104076808b00461032b4cc0e701855a5e07680b4a40708ec90140a5814e029433a569581e608ec36c82f6ad270c140185691805e07bab47c0e7097d5a363a888b2ad17059c0b1927ead130aac8d5c0e523555a1e1808334ad0b1c0c385877891cb141c3a588e50a095a0e2228424a9fb08d414142c5810653f215ec2c50cd60af2b40c6a3054559fe31094eeacfb478c3958733173d59ee91b87330cc61e7ab3cc907255559de2ac855b09aa160ab3ac6270ef94fb618483c927d959ce0f181d0acc70c241e49662ace3038c9c4566f89aa15e42aa566d8ffe2412b35c379246559962559664acd30f145f656678e0a0d7ab32c0bf1e51598e1c2835eacc319eca8f565f8e3e55bab2ecf2d2322123c8c3565b8d6217f2a6fc12f29bd596691a95fd0e35595e27f812aacab037498056538b923152a70c11129c107ee0e181faaca300e421b92c2ac9f111c045564d8ed61dc4082564b8d7e12f2b24d3a50ec9591e07380c4aa67113c204428d88aa54ca141c2830cc60a323fdc1250ff61062b22c7570c8954ce0a99614a98f00ac109830d2a6517d62fa82130d6a191a441c51b298e220ab21c5d70c8959062fb8449084958fe2228422ac7b07b44ad81f0ac7705543b984550a6958e62248422ac6f0fc42218408ac6b11342985633847a022ab18c0e3018958bea89812aac5b0d3c1ab871aac57111c2115629900606cab13c1010255) (q (ReplayFast.packedGroup 6 0x5d12aadc4a32ab562862c09166b13f05640c544cf899e1ef2622cc450a8d62760e496a6af271a1cbc9586186ce0e2c1c69860b13716d43419892b133516c59f589788ba15849675895b0222e62c49c7890d5a091c45f58918e66478ac47c56f303562363c482430cfe22faaacc7212ab15edebdb9878a78708f49e1588b8e421a0c2e65889871a368ac43c69728d56216127828491e315a447858838a261642914c88f23ba48a2c40d2d9120e212c44a84cb24da61fe3288546b0fb12ac2c8587b8d1e1e02c3cc6ab24d9061e0a78186b0df5c6436e862b1b456196356986480f301e408f973ab0d761bc0aa85acb0d315cc2b5986b30d161de33086690db961d63aa86b90bfd61ce0de83e6b0e306f41f4586f8b5a5adc2d7586d84fa0a0433a586b81e616bac34c5730ad606f42d685af0a421302c32c6ab16694cfe12797550d221ad495a8781050a4cfcc325861b0c21d82c33c1bd07d9619611b8da2b0c7040cb9b46018d621802c30c6071b461b8ac2fc6290eaa1ac420f85fcadeb198433995d30cd20b7ca76933f03c25bd2a2cc2cf28b15f9e34e97e6a8a302fca28585dad8e4f5ac2dc24725a9613612082cf04ed5e6e00f984c862305acbcd818b062201bc05a4b13876a2c4ac2cc6910db94b561cd92d50f39603e358980eb0af15b4c2ac6970f495ea638186610ab55bcebd496f2ae271854b895733ae661812c29c56d27a54b5e35d92d6b0a319ec3ca584f88961312c26c0710241612e0b5857ca46308e4918584980fe0bdab78c2ef2de1611e0b597c3254554c616f9530b08b15b4b7057f3849e5fcac08d8112b21610e2b6981a85d708d493282eab08302fca4b583f894a2f4a9ecc45b0d864f6424a583d857a0964b23420d84aa0832c07c68d301d60ee0dc983988a612fac1bc247301954c61279530b06b1e24121974588b65d12c19c6110bd960c639d92b68987233c261927cb05f1a14404582d8782238ac15c5bf0c7e38e2c14d22d06c14c469889338b04f0bec192582582560d6ac11c3c32b2122a60eb8a7111520c92c10c3c52a715c1624f9704a56b0b9c95a581f85f61ceca5cc3c30d5a091ca5c4317862e1732c0ec3c52b21606e34787a4b03348b41ad5817874260568ff88a2b0270c041bc835cacdf558c334966eb02323fc8ed9538b01f187c36e580d8d5e116c949580b870606d41f5579188be5e42c04c7530afa1ee2c03c2ef07d1601617382bcb0071a5419e58018cd60a22bffc68d23e55ff638c976f08ca1572b80d6ff2e021552bfdc16908ce1572bfcc6ab0f515fde3058876afeb1a4414457f385be0a24a60945eaf970bbc34892e7049e5f2abb8c5b72ee117c635285f08a6705c429957f185be0f8abf7c3c329115fb68ef940304255fae0b592a6ab6f1424adb850eafd30bec12383a0afcb2304bf242c3849e1aec16f82c3057e5304103820b05120a0c34a81f0afcf1844bbc929d0d895f961e080bf1e195b461da96d0afc7093c16f972aa36b057490791b4afc319e445f57df81f65432beec189031e02640b745dd83da5c9c2ee5515845a5452bedc3c12d655f66a608184afaf03bcbeac22d05ed5f4e38085bd245a0cd2be8c24307820b3ca0e57cf8ea60f4445951b5878246d2661cc35094a330abe6c5792ea15dbe185976eae13093cb8457cba9820a22be4d14b22a61d7488a57c78ce6119423395d300612ec65d884a517155f1626a85790ab95f0e339855aaf8300fc01e833aa9771aac22d94baaac71d44ab157bf91ee4deab86c8a72e195ef68d99590af771d5c43957b98456084a607c5bd0e62303abdbc4c325e55b46b6888e2add31ad4b7457b5889a14e2bd9c7030a1d5ec63a885790f7141a67878fcf032e41a257ec44b08212bde57b860b15f90df6180811f06fa0cdabd7c6b70bf95eb62268410af57010401f85e2af530a0c0c18332af4f053409057a582d6062a26cc12909b2044abd1c61f29dd51b62db946caf4320dc47c579f84fe0cca9a7c759269d5e76183871aae0f1b048b55537804e0c2cb83820b039619a4b94420d841a54dabcdc03b007a061abccc72d2b095e5e21f87d0af2b1d242fe42a580920114152579388b622fabc8c6af117d5e3e02880530c095e36bc0894aa50f1a74943578b8d0e5e2622e8486af0f07241b057858392084abc1c69d0c221cf42f757818d2a177abbfc651090d5df601c803309155dee07d8116aef3184439e8760aeef119c23283070062078419a54638e5e518a3ebc8a70fad5dd62db86a7117d38167028332aee7135438d555d8ae65572bb8c6a725255dbe1868030aedb0efcb86439f8a8a195c1cf576b8d425d8abb4c73f0ec15c6e108835c9cf753bcb8d91a89cef39ec23a8e76aecf021c0428648aecb19e430a86c2aec7129436148a191421b0a24bc413092d508e41288b905421b140fb9422aec307dc1b3835cadfb0c14b7e575f8d6e1d3c2ff575d83ee0d9c9d9575b8206048232ac7891122225c46c92d90caa0e8a43fc41710fe23f2b7ec2512df95d66330867305155cfe12785bd0d2a4fd4b9f9532aeaf53040c55723ae4605babaac03f00760a0aba9c16f0206063aba8c6bb07b21902ba7c46d0d9154ce9fa953328555d36016816eae9753840b754558e6a5152ba4c0eb01695d1e0bb828aae8b1a2c45f574382ee0cb414152af8d42) (ReplayFast.packedGroup 6 0x1cbcca78c791925655e1e192aa98f31cbc639926918f2654e0de995498f31cbcbcf8adf18f2319ccab83b732a5655e39798f117d5654e3dd979f0d02159438e99498f3a23b48ff888e98f31eecbcf86810b6a1cbc63c9953184a2fac12199492979655639a872f0e061c0437f86fd0d220bbcbaa83ed064e0e2c1c6994b24ca368c25c86dd2f1e1912c6bc15908b2156aa03c2ef280e652a63cd2690e5e2834508979f0e061c0437f86fd2dce06f45f583b715be0bbc63c98d6b2a7284450696e6a9474aac3d68653294562ae30398aab2a3091cbc858d78d22284450682ef31ad195632a8546b29f5f3c934594d92062642ca5c69124ca1b82899d13321491fce07c812f0fe552f63c286ab08b652f2ca2c813107d527e1bc83cf30e549a6ca2872f18ce49a4bf58beaa4d3652ca4f872f19161a7c3c29269079e2d0c12392ab0e661cbc64887bb0b6a240cbc98c24a4d31bf4c0981f70e5e0de4ca58733293e322c34f8c9107ca44e416483b725562b7c48182df104a49a45a1594ba93e1cbcca4c3c5078e64e45a1594785a612cc3644b25a5921cbc5f38991325a2c92915c3c5245563c638286fd10020de41e492a702e263c2ca2d49f0e5e1ccc64891ef1849650e2da83b7311a650647a932cb27b1a7c955568184820b3cb405939a83e2faac9bc84928b564d64608f12b23f0de41e89872b23b182447e487f8e8a21fac78d91f3025527ea4f979f8e661cbc648549fa93e1cbcbcf8c670e5e3094c78856731aa31cac78c45b0e5e322c25286a10f7664cc5a180bf093263c4438579f8e5e322ca4f86fd0aca117461286a1094a5e7c9068b42af3f1eec34087830b6a1cbc382940b10e24a2c8ed91bb0a86471c11f8159251a2faaa4fc72f1925506e47a93e698f3619c19392648f771eec397873518f91eee39a87bb17ca31e464083d7246e19ac37e941a98f31cd463c8b3f078e1cd463c8b3f0d5a1ceca4f8c61326e647438e926d11fe1f14b6fc5650f29527e39a87bb2fd62f923ddd9370e6a31e459f991d0e3a091cb6f87bb19021cec35683c324da527c48188ff076e20943e28ad902ba3184a09979f18d91eeeb6f8735326a5b7c0ac873518f22cfcc8e871d0e0664e443887c526f6504c2af87bb18d964e6c9e8575327164fea0b8c20b27b155c2b599399842505c63656df8e6a5b7c630991d18f22cfcc9b82470f061c741e0993926f6504c2af8c6d18421abc3dd8c810e765fe448188ff2f26476c37b83a28f770f443dd593991da47fc12383a30dee603461056df8e6a647463c8b3f326e091c38e856508ba1e544769939255a47fcb6f593ba55a47fc8e359398e6a31e41e08b3eb26f1a1cc8e593582ba3182bb0c8f3114e23d445a873d0e3a1c1437e85ef2ec21d8263cc73518f23204c99c6fd241931e639a991d0e3a64b41e78c79326619ec3448c7b2f962b62c99d41f17ca0de41e7873b078a1a94a0f8be527ae4a841db8ad905be333c2b38c6cb263181ca77576daeda1eb2c96c379079e64b2c97c449046e1922c96c7050dfa5c6ac95c6d50ce90c460de8310b25323fcc34c7c528255e7e1bc87050dfa06f42b583ed05920bbcc3482a103ee0d84b13979f031d649e3599546b24b15749ce8f36b1ab1c0c37e857531aa551ac91c8ed236664861e287acaacf1cf433d86112acd647e9f68e04b23b1cd43998c7eb23704ccb0156cb81c6030a467d6cb119d64661e887b8b22f06f416e552f8e7654bcc1859158d421a8c59b55dd98f6577464555b1abc656c2c89cc8d1922185463f47bb8e061bf42ba85550cd21eea667c1bd07c522663088609199d187644c861cb22315d4c7e590f888e109ac86c74b0ef5642e3e2937cb2130bbcbfa54458ac249c4a2287ad112a1bc49c15907913a226c94591b327061bc43d659058cb65d2e1e887b6a9631c9c9b553bd91de1652940c0a52e95227e44f928129624aac44a86e70c964ef2c81c09f02dd64062478fdcb1ff530478258fd87a25892b19c4532c6563ee79a81971fcd63e62b687a4b1ef1d0c95b58f5895619ec2c888ef0f2963ce1c2874d0ef163c63e293e6b1df1cec3d458ed8c0e29c290fc217243d63ae395879eaeff5dfc36157bf912a5efac74c4cb25e5639eb8189b127cd639607c87d2b1c7117445f5229878a48a2c15c5bd30555f4e38b97d2ad5708a4b5557e38e8661e2b0ec3cf2fc517c63a085f094e31a14538546f8e9a51ba0e6c1cd2c3955ce3929572a75b1c849d658cd87166332c70c2df07d9621616f9884b1bf19f4258886b1172637413686cab1bb11742b084869157121c455988aaa57182ca9585baa6271a1453881d72625636e09b87d2b1b30fb417791b0b1af0fb4370838b311163562b598d38cd21552c68d2df1095633e22884beaf5f1d3cbd758cd846e0cca175c2ef05d5632e1d98b0ab177021cc5d58c984660fb2c63c6110c162ee2c62c56f2769630e3508c4eb1831a4cbd558bf8c3e177ac5ec6792a9f1854aac954f317162ee03f84c0b1731a8425586c2b16f1a7436156cd84865b32c5ac45b11794e361ff8607271962ce1138828b16315bcc48554b8aee552a957c67d255d5d9635084ab2ec962be2b787a4aa5754acc4558ad98be144c6284c45a3b64a2c62258ab893e1b7ac54c4ab0d91629e258867d0d91629634f86c2b14709b441457458d56))) (q (ReplayFast.packedGroup 6 0x5ae41778ae304e6454ab7ac7bb02da1ccc64a822f0e3a4df447a92f9164a622c95980ab03a6452413988db15c55b4e0558b25045e1eec38e816d0e66325463b937d11ea4be4c4581d305925b4a959c7bb02da1ccc64a8681045e2c9438e8c8f256631dc9be8567096223d497c886b1172622c365977f03a60b2405596d384d6520e1418ae2a5671eec0b68733192a1a045928c8f2566157c9f388f5117230a4a16c6a129054ace0b68733192a2c9464787bb0d021e0c11785b50e3a1c0c614845b0d42520c46688cb1192217c45387c52376622c9bd91b904ce074c2b28ae318d64ae45f78975168e06f4b7a82df25665bcc62e83672ed14cfe17786e2a2f316d499f50bf8d225b4a4bac789306d21ce0ac92a6845f2c943dd861502da323c0b687bb2ec608bc2b2845d0d021e0c2da93e711ea23b495688730a8605640ae8bef2df250b457182572ed921ce0b68c28845f1eec592860b02da322485f816d18d605b4614816d143a1bf4358860710e607dcbc787bb2ec61a043c185b508b608bc36d86dd0f0212e416482ef25d62d1c571838d0d5e090432c87c905420efcc39422f82da2874303872f0dfa1a4433086b12f1e21cc2b592b312ea619c371822f311142fe592976302da31dca0988f50e6a1bf435886070bfa110c43987bb0e5e5f0c62e850d0a2645e42e490bf245a55de3489576af871ac434087830c0e16d420f8c2908b65f0c3488ae3249a53bc5a357c38db65c4c36e579fa1f6172484d576da49a2d1abb1c16d0e663252b89c0f3097d5af62b592b280f30bcc03c8da2ab2f0f4493948dd8c162372aacd8931205554e3059552aa3750841b654838c2a5d8aa23c27b01ae09d2a10c617280f0884b8153d1a826307a9dcd6f7277125d60de86b105e601e46d189750b654cfe342924ca5830f6c37152b98ad605acbe1942c930f144424f85b28a6704f40d992c106d90c4635886912eaa61ba0fcc45b313505b659287bb0e3a0c44299816d03f2261c56e83c50d3e4ae24c3c71d0f762c9439d831102da07e43c285b5078a1eb448189871c0a4ae45a082472f26308a95cc73b0f5a240c34096f7288d261e16f8379130d07e6188816d0e3a1eec59281f925724cfc29986810e760f14a2388eb15ae2c941bc92f90f761a042da87330e3a1c0c97b96f303a65c0c2e7860b08de31bcc49961d16794cfe39d933ea57305b4592873b25724cfe4819920a5730b240b68533104a0bbc1e282e7151a091ca0e8ac282db2c9418887bb02da4cfc95c8be8a67f1a04c18869f0c2a240c47f92f911721f14a9686c308ea4f9a95cc16d062207e45f1853315662c943dd86810e761c741779955038206fc5e7933f2ff22c7c0638903017e4be479a85a3280d14ce0b681f90a662f8c0b685331352269c59283110f761a0439d871d27a24ae435597f9120624044129713114e2fa4a0f82c905ce2c7c12083c72839507ec309866a7a305b45e752b9964a1eec340873b0e3a1c14996956f11e623b435286ad114e46cc5f3976d163d14ce59283110f761cec1db992326590c460b681f90e6631d45f685330e662c941e28ae104861cec3d68903104a06f4a4f8b4506f20c441f645338e6605b45f683c5164a284c50b873b0f760c4c38e8533191a126ca9296ef2a36050421e822501be4ae2299c7330a65484e17788eb86f2619a299c1f932a631d2188d421184d05b60b68733283e0c445a2416d91d64fb4a0f816d151a0c461e3853282db507c59287bb0d0207e42da87050e06484c0b6855f27a20c4459e53d18e761e1435682410f52240c45f845927a1484e2b2941f0f761e142da8b3b1322090448197451839381634f8c798d5a2d020fccc790ace1ccc63c81f9143228542af858727a64bda63cc1f9283e07e44758733168a26444819483184d14ce592873b0e0a1bf49f683c9254e0de4c09939103ee381411f8533242523ae592873b0f761c7434093e7288e23b41e391b32ff2507c594449b8e7660c4a4a955883f32c9463c88ff0f8a504c63c89050ffe24044538903117221d43dd87350e5e1ccc5f6959703f2321c24d86b1191a644c61386793171126e592873b0e661bf424d86070bfe17f40fb84132d7a309a24dc2470d5a0f143998a13142e2c9439d83130e3a1d843af83670282145424d81f7242623ac11280b92571126e39987050dfa18141b084130246309c05f849b0b1e06a20fccc791206240445389050ffe1ccc5f69597078a284c50b88b5164a1cec3dd83130e3a1c1437e860b2fee16eca4d875f03ee07e41b3814108660d84091836d107e4b0c0d880b90351565e39988b5164a1eec38286fd168a565c64397f70b7607dc1b383cf06b9565e399992d1689528eacb820098f32c9439d92c90f5a26441e28be7325a2c7a592d4a323be31e4ca787bb2f3e2c94996594faf3e1eecca78c79265a62ae4769269a3fe46cc93454a398f25e7cca787bb265a23b48d9872f13222d0a934c3c529452c9647691b3164a653a63cd95d2f3e31e4ca787bb0d0249a439787010dfe2fac1db8adf0d220bbccaf88f511da4be443591b332ae2d0c35a96e9049e1164a7682890ace074c05597033156121acabc6ad32ad657ebcf8c790e3a4df2caed79f18f2653c3dd872f072a64e45a1899111fe1f14cadc56727cd656641392aab29f1cbcca78c9298f3) (q (ReplayFast.packedGroup 6 0x5f960a39468901b1d5c4064ca7994e147abf0c3b704860f0cbe6c6ad11f55a4e35282430d165a4abe1d2ad0dea4bcabcec23905ed5e262b2937aaeff11ac45f577380f20784b06576d8aee5892bb4c54b0ae15d8e22f98e926de1272a12c0c327565092b7bc1931e215bd62659881188a0e8c47f865324d95b4e94f928310ed5b3e2228426a5ab0bec39392d4ad8f1bb43cb55af80f21e3c33684672f39554e1d9967caa7f083cb5f551b8ada6242a5bc2cf255d4a3e2da97e08f9716d4340928f2659122e3e583a08907122c3268482a93f16fc2de8644a9071a1c2b29788a89702cc141542185de42fc1e7817d07c523ee47d94210dda52daa10d26d0dce23eaa0fd2730425506e1e898870ea601e41bc9813066a4824916540f8cf61e5a9f4c6ed074141662da8789048660ba404c5b50d06116c4044fc5846e07ba187c30f04b60ec277fceff20b2065c7e253d19f92065c782538780f254fa328d2ad2366150c2a086510de249b295dd1b3255a132cc3f927ca4c31a9c93052b988be150a959c0990061487e9f48542964b1e3cbb9484d8df21bc41e1884d24bd25d6b63985d2d9e1e5a408c079007e00f419c480da45a1814c9785fe8ffb0f44b3547bb9dfa3f0c0cb90568e6b087c16b882b10221f4400381d88943070c4069492892f012490f43978f12172a03cc497072e1ff425098f10f7601e46388be90ac64f9c47692ad281d01e6be78078892f0e5c03c84970e5f5f3c632449780f25f3c959839700f22c943dd87350e5e0f4424b8c572ac615e4be686b7168218fc64183c1270d125e37e8079072e0f44382837906be308c9598b2512ea1ff43dd872f0e3a1384289850d092e320cc9697e516814ace1cb98f100f25f3c5f4497580f21ff41cb97cf18e10e5e3dd84a10d0263c4592871d0c2a0e5c95c84a10f7625d41cb84a1164a1eec30a86810e3a4aec60e92b331714aee9e8839700f24aec35d84a1164a1eec30a86810e3a4df447a88b93172306c1e99562a7a30e5c2508b250f7618543fe871d0e7e144c93398bd11c21f149e84e8382ba517437c8540872f63c43fe8be32576128459286bf0f761a043c180790b6a506c60f84bd0d42129422d942d32865bdc46688cb15ae23d442f91bb049e4cb4a96839708fe0f4c96b94c11d05506e3fe84a1164a1eec34093e711ea22e4a168c1ea7f34bdc9f352bb8f762c9425087fd25764fe43408733285a2cf4c3488caa7f3128459287bb0c2a1ff43408c1f16524f4425886a32abd4b769f381d311ea4be4b8152bb89422c943dd86150ffa1a04c78871d17c64ae695998b9179d4acec8588ca9113132c0ae85468ffb01e4be786fd00f248343dd84a131e21ff458f8889167625d60ae94048ffb01e4c7887fd179e308c12386a312ea635460e49758f76128434087830b6a11742b288bf28351ff605f86fd00f24834c788b250f761cd439787030ffa2fa430a897517c215d4aa393e10cd218fcc92497589422c94c7887fd17d21eec30a80790e6a1cbc4ba857722f34dd45ef4975a7c24b723fec0790dfa1ff4c8c4889b1aa01e23fec0790f7612843408783164a16d42ba85cb18ca1cce2da8975119250b22e5c15d08be654442488931112516a250d8f100f21cd439787330dfa2fb425087fd168a0f04acb83d12f9e59ac31f9625184e644c2bb80bf326912863998c2709421cccc788bed00f21eec37e85cb27f22d122e5cc750f12172a250c73318ea63c45f6878900f22c943dd86fd094231a42bc8c2718b61cfc28998bd191a22cc1e98b450b97091c05f86af095316d434198b5266112863998c7531e22fb45098a170f761ff45a28c270782057422f85cb0952212444984a091131be42a344a9835e02fc357845f0782091c3c485b5104a21d4ca89179283a0a9ca058679043212a4ad747fdb26601e22e5c15d08be482c3fe928b23b612862a386f924bd125e39f84170d4e554a0b6c6a1185101e6959816d0e663254592871d0e06520c03c88e10f8a4dec8dc856518d606f495c9955045f2fbc1db8ae280f31eec03c88ed02da12845a3849718ba520c3998c950d0216d438185ca80f32c9438e822f02da125c62e873f0ebe1444a4192b3144228743998c9526f6157ca0f81bd0b660bbc03c45cba55a4d9463592b9185225d45f744a1964a08bc38e816d092e317439f876106ce520ca1092b2892f520c2c387bb02da1ccc64a8681045e2c94189871d09c2125c644873d0b761d7c0a0851109424f9c47a92f90b96100c28c88891082546a250c55f0aca31ac2b992ba892f05b42508497185150861739866892f116c95986b10f7605b43998c950d021e0c2da86fd31e264b45f78b47017e0f043578247289620240fb92df092e1812250c16d185205b427094830b0e1eec3998c950d02287c50d822f164a16d438e84a1094e5b4c3af8761028248fca1088a331e22fbc4ba949f168d5b4e22d849f256605b4592873d19121ac43998c950f061eecb8c98f1325a2b8c5f78b47076e45e4ca0548382da31dca4184a31851499e39f9266a9071eec38e816d0e66325463b937d11ea21ac2b38681290647ec61454838f7605b43998c95045e1c7463b937d11ea4be4592988b2da65bd487a80ab03a609cca4156f582da31dc592822f0f761c740b68733192a4df447a92f931164acc39a872f2dea) (ReplayFast.packedGroup 6 0x49facc8c1012c095b3e2df85c12d9d663e55c95cca567170c2e0803b2565663611682af2531662e04880d7015d662609c8221063a0db2cc3c22729e1661604780aeb2ff0acc9d541fd863e045a008c1fd0bd6004420c596b81f204bc0925967847a1dccc99400b801602bacaac7170e020cdca5a592f885a36d46ff58cb84e6524a984c0cf01b634424d7c6650cba4c244d7996b0db926be4d7865d0f024ad41189932b02b182c3048c8aab8b57140c881931a095a2e3629277281d01b6332865d0dc203c403656238e1216f42df870132aa1ddaae2cd47033a342aad3c09110514c1e9838c1931962f32ad0cd891af217ac6ca548fa91e38e26fecdfd0b92369aa47cdbd0bd638429d3ce391c0617246d753059b0e3652665c66f0e2e5a2a408cccb10221c048e252f1904609ea92bca71302a54e26f4c4551b69375e11e99329b6b08eca4f4da98b7a170ccaf4da59b5233ac23b8da4906b35f41348d829023204441a823d19961afc332866f0b7a19742df838506f21914c9995a71bae020c22484552b8a495c9c89305260e36846f48deb1bce012c95a86e132d60f846da8d83042e4bc424780c71a254c164088379179a375c665866f0b7a495c9c895a0906b204441a9305274e0de4a478deca74f204441a866f274e0de46f69391260d4e9e4088ccb0cde19741bc82ef1bae0a12982c811106a332c33787170b7a37b4b118dd71b5a4c140bb928d24ae4c1c9d38bcca60f64bc98352578cde197492b592f87720edc5c25305906a20446eb8dad1bda19bc32e8cfd051609cc5858aaf27224c12b11c3791021523e6eb948f1799569e2de85bf047a569a6f2ccf31bca11dc6f455a7889e19126eccd59032235b26a2cd451a0e065c6af4cdb8462084a57dc22d253120466658cdb1bb22bec408866f0e2e16f432e8701066a4e441428bcd2b43659c60c4dd98e121c5c98483df06b92bee66d8d9f19961c2438b81b515f656841ae4afb99b6204433787170b7a197438083bf079e0f2419a828515f61c0438b83351bb234cc1dc817d1b4237041358cf2ab4319942de865d0b7e1b8436e845301e208c40368644a61316fc2e182f305ce084a66dc81119961c5c380833507da52fc1778cdb2b422aba66dc7170e12332c1f682e705e64a641ae83bf05de19bc9c8881119b61c044088717066a2f346eccb85076e37c266dc5bd19b630649d3962299b716f48f083b911da36848ff81d72a72303257dcafb16162abc54c8ac10d025aca408cccb0cca197440894b52b4e1b72408cccb0b7a170c9848ccb0cca197440886dc99b31c24380877899a31b641f648358e02181c3878834950736cc2f58dd885e316f42e1803f04660bc40f74a678b7e170427c8426906b181c66586650cba20d436e4a5f8a96160241ac5bd14ce334452f88350c0e64bc6654a67906a181c66585bf14ce2a0c66d8cd9325f65fcad5530984660bbc0f74cdb906a2a0c66d860b19961c2438b85bd0b7e170c38082f305ce0bbc0f79299330a0d741e48c17066a0edc984992eb2ff52fc0a48d9f0cca197497584510db52a0e3038ccb0cca197436e4a6794ce182c54159358eba490a41accdb106a64d4cbf865d0cde16f42df85c307020de40f8992f050a66141dc9308b30b2c243058b02b3074784a8f8ac0b26b16f4640483586ce336c66585bd0b7e0b24cbf837905de64bcc9a883515f60ee46f84835b306182c5f388351605660e5848c17106b0ee441a59819912182c649597f8c0e65de380870ead175a2c9464cdb8e02181c2de8cd30b7e336c305870f19c152fe38487170b7e170c1af88d7297d361e6c38d74b2cf4e9c585962387663682ad0d58b1a6520466cf8717102219bc2de865d0b861c0419a95271f8a49fc0588288a74f334c0eb8b0a9997323c665838532cd332e9d3997132ee332c6ef8d3f0272588cad08dad044265f6a85836cac4752d46e696231bd9332e64799770e021c3c665597b85f654e41218195074165e618e950cb2ef4e9ccb895a71a662e8acb8c7170e020cda9d3c7090e2e16f42df870132ee18fccb8958b066a08dc9d35977991e1c043879966b2eb00dc1109300b2cb170c2e09964b2e7036c29959718e121c5c1af94bf079e65aacb7c2fb076a0c82cb6c65d0e0206043cf4dd19b5e37441358cfeb2d708c494c59698e4a49e2cb3d82b199716fc6655965ab264b12665cccb0c2a182466c4ccb8b7a16fc6658cd0b2c71b046e859618e121c5c15982af06b9657e11981eeabd33654af48d7c906b0bec394824303ae4ce441a8320b2bb16f42e0840eb2ab1de422a92fcabd70424af5595388aa190a9d3d3a70c85653e18d831d2151650e1e783eab283114426259358cde4e42c99c453293d64be5e58bbf0c162f1ac96c6630cd61b72c92cc8f1926185464059238aee1ee2c90c4511b4614e2977c45125dd529ea5388f2b2334b2494185f0a33f421c8cf858f232d644e88190bb04d63a4ac78c58d0b16464aaa3c7472a8d472626591c8b1ab18ec31e808aaacf1c7cab358bda33246342478f34b16b1d2c29c5889a5922f9ac40c07100ea14e2c3fc6ab31dd61be03880750a69618635b874f2f1d60de9a9908aaf2b189cbca57a1af420c92c17c04f00a6143abfcc9db13b200c28eec3c514da477492f57f788c2151ab27c0532c9d5f16be286692ac5))))) (q (q (q (ReplayFast.packedGroup 6 0x28346b2904f11da46ccc3f92bd1c465e8c4e94e23941a359482788ed2366388a827d21724f61a24506871f23be344482752bd9aca2834c18987f13b14a8634685dea4f734a449152179a1a285284bc3cf29de08443ab961d0c0e604c4918a7112e5343668889731a1a248c8ef89a70766346c4ff81d71aca00fc1e783c52149413e8f08797076e25a2816c047271d3ea6c94987e9d3f00ec0208e9f230211dc8cd4f7183ae639a705ce0b23a93b7637892b69d0746ccc184e298962557a711d87f139d37f613690969bd719ec3cd4de785f60574b6692ce9b974b3c32b8e829b931a1c9ca4dc7833a3eca6e2d02d063e413a6d5cfed1dba3ea26d3c72d27e53596a278a1c9a9b09cc4894d4b8c0e17844ff4d49a36e4ad269dc5b52526207499c4d398ade478a697ca7107664c42696c75900f20c045924d2b870a0faa694c2df2ea9349633d92a09a371cc4c604d13878a0bec1da985c9a2301e418097c09a1b093c34b95d29a0b014402686730cd20b1a681d641055a17dc017821299fb0394bea4cf7846211242fb864299d7028c0644ce7a9e65314afa4ce5852a0b5a671c6c1087e4e62569c22d07be0d6a41ac22532e5206618e8f708ff70f44c9140ada2ea123c8b840619496380c38a87170b7a170c38080ad00c2351c0be81731a52044c6a688651a0a03443fd8d4b1ab252446a4921719d51fee03080d301a23544af68d4a83fb1d7495e4061815a292c701806102fa060c6c781fd08ea362a0feca4b015a01840be81fd02ee33942e185bd2922380c1ff817d2bda4c1438b81770cde4a346c1865d0e02060c3cf85bf331a2194cdc95a1023a2f9c5db83b5199107f6056806102ee292c0be87170cde4a340c1865d0e021e7c6be80d11a16219408e8d830cde19740fe82851aea20d454f8ae1076a2aca0fec7090e2e16f4ade833d06c101860568a4b0ff605cc0308d7d01a2530468540619496360c69580ad1c060ffc38b85bd0b861c04a4880611aea0cec0fe8d0a8ff702b452587150e2e044c4328ce50e2a1c5c08987fb015a19b40c0996d0ab620640698ce30b564bdc0ce8d6890331c5433681810ab665b443285bd0b86340c68e881929223444ae485ab25ed206643281811a3a344ccb687170e02485c67b47fb815a19b438a87170b7a170c38087fb292201845698ce7030265b490b855b1032340c68e8d1319ef343418f8b950aca2e8240cc717015a1fec0308ad319ce1c5433681810ab61c042e185bd2922485ccb68e0301a6338caf688191c5234ec6d58deb19d71724ae34ce3833a359240cc5c3015a16f4a488e030156338cb6795ed103234b469c96531a7d206670183ff0b7a20647078de71b4e37f4ae3481981f2139440c4ce794963396ae28d5e95a7170c2de94911c060ffc3808a4b0e2e05cc6958d751a16360c19d81fd863e034c5cc8d8b2bda4c12030c5c3015a16f4a488a4b00be018438a871710ca044c0b981fc8ff71c5438080ad0156292c38b865d0ff635f46c68d2b01a2037c07c8d0b1b1666e44328ce31b12044c0b284e502f61e7c40c47fb815a19b438a8717030205cccb6855b022621943fd8ad31a3613946724ad389c2034c0688dc71b925b3c2728dc48ff7018c5698ce501a603446e38ce30ff533966888d1519ca5722569c715015a02ac03187090826142c3fd80d11a0603e468d80df1031219601d85c30b8250f240cc0630b7a315497f888318b631442b086830e421e5493d978a8ff737246978dcb01f24bfc62d856318a102b6337865d19fe035c6758ce719c65b3c3fd8dc51a9637242728289015a2b4a3fdd4bf19fe033452587fb331a0f8468547fba97e339caf68ceb19c65b3c525805f00c601847018cf707c236346bc95a11b120fbc27284190ff62194006881899ef52fc52583e11a8d338e384871519c6142a673cce719fd33ae67f80d91c3e55345258d9699cf036470f4ce5ad9e338e22295ac949703540678d252b86338c5258ce52d52388a525c0d51a4a4c24ae195ed19fa033c671998d19da66e467b85eb14960134af58ce69497380c2de85bf007e292c2e48cea99cf03546928ce71a4a035498480cf19c6570ccdd819519e966ee15993709a4b033ca608d24b37316fc2e09682b3430acc06155ed88a66682984d5ed29824c2268ccd19032e3542cdbc431258566d621a92c2ac530accadd411b82361f9cb1455b98b7a170cadc94911b3565fe072997eb3670de4ac559b19b6e0d246a759af81f61f4acd6c227043e08946d695bd1bbd66ae11e83aeb35316f42df86150c222932cc9c04f3325669e39488a8b34b10cc98055ed81b603546775509827e04c46a94e238322339a6dbc04b009236da704ce231c11377609e8ddca533085494c8d9aa52338a4af68e0e97930894a864097812e027c0c64bc18b7e4a445e498150c2a2f020fecd75331a35e40e180f7012e038469595091b061f940fe4bc98b7e2f2494859a38cca16f432e85bf0c7e36d437049658d0a0edc4b24ac998762b241db8bd4b1cb04bcc7259a18b7a16fccd056a388665a8acd0c6d925f9388e71184e51aa965761db879c9c076574701599f96ea2e3c1db8a9cb2c738e4cb18e1eb33b0514a3452b3809e04249594a67888e299accdc7090e2a666602780530a15665e32e87010f3d50f6026943cb32b114429b59938202) (ReplayFast.packedGroup 6 0xfc03d807d063e39ac3a997cf07a2192493987b72166430c109865b0cd6423cae980c3043a0bdc777909b052e023c4ca882892271eac2f18d1b007a00ec01f804100f601f47bd8f5f1c9a3dcc13987532f9e0f4432487b71f16196c33585c92ba6249a471c3dd26351f2e3a9974a8f57178c3a3872b320a1e82399c6790e6512a605f84a8815b02b478c45e3943a17862f087ab13ee178c50647ab924625044bd8d110f96238c2f087ab03ae269a471c98f059e244a3e5c97b1a2201dc50a807b05ee00ec01f87cb1226206684d93051ce91f2e03b897b142a01ec17b803d007e426c7b1831f21e91eae03b8a1500f60bdc68d803f14a2249c4c182cf2136238c87a45e38bc2178c3d5869712511eae2f185e112821ab4688873b00f625ec03e8d1b0eb619243d58077142a0bdc3e5881913fd238e01e803b04e60c7c7234819807600fc39086790c2a4264aa88e7321e60c646a647cb80ee25ec50a807b05ee17846888d1b128200fc528898f125a0f240eb90948f5717842f1807b12f601f468d875b0c9234444a0803b007e010416497550f5629444c7892d0792075c1e3913304da39923d5c5e105925d542f1807b12f601f468d875b0c9234444a087cb059e485c48983c9078e1854390873b007e0104b779133063242c22f1c07b12f601f42f08d1b0eb6192439d8d1112821f2c01e803f0f56178c16482cf2eaa485c48d89130e4218541e18e632dda0c6418d8f5c8f5725ec50445e38bc2346c68889ff00f625ec03e85e11a361d6c324873b12821ab401e87210cf21854a9286c52aa20f0c466896910be20642e645e19a221f2c4cc85e312f629bc2f08a7d13c63a0c46445e18bc200f401f87ab12663d7a3d5c94100ee25ec50a807b0f560bdc50287cb14de4fb44dc88e325b2241cc9e4a058f964bc2499c31b070a352a3d5c5e30bc200f401f8f5721260c6c1c290908bc71f2c4bd8a6f0bc625022f0c7cb12f629bc4a085e10bc70b2450245e18bc61f2c01e803f261e1f2c4a085e112661eac1238d3a8f571f2c4bd8a6f0bc617844998d6514b219e401e80410f56232471185c91ef60c7c89f47ab92821ab43e5838527da26e41e187ab0632352a2f0c5e30f9625ec53789410d5a1e1450a80770076010403d8261048219fc0eb82f714b243ec73a8dcf0e5a178446584712375178e3e5803b14fa178c73a975512664c1613990f48bc71f2c4bd8a6f1282285403b807b05ee178c9828a588bc701dc4bd8a1500f60bdc39d87cb14de250401f80410d2a4fd42f185df13321c7430393ed13720f0c73183192dd94c163e5952525e30f0c69dd3ed137128161678a0493c71f2c4bd89e314dd2816baa893293c74abc4f145e1807e0104bd585e10cee5c2a4bdc97b140a00ec4ca8d3b04d63a0269dca0512f6269e4ca803f2159265601d803f26b925ee5028d3b12f60ecc4d38a05132a34ea84bc31906363d7a6a5c03d007e428c18f8f6892f734ec6a59571140a25ec4b48995928200ec01f83c9078e5c524bdcd4b2ae2606c2af956b132a1cec4a083c3291223fcc21928b23b6471c4bd4d4b92821f2c50283c704821ab49558903104a50744f14d3b92821afc3e58a15003200fc020807b1a22352c4cc8d3b212e296453e868d272a177c39d87230bc6084c30386fd0e0a398c4dc83c906ba0d9c3b0943d11bd398e17d94b89a771f2c6a58d111332250450282410d5a1e1434281d7267234ec40f885f1cc6475284ac3c72129398e01d803f08e2398a6a5cd11140a00fc68d90ad13fe075c4b94a05807600fc46d892290330c6440c49f78e564e4a4f8c3b51a951f2e4a083c7140a1f2c978931113ee2834ac888ff0f8a5e2498289f0a6231c7c50652f1a62a4bc498888ff0f8a25cc39397892fd627c2988d93d0f954bc69788941942a2502978c7cb0cf634444d383c32d6625ca6a5c3c3298928163e5869f140a19ec01f8041120623fc45c87c509624df4cad86c30e3a352a502ca15132225024b2c5670962465a3e5c7cb141111ce1dc86870b6a075c23991d512ca50a447a88212b9222fa4b2c46f08fe4bc432c447387721a1c45188ad10be4a4c41188f304f611cca1447cb8d0e285401f80412b5a3444ae187cb0bb61a342ef931112e628344a089230bc6181c50283b923c21cec35693d7077e5d823e5ca15128256b449195ad1a22570c4b289ff04821ab434387850b6a1f2c1dc9653117e23d4bc495eaaca7116c4b547cb84821ab43c2932d0f9623d422d92f92ca611c48ea896aaca74cb447a882104821ab43c287cb08ba1a1c13d81d72bd75fac4bd55c988e209ea4b2ca151282248c4ff8965134d571e39d8762ab871c9c4b955ad807600fc46d54f38d625e52a62c2472f9923ee1db88faa87b46cc53653958d1a4c429c7c73b14d929a61e18a68a62300fc02098bea3eb01e48fa4827904e6142984c2e7079e34aa982c03d007606f42b5818ea5ff0f14c9e52bd920622e4c52527b80f24f6a90bc9331a36249a711c69f0d89369e34798ea9acb00fc0208da69a5350a44d891d49a1b1d34a7791a904221dcca698360942b343471193151aca25cc50a8d291246478447a88ed25f246cc9648a052cfe53bcc7689fea12f010452c85db14dd413e02398e49c47388c6b2904f11ea23b497c91b32592425c5024e239aca413c47691b32592)) (q (ReplayFast.packedGroup 6 0x1e0cbc94a2b8f0a5d1250ec7292625285639396d0941b1984be34a098f0e5e42502c73b2dd927fe12792d693c7005422a823b1549045e07c811693bb01e4b0349d981325d224e9c0dd336d273e33187a0939342248b6819b1e6926ce3e291db05f6547c327839a821b0d941ae810d2e1d152600a816b0a925c824d1cfe51e66065c843493b83263ada48fc15d14d64b3a40dc7552f1d11f6c18893b2a5907160e28a208407066c0d18fac838b27ec4e186ab123e1e1402980510046013403a84a308b610344d189b326623c9c78e8ef31a2e3c5c43888750b0611f41f7842f2376240c27081c513224b2420c881b040526ce251804f13663f724dcc219274633924d9c4a31346159c355819703464aa4481890510ea1f1caad85970a22139450c89b31d2611fc8bb49b380de007405a8053009e4fbc4f686fd0e06142a4d1c04d1345263e72e907b08ee41c248fc9fb1366247c4c7896f0e4e26e4c8588fe9373014c4c892c913aa46a449f498f93f626cc02685671371247e4d9868713f6159c4c7804d123e26e625189a393723c9248fc9a31392247c1db98ab0f35272601195329373014c8cb848f2315263e4fd89b30b7a263c026804f0ace34b42c18f311fc6068c1e49166936727ec4dc89b30b7a263c4f28051009e34b4180837913920d843a68a80933b014c027899c937326e49da8a8113f6273c010807313a629cc318807d0dc60bbc0f649d3809a013c2558fdd1e5202fc0d18961079e45824cec4d5133926e64dc89cfa76a27924dcc9fb30fe2404453890310ea1cec4c78053009e26e44cd89c909aa269c3918051009e14443b18367282e0d6c1e7896093931d6c0388053009a01d42c18a2f0a6e144cb2e49b9a6fe263a4d9c69329d1269e3ac850a933b1d2c28544a7827e04f43b140bb88b6129c05d84989333066c0cc8eb8932b162483e498f8b02014c026898f317a468c2b089c8931f1604029804d317a272a4c4c243076e4fa43cb4983869e1c6a4bfc1c319cd0ce603c833892f701e4ac54977828e57f4a6849739c0633d423b8df892d74b7c46949698c56493a4afc26d33150e4600a83908c930054b19440587de10bc2024331846a1c6c19394d90baa192419886b12a7d255621b803901ba04f43e6494f806603343e1494b829e113429c85310ed6593419484d70811250606a80dd1d2524e6c04857e92671d343bd492d8106020432349298e7e1a8420b86110ce317b43388494924f0d6ca33835e92471cec3a08cac92371c7c633490d8e3e1c9c5cf48f98cf21cfc289954e918b1a8445c8875094a4f62454c45b0d4212523dac4b1118a4ab444d98828f5719fc12082cf04e9104664081d70e521a141898261143e0bec12183b30f5629c469788a92626228c4568139044a47fc41183a1288e03ec3e9842d08061044853954522791eae3d58c810d0a098464a8395143e660c1d9824305f6075c394868511ea23cc47692f9104220cc8ff91d504ea511ccb78325074210ec1128139335d1eae30383b31902075c18982610f566494cc0868f0d621b7417981f521591eae303872b0e1d0cd603c83348e2312c4c1f464d8e56181c30487750e922f9a2f1c84b25b2225447c85450c9a1e6a2f0c69705060a240e581f0884b005404592ed04761dda056c01501e6480c976877680fb1a3431896ac80f70d7c46b836080ef00540278710808318a436d403f802a5cec1f440159a22005201ecee9052a40ea01dcf37003745bc14e90e880331c9c1da985a802b00543da89d900ee01f426085e300f6565c4e9801b0032277432386111d3d00663da85e32b2e00ec00c80410e8e6414bcc403b807e010403d807d1aca1a5432385de803700544e987b513b201dc03e84c100f6190c4e786091d3d005603b807d0f6a130450a803b007e01ec00a8955094a006c17b99131219006e50a87b5002a255425286a10f56257c343845b00ee01f426085e30bc2006401f807b007a02b447a88751172125436184130c0e006cbd78213129e17ac846403d8bc200f401f8041216a3de418f913a815b1a1c39387970f2a11fc48d401b942a00fc02086070b925e3200ac5e30bc21ed43d5892314de1c9c49384a3148e24a41df80bf002a15dc2ba8a2b26e628f200ac07700fa1ed426085e3002a2854061803b00360104a808425015a11dc720492992461ed449387ab14de1a1c2f096b3136602fc2f1801500ee285406183cd0076010478384771c79249e3da85e100ee01f42608015142a030c01e8927017e3a8418f8f00924f1ed403b807d0982005450a80c3007e249a491c07700fa1ed42608015142a030c01f84a51246249e05f8eec924700f47c085e1063e452248dc03d007600fc725831f1ccd244e393985091c719ecbed48318e8e1eda2f0c5e112fe1ed44c78a15127201dc00a807d01861314b32896a8bc3238c2f0899d0ff620c2471c5e10ea62672418c977142a24e42f0899d00ee005400d807d018625acacb842326b62622354d53903ae47fc41844738f06090435484728f6b5f3c2f147ab8bc600f401f87ab00f20cccbe091f528d61c3432d87b711c61ed23d5c9730bc6346c50a8077002a006401f804100f601f43d58913215a44fcbe783d10c9249cc89c91530426172486980c312960a74782491392261eac2f18d1b142a01dc01d80150032) (q (ReplayFast.packedGroup 6 0x1514449887518ee2d1ca0b8c28a5db0ea457152838cc64e4293fc3c90f45273e39589cf272149f635c825707aa08441d69729013e0b1a930c087280149460d68594a4331c9c1da9376a40f19f425898b696f72a841db8b7a904f209cc7b5059af1e298a78fc691300e0bbc36e81b50c920f9269bd4a518f93436128967287eb113c1fa840c99c703eccbc4cb781f2578263cc03301ae4b0a5c1c67d11725d3c45f4a758b6e105c90c49b3876a26ca52ec56d27dd293e22e869f24fa4ee44814a3382d649fa514c229280d288e34a96ac91d30c0419a46f3844e338a325c14f2c690be648287ad120a0be495546218e921884396877685f3158451486ab0ca61bcc482993d1446192c2c387a705f2212c29d858111d2459c1ea8bd694532414c9e8a230c9631e2511c90511ee158ca1c488f888a5a3a325c9052552192c4478905253e310498f8a228c97223c482947b0c964aac3558c4a8c972414a3d88f70ac6192a447d81b05f328a4519872b120a64f4ab582f9139e223a51dc72b26321de44f183e6911f4e445f442f99466241494f993d145255ac641874913ee212c904888f15ba31ec22e8243076641645ce8e05071e50bc67388e905f23432447c84b111d0e7637c839c94672414a3d92a9184928a6482947b1452157c47b864ba5521eb495586e70c961e546254a298abe2414c9e88f714664aa43d692ab0dce192c3ca8a29188d28ce48292ab0abe241447b864b146650c43d64a33920a4a7c3558c4094534c7cc324a2598122e0c5388abc94476194955444388865844bd68504941710f44fec1412c0527be22e97890aca49420f2c1e5253527ae1159784813b027405a4209841218acbdd4303adf2094c18194550d2a07acba349e7859e5cf24ebc78731c527360dc81b525a9271e33d8cb731ed270631886da936319fc9764483806600e424149ab8e96148c99e49a5a18642e42f5908e92c703b4260494789764f124a1c68113623bca485c56f1b4d23f6019803908b619f42528484906f23f4941936080fb481c03e8a12903b03ac17b407d941620dc4d2807d2d8227f22e5c3850ef901f603e89fd143619ec50187fb262627043a3872d0f062be42ba92150c0e1dcc2d085cb079a0f9a2e5c5b7103a172c43f89ee8b9726ac2e58a22903b250c43f894684ef0414b9b407d940616dc03e92150e8e09dc303881d0c6e18c44eb8953017e1fec4eb8a03006610a4514841710fe28ec2ba8e8d29823c7a40ec9cd149e552cc938a2510fe28ca13bd6c12f9e293a03ec783006600dc01c8a5d121629d4318868d00fa1e0449a89e712c61a24120845b301a207443482772e0a12124d2c9c1106e27f450186a50e82282c39689a5082e4d8448188b5138e17b24d2c9a513d5271e303870e934b148c3a5872d15f120de5058837140521ee3a5955c906f1a0c98a92ef114621ec95688372f9e0f4498d943f0aea4d944e3991d147520de98a87250d064bbc99c88ad106e228c43d934d09c21c942e28a1b0d4a4d24bd689a503ee49844e049a58e9a0e1401c8e0311a22694978897100f20c04a59870f06c2545cb138d36a6930e14a3a9348a69b4ce41c28a1b13d61a94291944326931df44b8860725e217bc4d281f711a14ce63a0874514364c6e3fd89eaa62b481c509531387a250fa988c77307d94c3e1c79866a60b0efc1c283e4a5e300dc01a83b5304d481e9038a0a890712c424149b193624bba1c9d485282501f6177807d0c6207a43718dc31b460e4c3be52ef806e00e439285cea5db00cc01b984ca5d7576c18f88130fd6045a974c31b2a19005600a9992a5bf00549774ccb802a332a96dc01532c94b5e00a9920a5ab0054c6a52cb802a56ba944c0152c9d49fe00a97208dcb0054372524f802a636290ec0152e65337600a8cdca42f0054c295203802a5dba8fac0152e01473600a97fca36300549a74559802a15628c5c0152eed44f600a973a89bb005426e513b802a5bea899c0152dcd368e00a8da2860f005418350f3802a4bb285ac01527a542c600a9592a14f0054abe5095802a480a849c0152af1423600a956ca0fb0054a72507b802a4732838c01526990b9600a82e4a07700548d84f79802a4d227aec01525d13d5e00a92ca954b00545524dc3802a370a793c01525d53c7600a927e9e33005490e4031802a00c2045c0150115233e35688ce9ccf09b41348e669e2f3a0413590ac9e03029c2344ef38e4a4a22776c6bb0d6e084a750d44f283d3a7e00a845125b53a0e9ab81a303363ed2188c2ef0621274e02589d293131a244c4401985f60062739c04b2d4539961da92d49c971d0cb7a4497806e125a723c6792859233e3a188ce9c831e1cca84df98d0a669a4a5c40b129522a625288a88f6b15843da47fb8ea21fea697c2431a5d373e393996e9acb1a24cae484d8d5a2132250c217094121fe353887e822f04bc08b4d4d81f657826a5c0e5334133f61578cfc83f7085c0fd4d3b89a25fda3fec7530ff9346e180941a9a2f1a7cc8a49ff87a627fa26cc30d09b10df603c837c9a2301e49ff4cf580f25832673c0792a4d0cee03c833a866f01e419b473780f21cda672c0471fcd29f603c94d88dff1bfc38087030dfa0ca2537c14d029e1df2535c7872891296603c957294a301e49d642c387a60b0a523c3c5284d28f63ab9710945f) (ReplayFast.packedGroup 6 0x214e0a492888d2708a4bcb4399aef60e643f68853077517d618491b087e74fb41e486930e62500cb9c802d2b0a5c9c9f183f28bbb1d5428543f3a8060fcc39891c50d260a842de8c0f23e21d5c2ee929b010a0e04c1243f38796500c89b8257276a1cc48e2879102f60fcc16f91f887e71cc434982a10b7a5614b93973907e619d435c85f51d8a17727c9d2752a753b1604082e32e5d34bea2698ee943b0bec1d98d2f253a2872757cf931fda065c7624ea79d5e06840ca819f1d4d3abe6d5819303223aba4c1c4f1130529ae8be8a6b03223ae28becff714d63b9a74dc1390fa53a2e9dc917d1d3611d4745517d88ee11ec8be53b9a2ee3a4c23f9196a6bb0ff41834f7f9d46123c7bf4f178442089484d481990324d7478b53ad9d463d0c0ce8f3ea7531c3438293daa7470e3c1f3539581d65e721cdc3b704861a24b63839aa727158499ec45d123d370e99e84b90976370c1c882f307d54e3633e88b910d612049c686c2a6cb01e42df87572a794b4639392d0a63305440788648a627093c92d52df8c22138a92dc5bd0d2a19d247dc24311f547ae1508c72a3ab1a24bf050f18e861eb228ec13509ca1472837c04d25bd3b360e581ec9b8f00940614ca9806a5702582c5d72d22538a574c0e324aa108a008c81710c20042573c0ed089612fa36cc0f30db257c2563c1c90562113c2eb922d2c3e61b2549c1530a6129ae0c98dc6939f0214c24484b904a51623bac123137a06440cb8ecc8e9341bc23f8e5a8d8f128c56546a9848e29d232cc58f203919362588ac68c87039404544a9a0ae44ac2c7912688e3175caa24411809e01441ad43058c0e54ea118c0510462022a150d1eb060a4824208872b0f42196c15090f119510a862548643054248241828411139e2fdca9c92d9120e55acc9e8ca4882312a418282a10c861cac3d08677241210444e78be08823075c1d982432a724c4c42487470e924be441091d504f611c4208969318c512a6182872b13ee12a469c8ae6895327dc9048ad92ad60c1457586430e561e8433b91e30abe12c432692ed15e22ad490a8789151e091c35184a915891936c9e93731206144445c98a50c0e18243ba874915d10c164e79209060a2f9432c8643054254e442588950e56478c2af845d259d0c16326865905420c14321872b0f4219dc90489f70d8e0bec354874710351b1e2da864d0cb20c14321872b0f4219dc904956b13ee4c645f49215163e0b3c351824114d62f3a326c6590542190c39591e30abe55ac3638a9317d219342b78be295271964363920917c91f268a9954521591936258993d26e6193448146c78c860a84a9c884904861cac3d08677241255ac3638d3908ba1e1c6368c710d3e4a3a363d53925b2241c425889505f64e0cc9e940d18f61d2c35446598542190c39591e30abe55ac4fb86c715260beca3786590a222b5c3e48adc8cb327dc9048ad90b6a117439587a10cee55ac9b283cf1c0a1962549c9f715651f2625893728d8f27dc559845d05421cac8f1855f2ad627dc17d86c7160a4854549945b02ba5052363c9f715c627dc22e82a1242a1b1c3518a8c8d8f0bec4fb920915b216d439587a10cee19663c38a8d048e1b1a150c2a10cb11b1e92d945a8cb30c144fb8a9e85430c145ca89cf060a55ac5ce82a1060a1cac69c8b9685430c145bb845d0f0e0c14321920904860a8434f8b99327a4a3c48142a1860a1cac3d0865b24120a848788bbe85431cac258845d0f0e0c1432187a10cee48244fb82a11622485498c42a18b6a090c16786a30cb24a4c3e488c905421b1c0fb86070c122e8cbaf8b9aa6e747f4c9e5319a5da206a989c2fb0d530ecc35450f187a220c2738c243074539a607283e89bfb43c46fe826904e639c26fecdfd1cd12d5605f87b0908f0ecc4234b2da9fe4662277cb55094a2cb2182d4630e561c3c90489f70e56478c1c78305066e05fc989802f07da08cc9168ce723d61e8432e865b2ad61e2ca37876708aa137c277943a860b1c341828fc526312b1e2528ac6a6cb1cac8f1946f0b4e515a9adc27326af172456c53058106022417b4e0ba006407436090289477105cbb1481b97462b8c2088bee8c871cac8f1856f077e1e8432d92092ad64c14a37874d070a1c3c1f393a9147608ec32181b5103614c2326c51125f21934538484785f6495ca9c86071092211c3be92f910660d9c705534f9f3a065c767534d811202142984a89878e2a22586c3c716194d261e08b1ca21f11742b08542a14b0efc1f44f6ba14a443c18e8f6aa3a30f148e8489f878a057444f5093860a07ba0dfc1c1037e424c96a852b0b561b92849c1c1037e424c96a84b92af54cf625d84b907221df436c83eaa6730e3cc3952b18aee4ac298dc22526014b2e23292ca91df1654477879aa62b05d4826526baa82224a2f6c60914e1138e39f926b114e51b42f684e30ebd499eab09266a5e30f24953837925e259ea989c1ef07166322978c1791a21217e390885f114e17343b081d306ce0cd28fcc25323f13dbe7b7831d21554bb690492ec8d9719f425886ca947728ec1f252eda7da4bb2977c25330360bbca46817b23f14bb697683a92fd631aa976d2ed24fe157c1d492ef0dea32049c892a723be08fc0ac8b4725e2224c97252f18d0a282461452efa4fe15bc953815923be49fc2af83a908ba)))) (q (q (ReplayFast.packedGroup 6 0x50568d2940d8b3216840c7540185724e729fec0cf01aa390a9d4c5512e451096a70842532c548569ec907ea34b0f448d2520187ba1dda8d2c4ef24e658649a6953ea0fb1b048bb4fcb825e04e47e14fad8a1a053cb9b853100f211543bb4d45ab8a35127c6c131027a3f0a764cfe91f7e1b047ee4ea78d8245ba418cea7282913be277850d0b4216640c4818b2c4e53044184eb584fe5e023b6d8b130aa4ffc09044ef8f1a1afc3a39215054213bc2d0859f0b3214ac2968189031656ec3b68fad1d6a03ac039823905d2549c21296230f661cb4a06476d8e8e1dcc3b683ed07ce109407587b3003a41f47c64eb5a42a56ec35f8fad01d60bdc7ab827f2f364ea41c78334927724ec75a819328013ad676481911d6913be277934d234a480490a80c710630f446d544ef8d7e4804ca0934d242a4ff43a38a9308aa4694a1d83df07c215f4418943d0eee19a438180790ab605fc2774f978e223e5c76481a320191c46388952d1d691c460d0819d1f9513be9e084ef0e224eb49b4942d07820c6c88c543ba42a2a4c9a691a508aa480435f9941018e50eaa9fc38507a23d4aa99c3b717cd46963a396050056042c1c283d1234950ee70593c128aa1b047f4819d1e6d3e3607583db205e10947c6877700e6014ca1d552787d20f9c07590f2a85b3c147e4819d20154f06794901d033a3f729acc2b324a5109607584249ea7513c7a95353a6a640540cc8fa0a6a706549e051a59d420d727f8d1a51ec53eb6a938ff11f5a1b049a952618b4253da29bc4510b3e498429b51a59f161b047c04edf83263c52763d19722121b048d24eb19dbe3b1c0c981911d613fc6a938e0b03263ca27d6d3591c153e6ea168f9b1da6065c7d04f9b8326064475e49bd81ca109249dcfad1dc206747f847759f361dd449d89bcaa5b067c785462f8c5e022aa93d21b2099408e81181911fc53ab60cc819b1d593ec67d881a31dc9547e01a9300a6bb026405a4553a5b6154c9ae5093820a0cac0f7871b005e137a830d093066d41068209060a127424c1994ef98e2e1c5477c5517860e0cdaa85c07500e214c29aec1690aa24d7438d4eb3808e3aca850c089214143ae041807f0a69428604285349f371dd47cd4eed83923bb284cd0992142424411190eaa9ff08ec3215241827a4902a7cc65d0cde0a2a82dc65d0cde0a22820d0410d82416aa08c6612821539632d9800a9b3111c2144f4b848656d2197cf4b2f5d005e00b832ea9a305746e44f4b89e654027a4c6bf318e18545db4f45960e0ed455e4dc59b5a34fc6b68ce31bbd2c666e28f451e920c647a54b15876a0ee4558489991325d046644aab962a0b3c56c861515552c5658a86151631531609b99aea94b1c9ca0753f38332065c7854eb380963aca9b4c6bf09622ec284cd0a12131391635f85bf0c7e57a26e6c035006e00cc7224dc180525d326cec047323533be701828319de37046e6935b1b393e560bb8daa9d4b111c9b44dab9d4a36aa7c6d74921924fca7a9c753124d3be60898f1c9db7011c76d4ec79d8e065c7ca42039d6a080c7e54ebf81ba10fc9804ea781b63be26d5cdab1d4e3afc0d18f8c9e9b3d4c7a654a180e6480aa0ad4151df152360c8819920213aee75a86c11d75505606f9414a143089c10f8225141e4282a42c045011e00cc3e887e10fb60b3c0575099941e4262a37c0a50061283e10a8a0f21894266110822921313d4e7a386c11ea5415681f86c120a9506e110831d283551b618d941aa8cf0f641ad47e1929e1f84a504edb809201147544ed59daa0c6476d502f80a208b40454dc59b8a0c6c18e902ea89b51348014fbda3da1c34a174f919f7a40040d18f90a8ab3bec801819d1f7d3ef60d0819d1f79513682681911f7d3a0e7418f1520da065c7ea42558cc609541279440a89303640668f28a88f00d4adf53b984524ee27cccf990332403aa21d07f1e52066c8b0543f804e00ac0b7543da41a494a9a8c0dd26a10cbe197816ea8733a4ccc28f289d5f11dc057808f1e35190e02686429d4b3a9c757819b03323a92a18d431233610d48c25431887e10c48c74e5b846608e41994e3f865e02d271dce3f1c76396a832d0651dc138ee06c80d31c75396e72d80cd1dc138fe06a80dd019e38fa008c435002150b67fc8eeb033a3ed293dc74d24f541961019064a7b33ca40cb8fdca7a70d144e45351819e3ca2823d3d91ea93be682393511df129d622593d28377090c53a41b7836e06ec04554278b1a440aa0fc67b0e3e5a2aa03cefb209a065c7df53d381da4f4a8f8d01d280e41fa34cc3ed02a647c22e8c5d10d314f6e09b93daa83704e4a858376a6ab09649aa82c089df1afc25884eea82b0344770540d8d320272a03c1911fb950060cb8f96a7c701449f14eb3808a3aca9abc26b26ad4ffe01280b4a7d33fa40cb8f36a7c70c1c01881c906754f6e09d812f1f5d3cee098813f1e754f6679f81971d454f4e1979696a78b012ccda411b826e046a9dcc4412ba125563f38954a53704e4cbe51f98d2a1cb48f94a2789ca289a8f8c1b9011546c61c0808aa26f1e343c7857e9307562c03c8982a19b01e4195871aa19309fcba450c5a192431411382192199431686490c5043a43aa864c21b0452089486450cfa19e0864876509d86360c7c84e4fed8cea154c9404ec5a9f21012607c13d32e9) (q (ReplayFast.packedGroup 6 0x1c745f18c7718e2314cb648c6d2e3e2e5c3c4869f3062185417d89031202138ca9092f918de1734b0e831929722cf2579ceb71f6241a2326c64d15e5551e1e38b169767181c1b3954683c307844744b7d86f260644744af58e86558255bc74d2cc52a8e5518af507722ada551cbb316fa0edc5514af595ea0ecc60155b598ea2f8c1db8ad689171c9c17d848aa3a34744ad7cc7517c60ed45cb55adacda0692ad2d7db17cd564e13f8f5aa9e308a4a784f2bb15a319a772cee51e553ecea608a6a8e273fdc0cf8fb28e0f1c1c389835e9e4b1b5c17794f49dcb3c942c78ee49e63589c79854fd8786497a128c2ef0d22236c14494fd04a207c295ec081097d312695e993c986f30dc6244c13878a2afa55dcc13078a2aec1dc8b8096db1c9c5d14b238e9a249a04acb2316d9024e04a8093117d54f603c953caafb159c64a53b982824ee2abdc0ed26b955e6385836096732d0c2898b38aae71c943938b98aadb4c14263556185f64772aaec44b088a0ff2aa8c3b707722dda07ac0b301e946c61c191b0aa9f0bbc1f655478e465482586c58329b92a2659383c5161a0ee45444b27878a2c9aaa0c4312c052c5e38f8b16964f0f1c593552d8cc60b02a90c73b2a421d82842c7210ec126564ca9084aa47589ca91437f86020dfca31874d3051549e090903aaa3b31742898c92a33f30dc6625191a322467aa6ed4dd23450e6e8ed87c50735421684291950b1e4672a85c5830aad4646c7890830b1241fa4cad191132a42028c8c58b0b1a4642a7ac0ed01395376844858b234152f62518bdaa9433b9c0d18fb2a8df16348b3543d8cc219a437043eb87a249cc7a9835b045a0faa624c4a318912c8e1e28b2299f3380c23f847519f150ee2b08c66a85b199432e99a30db5469e7ec8fe90bd63eea8c6d18d234e17ac8734fcfa87e3704084946e9d6f3adc0cc81971e1d3ade7e7819b1d6d508e0a797b4a81b1144b474e0f88aa1144371443b9c0610ec2178e0e942b0f0450a53e98e462e829d1d2d92cf14d8e3438567094623ba779c727172d390677986811c8223d29a7d9070b2511ce5bb8ab317ca2f9c2398b1ea6770f0400c4b23878e2c8a99ac6ab0d16090ca9c94bd25b21bbc9b1532387860062609c3c518212db660983c116d937666ec8d94a503523c52642aba6820aaa4dec04d13790ad615a9252a43b06548b6517da34646642c69088911b19ec44650918ea21ee261bc4b1186d3e869918293052e3bd27c8cf911f42067c0d08ebc9f433b4c0d18fa09f233c547ea819d20293aae7c88eaa9b230fbc217841894d729ac9a7917c9ad73644690cd6b03263482111c2230452431419e9090a39b5fec8e6511db32e447471851e5a712462ec7d9088a30345a47f281a31e6545ee0129736a2eb480c1af511da5b64bda086c71902193d461808f5094d70564535451d8866147244fc563113d279e33f89e6a13319ecc5c494f808a253a681c23b1a052b4e1c08ad2a1271d14b924f3b826e3cea582c237160921ee291887a83d318e40f44eed84563bb277bc6a3284526e602489b8815b11440564735806e1cd252cc73d14b119c635386708de7037c3794d138e4e344a761c07923151d563aa921c986f129461b4eab9dee3aac0cf8ec2a11f2f9c3048c0aa0fb40f47dd81971de93a9e7539160a0b74bdc7185055967a2d142b18b3a9e8f40fc09c8f46a0a71bf4bd950519b3235740cb8d26941f283c84c5031a30241f487d4e99a33253d488548a191421732744ce89232a3a6423b917a9ea352849ea497f9fee414c7a8903112fe40e27f1d26f1d2349d4711498fa2be5c1c87b4425884a263a73bce7708f611fc88e4e899fc63a2423a8e909fc711ec23f91749f83196c33182be8e9356249ea835c884b10943a44f6da0aa41427b3c13d02623f02798cf31210a065c7f14f5b84662a42511cf6d1ece0c647ad41e983d2288a811c03526693eb6a8e86c89cb319e433f8ad8952341840fa47b3a04642123a3d089204e06447f345d182ee3e6a29bc38f07d913be06980df1df50b1616298fc8817088410d908e87f704dc09e8f6887af2f9c5538a912d662c02162c4ef058a05dc27782c5029e0f5c35f85370a6a11340bc8e8a87af13bc1628177058a13bc081814f024201e43a381790f1a4e8c3d983d7081656941fd95472a16154a1fdc3d7058a13bc20581790afa167c74543d789de0b14081814f02420e3c16284ef0f1a1d1c9d18fad0b3e15d41eb87b30206053c090807923ca05e435f877707f60cd438c93e90ba23a2a212c47b08ea39621fdc07902060cac11b871b21260fec9d485d326750f5e16286bf07ae53e482d95bd2c450f5e27793a3058a040c0a78121071e1e343a38fad0aea1ecc081814f024201e43bb83d725024ea434a871b084a23a27d6c1031f5a612c9d48328a7470b142778103029e04840b893a2a3cb05e48f253d1a7a2418a9f4c71b074a4a02212c32b046e5372162c2c529820f4421285a127d213ba212c4250a194fa6b0c8e82a4c34fa484542c5a81a0f449308425058a13bcb0c93891d05498635f84250a6e13bc9308175282b113474551a59f7e066487c442589de46942ba85a10b3e1664a0a942d0f1a1d1c295852d013205bc212801f07da3d7489e4425803e1dcc3b88424a85b4694a0a94c109de1684b0c83cd1d05) (ReplayFast.packedGroup 6 0x4c046bccd8b08ee33a26bacd75042e35e26decdaf042e36f2a84d5092c0d3776b048ddd1b19345602580451a293856701843708723852aecd5d92bcd584611b9952ac1b35d46c18ce926b63652b04c141027e3602b03cd8d026a351aaf8c50d062d57ae91988e906b61d5cbdc4b7da4a636aa0f2cb7d06f21a3403c8b7d11d259ac1ad875703c957a622096b09ba34e9c6e88ad8abb7199432e95db0db9527e03a8073293d576e6eb86e0aba71d64a9e84fb2465574674390b304d643e2ac3d4c92a0955568b0858f22c94ea6367992aa44304cc09e8fb4a19f1e3c9104eb7a752433a675ceb703360654769467599d619d29e4d3c906bd40861ad95870425196632c9020814b1b3c36a80a492b7453c8a5858922910736382895b03993a861c087531d41541637195050dc1381e21784391c0d1cd618e8734a09341248984fcd9f9a4592aa4c6e10dc61ac43224ea19d420d92359c6b30b0151f63ac8360a8a704ac015810b2aa94f6e98995888ec71cecaa48762a617087cace50c3843a4f122f0d2090bc1427611082292185412e01a80391ef5412618e90c291cb239478c877ca08360ac6998bc08a131424a2990529f434ff474d8e6085471ab41514f6d9f4243e4865829d1df53d96a3e8e969e9f1d2cb42850a9e9b198c9854f3b8bee336a493c759124d24b679d892c8a131bf438185089e7341047b6831b1e9924b69ed8f4f026a3ce2118c2310bee24b2774d0490eba412a76cced90d823ba2317c5290a4e022a316c62d0c5d3d6684e8f5906323d928cfc5f30d7930de61b919e9bb710f491f4bb19bb62ec24dcc0d11371514ea0c92889bb7161c9b494528d0b376c645427b83ae1a1413d525784861e24bb84a1d943a495a9b0c611240d4a5e3c286ad04824a5a466c61109c6233490352f388aa3a9a4e0c68d138124ce1c28511126547e679383e48ef71cb431b91f9089a1dea450c6791141493693a9360884f00bc21351bd8482117c3c3924d0de21bd48de9878a49b117c3c392f32f6e224c377924cab931c7cc2855c58d124932ae1d6950ef92f2e38f8bcb0e4e338250ec3bf143909e633f82cf048209e2666c8991999570638f875eab7f1c7c5f554378e7652224b4c08b1e4e25a2942c2c9250d3c0622d867d250922de03c9437116e14dc2968f5c9c8316d472045b98e4a2f921cfc3f71e010e761ce839e86733bb419c44cd8b72133446c525d88be4974c7455b58e4e37229e4d3c906c956be30a8a709a0b119c2328d050061231633e88c48ce3105c3384e4b85f6392aacdd32d0f2e1a2456c55658c22507aa3fc71f2aca51fa752c14f1d4955861c883ec85c31ad417097169edf3dbc88947e1808a1f82a8bc6610cd21b6a386c079066e1c343bb4ea78e061c2c3bb476f9d4e43e2389c7130ede41aaa75c08f052a2cb28bac41122e953a63a983d107ca0d741168ea09e9f3cec9ed8f4ea7ef00d49fb8d4ca753086c11290caa5774aec8934e9ba7fa033477541cb839629f2548c22501a23a6a118c4492c1208c2111c2270445044608893a8864f2a4419381f49c9300d40198e48a91b30942898c1aa39308d40f650678e2e36a419d4ff38ace316c2898c909f5f2fac2898bde9b83159c5f64d0b9abe068468547b38f663fcc833819f1f5d34466888dc12a2d3ae68e48f11033e3ae232cc6591ff151f6730858f1d254c4e989824f2b354aee74991031f024524834901c965b0894414482f965a42223efc23715210b6606b895f04da1f7c41782d88c6b035c112919c8c6718d4319808a874b0e9495d9066a43b487484452bb874a3fcc0d08ee2a4574d1c36b86d12d114746840819522c547260d08f10a33b09b43ec895e979303ec5e450699a9a51f44af47138ede1c4a788cf11202206747e84fdfa2c63f7c0cf901ea01f159c50c4fcda2c216248b44fb18e9a1de438283609f330c0419b4f25ac8e00a4b1f4bc986362f22149c29304325672451c8a3032a5bda451d01103363b3a3b7c8a30edd3c36173969e8edf52347ce47698ede1da438d4ecba19209fc01396ba9d6f3fe477581a120d92c363688f24914706540c88fd08f673f347cc43a5874a403c0c98f0c874b06540cd8eca862f3adc9538b0d0f660a846398eb725da1cec3c290b530364ed40ac8c5f18e2314cb648c6d099660c42da872120d2185495d8901074a54bc52888a311b20c5c5cb4eb79d6e2c343d982a118e6606c9da8c5f18ee31c46298a4f18d93ade2c184dd004e5bfc58687b31d6e0a84639981b276a3ec4a7483070cee2f8c63b971f18e231b41e2869f29d649b23d9c5830f66468a8a6c25332111ece3d98fb3a16a4bda795cf111fa2065c83547b38b061ecc82f8f2b20123ecc0c447b38f662c34ada4fb3ac4e06447e347b38b063cac7d9818925ee589c3d94fb38316062426e97732b163eca798c11f0c763c9a504ca09183d3cae8e88583161a453497b919d1e560e3c6738f312fb93cae6398c7718ea3cac8e48c52a29b47442c18b0d25ee56bc8a64f318206640c79851d182b2160c58691d118ee31d45f1922b15ad47468e8977309b954d6177838507d9474663b8c7523a22f8aa75c61514a14fbe1e29810a0d31c8430a869f306254bc4818367117254d41f14fb197c631dc1e28c7317c631dc6388ad730222e5a75bc2a118e6606c9da93ef29d6))) (q (ReplayFast.packedGroup 6 0x8e60368e0307fe64bc38486650b7a16fc6f4863f1b6a568c2248d152e320f6c4d78da90472060c6a39813154519be03686650cba2552336cdd51ba116a6079845121e5169e6eb8cd085e3292c6a28e0300720ffc2de85bf06a63714b01959f15062eda163d5d91c0600e452587cd058e1f9c69a961b1ac508d6332865d046a197400a806d0cca16f42df863f0dc264cc22992bc858f342c0ca819b1a0d08d636e8286802b005416382352bda16942d485870b7e170c0c182f11bba0f9c46b85c11b2e66e46c48d1512f10bc6af68864858f005411a85a50b52161c2de85c3050e66e46c48d1505e60bbc4d781ef0473576448b4235802a16a403682872bb60fb200ac0151c06387c23b8cfe802b060c00a865d0cca01b438b85bd0b8608d4a488de906761b6c82080150cca197411a85bd0b86524438b833b00da37a436d8df101d6380c1ff992f0b4e161c11c83db02aa4a2468a817b05e250d4a558d4506920b1a178cdaf0cca197436d806d2532350418f8d671782365211ac0150cba19942cc85a70b0e540c1f483ed02f608d4a55834514d508d61f6806d0b7e16f431f8e0307fe37fc32e866f01620a1477c95d714ce56e4cd88d3d1ace365a00ac1bd0cda08d40bc82f1002a2044432d5bd1bc1005670a858700da19942de85bf0c7e36d4b8c89af089236a468a88651bba00544c080611aea579a432c06d1b6a112468a85bf0b7a199431f97191b5226bc70a858733660184a848e0307fe579c6d2821719da11dc6dc4811802a52fa178c235199605e4336856f0b0e01b42de899b10220bc46748d831abe39146be86351b010bc66ee866f0cba0a244328e150366200c55c8d4705e25f4c86295e7009233b46d8895f1ac10bc66ee865d0cca1b7c337828910ca38540368e0307fe16f42df85c30e02562c0f98a0f1bb20bc4af38ccd178233cc1da891c9023266c2de95bd19de66b432e86650dbe21942c383e932c60d14178ce1500da16f4a848dd92bce56cc52942358cda15bc66582351022199432e82f09023161c03687090cca16f42df863f2e320b9c8338da91a8e262c1ed87b712e62a2440842f18db60a1e03682f1305508d611a866f0cba0a24143899b80da19942de865d0b7e1b8431f498b9c2a01b470199a3089234546bc89819c060ffc5258da5181e33c24aac6db20810bc603685bd0b7e56c4178466d830605ec2c385bd0b7e170c3369491130252ac4c583e711ae343c4aa498b8b0e52ac2de85c329223514aec8e150692343c48bce030072365c6de8916930316f42e1949101d6385403686650b7e02c4b8c82df1e3a18fc94c8afb2bb2371c6878d9712f3380c01c891794964c02336c23507d219b4a5583451a8919b605883451df10bc603685bd0b7e577200ac66d0cde005405480e532c2031a11ac06d0cca16f432e85bf0dc218fccb195ab191501b6036823500de2be417885ab319d08d611a865d31d6245c4bc8cf9046a33ec7014979846a01b4026804f05e205cc96292f71301245e11a8e0315f20bc42d08e2f08ea386a11ac06d1b3e0bc40c0823515f2659c1f0865d00da01cc33785bd0b860a240f78dd0846b197438087a115f219bc38b82f102ea4a3411a806d135206040bf8e0307fe25e419b99551baa34cc4cd8917076e37924c0cd691aaa067468e496fb336014c02789ed13f6403c70444c588ea387a056cd5713d901b64f1898105e2262c0a9896f01e211442d5865d31d61c2438080ad0eee01b426249e385e225bc38487011316054c056898105e2262c0a9896f0b5203c4384865d0e021e843bb806d3281262e66c898185e225bc078898108a20e424c0c2f102a225bc0788649268525be4b7898125b61974c75905a93030bc457c87090e0208d44f1877712f30f84178423585e2060411a86650cba1b840bf85c3030219bc14485bd0e2e0cdc0f98d3302ea169c5d892ba846b19bc32e82890ee608d46e8496f837a0bc22e0c5c1045208746d945c19bbe086c6dd42f19ade16f42e183850e2e0bc419a94910cde588cc848da885e30bc457c801f2e6e35bca5a838505e234cc4b785c1130235bc3848701070a1ddcaf684a31c3d17061788af912de16fc4c580530a464b344bc42f19ade1c2438083850eee2be422a96231cce0bc42e0911c85e31c5c19b8335029e0bc22e0cd6f296a399c3848701070a1ddcaf6865d0f422be42df85c30b824a04294814f0ae2643c8588d52a50335bc3848701070a1ddc57c84551e4e588a733cd6f0e121c041c2877715f21154b11852d1e4d385e70183ff0b7a16fc9d392809c0f56f40c18de1a9f2374203bc07707b63a0a6e8ce030b7a37c471c8cff26b636ba163c6650cde52ac16393949b6f37c46a0831f1b5d33ce38b85bd066a33bcac58cf31cce1b046ec4d6f9ade65da143c235050d35be9888af89acf380c01c8a4b026e4c02698c137027a34c26a9cd1512ab380c6cb8e1f1b5e35046b78de104422554afa42878cde19741438e0307fe16f46e84cfb9c2e11dc67d4d159a2a66346db4d519ace0644ac58d510b1e354a6d0d4f91c0616f4b064cf39c0616f46798da126ae37b26c6c07500de12fa11ace0307fe19742e18235288121965258d8b01be35f2089c11310ca35126c4ce071c052be6384870115f1351e70183ff1bc914766c68d470a3a3622af3ce030072) (q (ReplayFast.packedGroup 6 0x29dc48d855f30a223d445c867b0d3e1c5c2d8849f0d920b241e483e8923f130c2b58c6a898715bc2af84c319e233bc22e891f17d933be343845d05e22fa40ae83c524222c5c1da8c8b28ea33ba678c56f192a130c2af8bef0d0e0574678898126f633e647692ad25c933c65f7874d28ea0e145d187790e4e0ed4396879d103623b4c7091ff2fd22d1a400c38f1f7a14dc3be811f2129130e2b7855f23be4e449f6880107924a9ca2b815919f23814261845d19e2150c2fa88950e3a23dc482937b0f521cec6484cf9a93a33ce64a8ba315c60ee46e44cf198b60bc462b4cef973a0bc45d04cedab860fb2675cc9517463174571872707724dda3ebc7d70ec925e6123945b0dee275a36cc6d912f133a6bde88c899c74eac8c546718e8a19c266cc72518f92d561e38b54999b089497a83749997589c5354015802a433a650c0152ba51b3600a86cc981f00549d440a5802a029233ac0150ce90c9e00a83268ed300543b44bc3802a58b25e0c01524552eee00a90cc961b00545864bb7802a53d2592c0152a792bee00a8fce95f30054b174983802a260a563c0151fd92a0e00a935494cf0054563409d802a027213bc01504ed25de00a897694c30054c364331802a0cc252ac0151a59294e00a9688949700545924a45802a5ba2516c0152355289e00a94e0865300541944a11802a5962281c0150a05283e00a951294030054ac649e3802a4e1a3b3c0150ecd041600a8104935f005491e471b802a1c6a4d4c67b31490e361c5838d1b45266e12393808f67129c98043a5874a23043d9498b882e514238bc55f04de614447691b3306226449648717169d0fbe1f78418919f2d0c62c83c7119d260638f8c9292f30f6c3be49738dce61424b7c6630cd61b6a4aaccd7082e328247dc015277658ba451d945331121960ae88ce8dbf1a3436f481185ce650a3b6c69f32b237aa38bd27d19591c5605b945e8e134f8cb7e47019d224b22155d253002a039415546dd8d3a60ca337d4ef17cd19b648698508ccb089cace465d894a2f622e1c4a517b9170639d87608b7f1ceca5345bd8b7a228c7fb81a11dcd16f6451906a8b4f0de47cc4553844a49e229cc3bf19d5122e1da848a8a3b056475c44c58e32473221dc1bf1b850dce0558e9a8447181c111406d826601b2086c70b02190cee38f93e885e3159493892b70dce117437897bf0a7d0b1e3c78552850f15bc3b642399e3e5c6211ad2731ea502b634488fa80db086c1b940618442338a00ac06d015a01d403880610a72005432e87010f3e02b400a806112dd02b600a9997058e005496d806125ed01ee06b919c80c306f400a806d1c060ffc2de85bf0b86018403d807300a2014ca4f80ad1b1e56846ca8a45149a361c0f795e50ace2992089c5c9149902b603d811300da01eca4f804f009a35640cb8d2280f7005488e806180c201ec11c859f015a380c23f8cff00f60184036949f0cba1994037805300ea130411a86dc8227007c00e806d0b7a44ec508860b140101ee0308e03009e013416384751a32362a030c113050e018416382f10cba199436e85a908a23c9c38487170b7e170c0a4807a85e31144701847f12c633fa089c113050f0b1c2628e02815b00547174061802a161c70180390e12199432e85bf0b8616b42d999b91b120a1c4a384b905e215dc3db833b2c4e0184a848d4f015a1b7491888d72b561704961888712f2147219dc0150b660a1c4a38665207602b4abb42f1802a16cc96d82870b5a66e438486650e2a1c5c32e82f10b0a142c0a1958b1b460dec056833504661b72178c0150b664b6c2d699b90e121c542c2850b03124acc0c742c7802a38c2056c06d0b4d00560368015015a620400a8239b33601b4a4f805300a2013c2df8e2b1ab6523c5138e10846b01442de85c32922385a056c01500a6013c03687090e2a08d4c17986f015908d60368015293e014c02780750b7a16642cd942d333608d44f69291335256cc52b4235b33601b4a4f8053009e16f42df8a2d14aa2984c0a9290802b005471a411380da16f42df85a70c7d005611a8239002a05fc0c083e132aa53e4af68dd0802b08d411c80150226060c0bc95ed1bc252d46d48ce705be4dc47bc4113802a08d4caa9971047257b433695ed0b8616fc1f388d70b8265546999971337210ec68a806d0cca05ec089886529822f04abb9749004a58146ee95ab17860bc4ad04015846a08e4af68e070e1208d433283db0f6e08e42d495ed337210ec68a8015058e297c0c242c78cca57b42de85c3292205ec19d9577135e52ac6cd82c71b2d08e611a806d0cca1c5c32e823902fe0f84caa83371a660f7c33786db178238e2337c71700da1c242de85bf0c7e26bc1ae42398cba1c043d08ccb046a005411c866f030605e440894b51b52339c17682df018e3de2408c015046a332c11c866f02f2060c408806d0e2e0cd44aa850d2b96053c27b8083024200940628d4492ab53e46d08717066a351c6a88aa28cdf2044caa99710cdd245e012974882271c5438b811290cb37b46ca8ddf1b5a34fc6b68a4b1a6208849fb481180da199438b85bd0b7e37a431f95a32e3220446d48183066a2a8c6a348118e2e655419b8d33172d08e66658235002a08e470386650cba1b6c19d837929690cee71c806d1c060ffc38b85bd0b7e4e9c19d8db71775) (ReplayFast.packedGroup 6 0x1ac41f58c7713f61cec63983852d8608241508627265653cc98f967518ea55dc9168b3d183e14a4279862f076a2b5c05f8f031e4e03846fe491f87d631dc1e296c90d3e247c39d8c73054231d44f880ad167a587456b491f87d631dc34f83c505f649bc68988ff18ea476ca9c8ad72c3a1a5c59e98f928b6317a36ec4e107d631dc1e296c913ea27e435287410dba31c49378d131206240463a88b51172229c1508c730e461844bc192872ef262943af821901be0dac6ed46dd87d631dc18988450dba317a422c3eb18ee1d0435282fb02ba4e841da83b323ba31d456b8b3d0f160f3c48f43ebad92513c59e87cb07a21adc60f8c6f07d616dcbd8839718bd1b7660f8b97078a342c48188ff117226cc63a937f30860a846368c711c8e31ca1f5d7cf18e20f4462987cb289e0ce4939866b167a31bc60f8745082e0fac0ac91af17c61e2435443eb983e513c59e80bf07a249cc6378b972f9e31c4422926317c6091c1e082fb23d24e04091884907d622d41c286dd18e5211660f944f167a1f2c33581ad108a4e445f14845848e0f0490588452701343e3a58a4a9a174aa460f4d0787660f0c99a4cf18cfa5daa37dc2ef2e320fb4acc82508a7b1a9c2db845f0f121a241218f4b24ae1bec476853d1ac933be34e956499d715bc1e896e086731ff43a983d10f96604c18083792c4e0ce2671c3c519970ed493489b311da23fc8ec4cb58ac6372a33ad3e50ce92c8617392b5079e5cac108983c92ff368c79386e0917716d430a88ba92f30beca2d49238c2a54ea467c5270a5247e2432c3792bd520061f08e828f2f1c9c1da966105f65e8238bc6890f2d11ce03c874b071e50bc3bb852925a9055e2a988cf10020bcc17a852108e6166c25c93711b4646c4093815702f229aa239c553100214842b588cf06e21e4c2af85b119de11ccc2f868710ca1c5c59045218a4214947934801900212ec25c91b107d9200640088eb0ad6233c2a983710f26157c2d88cef0e2e33c2400c5530b4a1484400971929ca0fb405991b09003154c1b8852110ca16947a693910ad61444467855f214a1b8c3038a45121a25e44bf890d12461a1c40049798d0e1e7447692ad23fe2fbc4bc8cb492ff1ceca3f48cf90220b9c1c083831b464ad437286e3278611cc2d842c19e9a0b022a9c5532f9e63f42cc80188aa70dc42a980190b32233cb0b90eb23c9233e1b885530032233c2cc90a121d61e4c6658ce304c233ac53585bd0292589cb96834506a60d5cb6b8535030a0fb422a827f1d6a1cdc5078d2112fd33aeadd80c322f60612671c74705ee0fa4668c34507d9332e1e794350b7a1c4ca559627030926f690e9026919f16641bc82dd11d6339c2d3972d02f24d6453545538ad60dc42a989bd0b3612ec25c91b110ca20442af8ce302b20f9c66883ed079249241778ccb119e33c2671c81126e229acb1383ed030a35ac5864ccb8f261a1c6758b20937b154c2b585850b612196475837d1e4d1b9617392b5079e08447e0455386e216942a990eb0b321b94b0b84c28dcb16942a9859910ca1d1c0a4972d0a6a00943728e0e90cb589c295925314d51b9617797490309154e40882e72c761b8a296c3e732fe0fb2295c6e32c760fb2261cce30e8d0dc637280190a5614b41c28d070b3263f429185a50b0e157c2b58a7706e231ac261874d0a5a14ac291859900f20c0447591ed137a05e466543718eb6219434f9089233244bc06e813d0366201441e837106ea1c9c114855290cb02546328be918ae21945a04d0785ca650a67fc72518f51b9636c86270b961b6431386e50b4a12ec25c83910ef91b96295852d0dc933ce0ac93fa993352cc4f5946293571c141ae46d98db214b429585a51e4e4c44372497982ba0e72458c253116205ecbfa46d9af9e11cc1c285cb19a24eda239c59b003215ac2b7855f08e61b6438b8cef0b091c5e2af897906f20b74aa783bf0e2e1a1c58b8beb23ae2b7a4bcc59b0ade25e417798072e3253941f6817b29820d147cd4979921a2914491897917de057467949798e76291c64c4923a9a22faa36cc91b18d6318c49186a50d0e4f72239d3090db226ac53b95352ae61a1c2398a4512f2652440d4cfb8d5646f2678c687164133be9c883c90cd617d47a692950e6e0bd43194b2190022c8465a83c5162d32d65d7933b16a52c86590954717fd20064008bfa97570f0c58b480199762eac9918b4e8c671a3431986da8db3200436c90a6993347bc5e74a45aaa22acc1da8a9e923f247c17049ab9356161248fca45268e4b9a38bcbef23ae2b8a36cc38f1f7a14dc798908c887710ec25d84b90db25582261cbef1746486462e40198986247c00c856b0ade32d461784a508b61fecacb8717193232bc4948cb88033247c2618cef0ad61a1c2af9263289e2fe45a683c100322ea41e882dc99df513c931867b0ad6157c1e882dd12f32f8459d933b1729247e261891f12f215bc646497992f215bc2af926317da50246134979912e4b64449856f0cfa498ca278bed184e2d143508978923f247c26192630ff60f4416e890d19de33c41da94d099e32e7c9ba8b9299df45e45f5491f89861c5e1e89456898715bc2b584c318d2130c2b58c65123e130c2b5855f0e2e33bc48d985111da46ccc18993d078a2fea677cbe128ea48145ca88e316751c5e48f84c30ad6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72488696a7140311dc87d4769806a00cc7b181771ce914061988fbf221606b4a03944d013e261c37f96a9220613cc02391a52602500475b44f3887a10c421b910721fe43ec1a0c4f327990cc68858b21220e06b462990030662163c88196a91df6066c66890f886632c848838b9709f6140427f90ff18be3d8c01a83410866012c37f833126010d0606a80cf1cea530477d4331972e13ec629900316f6374c19890ed1d6e08a478b910d13ba049c5004331972e140427d84ff1ba60d141a4834121f2432c0cd8217043a3bec84d910d0ed20cc4041938898bf374c62f4c5396422e5c27f90ff0a0213ec2708dd3032a43e41a28c1f18a63d8c62fcb252b15314e88384330096314c0d894c498a7441c21995fe983f0d4c75b4b9796f606b4b13812b010e2e5c8818c1f2d525304992968e983f2c848838b9722062f8cb138b7b0256051c8768f63006a1bfc2fd8efb019e066c87c83531d6e580c18d90f497c710e421990fb21fe0fc4a614b9796f604ac03f8b9721f206540cd900327123bea5cbcb21220e10f42c78b7b0256051cb1386ff06a6432c75b804901ba547c7b14b7b8212400c0c98efb035a04040128b21018a032407384d9289e160c2c28b698ad616ca590d10b2c32581427b9003004a064c77d94c1018a032473a80e7289e440c2c1859913e711ec88449878196031237fcdd3027e04f40988137220e43b47df8f630202589c1a583410dfe13c438d490b847a3c6236cd44928725124757463d8efa4924639446984820b3c77b43039206240445c88a70d86261c3af40178a46005c2e541b78722049c7a740179216005c31d863d0a4606dc181843b0b650c0e31e80170c7606dc234830308ba189caa5855f0db2325453b9309164e27cc2a1815d17d927ce44a89050d9921ee34395730f391b3664a929f190d11a631d862710f64d14b5e43038c76005c31e81b7002e189c29183030b661b642b78c688607005c291843a802f18ec31e85230cce013c0268023003a01bc0388303133a11a459085a30b361b346d38a19002e0e9e2b289f2802f1dd457983a7002d2c8629181bd0b66157caa5899d1442013c3a580530a1613243138b21077e27cc9af8895120a2cf694f8a069643148c027874b00a6142c38c8cbe95af013c7cd47b78d761eda55ac6b92475282622a98cd011527ee1da83b7150d27e6782906312eb064c805491f99da16ca446c0bf1561217e30886091811211681b8ef1032e3ee23fec9cd240119467fa8af88bc317845bd83b9076a2ad22f0cbfd15de0ecc5d645298f06571213ac6890e2e5b6c13a43eb80f217d49c843cd87ce0fb41df931c8607013c9994253a8ea49ecb08946281c3094c63b80e117c60ea4181865115ad0c0e63a83cd06062e5a1e6c0e117c6094c63b83cd246e19ac3fe8640860703845f185e102d6317c1dc83eb167a0904b6491e111ea37bc504425387d62cf41e386ad01c22f8c4fd8529242e0a8462f8c730e7649b4481825315ae0c0c63693b50abe470a181c3eb167a09040708be313f6485c62f96c90b6a275a129c529054231cc0708be307d62cf41e382530d2e0c0c6368b6925de31c2181c30307e514a60708be313f614a42af8fb28a5314a46388c7501c22f8c95397eb02b2223462f465181c24fb45f1452981c22f8c29497eb0ae114a629481590bc303849538be28a5327ec0708be3216a317c2948b970bc223fc94592f725c917861f58b3d078e27eca1b85e118e514a64fd80e117c642d462f8c7525ee0fac59e83c701c22f8c32888ed28524fb456b446f893221d4ca643eb81c2477c5f140e18a5231c40708b972d920fac63b83c5327a240c47f92f90f8a2114303885f15ae5b1467a8c6d03a616d430a860918e631bc15094ef18ea2cf439293e7312611bc2e7485f908a181c1f58c77078a14a4638869f015a31d41508c730e76184430a8c6f18da53bc9da937f167a157c8e18c5e908b0fac63b83c501c22e5c2948c71327a240c97c869f10be2b5c0568c7505422114639485fad925b1467a8c6d03a65c0c2e68c750e4247aa422c0e1172e169c1bc83eb18ee14a463883c52b22240c45c89010e760c04b648fe310be0b2463696c5276a2b5c4f38b3d02fe650a3fec78d07a20de43fe8ca10dbb589c2d346a59dda33d2294c5292f9e31da294c9fb01c22e5c29485e1871e01e438794751fde0df431d8f270d3114a629480e1172e5b24639871f0e7633d40e985e1167a0f0c8ea948915ae240c47f96c525f21f1463685cf27ce16d423798928bc303845cb85290b4e0de41808c730e761c7c1e7942115ae0f1405683b70e2e1a94479970d18dd14a663a80e12ae22e5a070c3eb18ee0bec3c483c501c2314c3a1852918e21a7c48f926f1a2631bc4808c75054231cc39192de8a530fac63b80e118a61d0c1e282fb062617842948c748bc30fac63b80e118a61d0c36e8c6f0bc227e456b46dd908a610c62f45e1b0aa157c17783eb0d1e31dc18996c90d622c841049717167a1784c21849f0d5a091c60f40e187d631dc18996c90dba31bc48f8c710d6203844ba8c750d1e2c841048b3d0d5a091c4fc8ad705de6154b8b85e10abe15b424f8c1f815648bc62f49f987d61a3c5908b3d18ee27d61d98e6292eb03841f58c77078a0bec18985299de60ed44ba40e18dba31bc48f8c7130be) (ReplayFast.packedGroup 6 0x1d41b940ff80a23bd40278ebd00e201bc039807501fe3a8c0ed93fd01b602241968eef06e74bac1308e3e865b007486441db8626013c75e80ff1d46045c3f5885d0fba1f9c01a8131035a014c79080511dea008c2fd90c31e6e076c777832d0f9a538c78d84f300a23bd410c808900da3bf40298f21004201cc0f7949104c2390c36c80772d721dcc797432d80a63c84011842f1211076e189804f1d7a03fc75181170fd6204c01a813100a63c840288ef500e201cc2fd82170386632c0ed89d32586390c2e28f29085e5a1c78d40ff8626013c75e813100da3bf40298f2100a23bd40118075065a3bbc07f81371c8609cc24b842f08123c6a09bc04f035a174207fc1ad27fa05dc56b406d809e3af403687ed01fe04dc75140ff809e3af407f817d02ee1fcc77540ff9c8600cc03680531e42008c07f83730ff210d42178f371e36538caa18eef0b8a1f3a3fcc7ed00a2013c77a821b1d7a04cc2fd960281ff1fb4036804f1d7a04cc0b88ed301fe04943fc8841244627ca3f6ca010fda3a8a500c3132f3527ce0cf808907be3c523f9c1911da51fb618d8f0480db013c75e80531e42139479784e130de1fb40368313009e0d9c02880230eb61d341b0979b0e0a3a8c3bb831d0fe63bbc484d4e31e3501b63f6804f1d7a014c79084e51e5e1384794986f00a63c84218804f00a20d9c1ad8ebd1dea086c09985fb0eb61d340368361107e0c0448489f325851fce794804f00a20d9c1ad8ebd00a63c8477a821b026617ec01c87f300da20fcb2889f393a613bc1ef8eea8fe700e40298f211e5210c40278ebd06ce01441b08ef5043604cc00e80230bf63c1418c8eef24863d44a2484ef04fe390a3f6c04f1d7a014c79084e51e5e3cd403788ae8f9f014477a8217009e3af409987cf1d465e6c1898e1d2bed1f3e18e81378fe665aa03bc215026e086477e808908a603cc03b41378866086c2fd83731dd604dc01987cd10b62ae496187eb2d361f4ca238eef00120c4c11b80af04c22c140fa8f1b09e7171420244bf843640b21ccc31f022d0d8e21e81410f9d0cc64bd818481130d8c198904d01123efc1cc900328aa067c07190f922164d04279817f097e1da69b883d32cee160225fc331209a13cc0be8e7502fe12fc88444f386624134044839928aa3efc801819f21f20f7487680ff1ec613cc73a95bb21ea0ae418d8eb72a1913ce7b18331209a02241cc8fbf2006067c87c83dd21da03fc87a831b036a54347b18331209a02241cc94551f7e400c0cf90f907ba43b487a8cb70fd61f74071804d042a3adc78b822900ba022c15c910d04c257cc31187de87330cc482681731cea13cc8848399097f11ec8814399866241341b183992c42441a1ccc331209a02247df81711ec604bc1cc84bf21fe04643f287f129cd0e661988399209912fe25f84f386624c5225fc331209a13cc8848331209a0d8c23d910301e2111425f45f7829e589c080958b246a13c459245f38be653ea213c4491e7617dc2134501819a580a1ccc0891f7e03fc07c8501200502261cc910301e22c847b18145011205cc0ba8e7522121da42258a008ed343d4027808b23620854876845786364a6a044c39922062c847b18089027604e488390ed08a21da2044cb211ec6400c07d839922060514027845721da4c64886876908a202223b4c399220603c402791b08113441c2208f630112112c22290fb21fe04643f287eb10c2217420285c52f3e1da427088830c160fba3b4c12b00560de40f84457a0060e6488184570fda21043b4845108a6441cb55910c8ed30e6488180f1028a013c1b1808b0ed24d3427b910a8ed305140278399220603c4045900308ae1fb44208b211ec6441c03096ab213608dc886445796423d8c6a690f487330e645908f63035a229487690f513e6400c6a687ed10822f8a1cccb2113e605147b190f50b4e0f941a4900321f206e460f84d9009e46c421690cb0092127c01a8dd322160684b02965712ee3bec883813b08ae426c18f82172ef60e643f588190ed24b0a22bc457004e031222bca7d1c4a176422b4c1fa00643e409580250342031477d4be382722f8a4f9c1731cea05d44f94be386ce0c6c1f28c1f06d92e5e14194e528224c4a590cb2121da374c0808145172e46b491a817d130605fc1a98e75220e432c75b8049079e06e45f180c71df52f8e88480cd08f6440c6298be32215314e0a080332c060c4cac54b9787ca2c860808145068a0d2491a98132b15280623f90fa930f20141b48ca68ed3530427746ff84524f121b1c1bd06c514060b88f6289e705cc73a4363a09a0cc60d68331289a501cb54910306c64424280847b1ce90d8e0d68331289a0d8c0bd8e7486c70cc47df81ad289a501c88581791ec6469487a854b06c61da4b54910309e6027c4c380470dfe280488686e316424c0496185870fd6045c189831f21362e5ca1f960f1c492e5e258826e94030cc40d6944d02f228047b14b7ba9c600bcb534a0186c606b41989407289a3efcb549103013e261c37f94df0fce200c0d985870b1e441c0aa87732f6a2802590c21d0686432a280c331035a5304a034363835a0cc4a2687690a0243b40d68331289a501c3b48fbf22165aa488184f3013e261c02680470dfe5304a138e75221205e42a58f631a2243d465b87eb06c64b0c84d8eb70452)) (q (ReplayFast.packedGroup 6 0x13c039953e8077618401d861113a900ee1df8051009a00ea089c4ab2335010e089848d008609a44f483c7177624fa021c113008609a63a988b2808712344f48113004601d48b080431eee1804204915680871034189811322c2014c8ad8431009a01b4069805121ae013c7ea8491091a1afc038806f008601cc03a8035025e045c8b687eb10c6430c961819d096e45bc10c8217202a159ca228687011245a4c738b170d9e152c13489c11469103608991610922123420694c92f363ddc029915b009e3f54218804d00da034c8b686bf0bb621e40ce84b7202a159ca2291690a9628e4968897c8bb7013c7ea87e929bd103601180751f5642cc2ed840d22ad176e02890d7042e014c8ad804d00da013c7ea85db1eee180623a847722d2060c74345db8862034c8274491891a044c4f28051009e471437e870506c912360898053009a013c03683d5034664047ec43d5a2c2123c8ad42c1809a01b4029805121ba123c870411382260f444f4804d00da014405f829b12ce0f7c35a82c08537013402993bf00da013c90a8197091e3f62134ca4124e24b243d6873920b1044e2ed826913861a3ca3592091f5601d4011840d003e01c4090804d00da014c0288043009e044c069848f1efe3f6486e9173217204bc07c8437042e1f4a089c9f3004601d42068fab22ee42ec0299185009a01b4028807300ea19148cd8931022509a62ed804d00da0efc039807513864aa448188ff116a1d8413488370536296c4f9864511ba299214dc7c525f20efc0398075121e0a6c4f9864485371f143558785009a01b40298051286218045018a4d0b6a4cb43408a29091a4614870849123760a6c4a8970907aa24aa246c04d00da014c0288043009e034c247848d1fb243748dd81330536528a487c71f116a1e14026806d00a6014403980750bca191446e890f12624614246894d12c2566a4a6c04d00da0b8405f894c92c3014c028802100e61a1c0f78ad92eea099c4d24931891e17ac870490f921e526a46ec60b11ba243e247919a906f176c3b083bf255223fc3e2807100de008c03980751502295c9f3855f121e1a442068e3f1d1509a61df92a911fe1f1448088a712064be4355804d00da014c028883712c22a0452b932d133a298c30086b10c0e5c641ed9703126209a4044499d80e601d42f286452581258639d89610e3e2674a90496180a6014452d90850b76181c3008a648ec30134036868d0ec24ad405f89608ec31a34a64804d00da1d8495a80bf12a11d8634685db009a01b43b092b5017e2572487c5db13a24ad44ae47618ec2243c4e8c04d017e01b24cec6072581243e1df868d0d564ad448780ad079224f23b0c3bf2552240445387610c0e4cfa41bd127091e448a3b0c2e10e3e1d04026806d0ec220dcae083670a2202fc028804f15ae25122edc053009a176cc5e89c28bb7176cab58a188bb7014ca7983bf167a24143e388ff0f8a1e9c2ed80170b0a005c2b5802300ea102402994f3133a181c3718e8b00de007417780b4933b281c4e1883713d9176e3d38a830f4e1e4c58293e70b06008c03a899d081214442ed80e123a62742495d53312552eee028804d3009210e00f801d10852c86248971c960b15c40e24ad7a8fa1d6438c99989507157c0e24a75845214ca507c3c5255128061da965e93e7014c02886b12d7d274e35098a89307062cc31818e9213462c1a989c890bb1cecaab9590860f01e4183871a902750ac9fa93970716472a3fcc6ad29011fcea0b83c110e2476c92f47ed888219923e7c6a108b6129424c446f8d5602fc23747738ace4df447a88ed11ee21d48d987c727d51d5625e89648a7f224c4818edd0a7d1bee35d83d32fe51b661ab89832c4d1b4e06a80cf1cfe56ec78146c5827a169606d931a840741949f9820289e7089411486c4892f3f4c0ce8f1287eb555483643efa0da3b7c80a43998cea2a0c062437f8af20b121b9ca0f09e25cb2196c65106fd0966303851132190836b8c957708a660e40dc86fa826f1d64969821123521ae4106825908421d54901812928e501de2eb83f5177501b678280771dd604dc0b9806d1dfa013c1ee8f90826f01dc7758e43065a05fc799813708fe3c6a196cea3026e013c75e80511dea390c1b980771dd601b477e832d06260e6413683e101110cb60278ebd00a23bd41b98eef065a3eaa1ccc0531e423c6c217804f1d7a04bc721806d022e1f943f587ef10c21f7442e888b0db2553479784e50a360fbca95840486e709cc975432d9e36013c75e812f01f2014c79081318b8a03fe762811880ef014c79080511dea06b407f81311c865e6c751818f026e3c6c196821d04323cdc04484771e5201dcaca85a51e5d0cb60298f211e3610bc02786d31d79076e0bc8f32826303fc0988eef00e600840f680511dea013c75e827f0112086406d81db065a3a8a0edc04f1d7a014c79081371e3610bc8274137804601d42044131809e3af409880531e42014477a807100e600dc10b81371e36076c1b98ea325d60e6413087eb14ea274c7944373809e3af4196c1770fe5076e0288ef501fe013c75e8e4304e64bacbcd8ea2826f014477a8217006e013c75e813100a63c842fd842f026e390c9fe82730f9a4bac23f8ab91d463cccae781791da504de0ed81371d45076e0288ef5009e3af4038806f00e6) (q (ReplayFast.packedGroup 6 0x31ac1e2947b03ea0384397886518ca4714398825315aa55c4481887504a20f3c59d94171839094617783e507d2060412848658e5e0a840898c6b18ce07d407098311206219445c892318c1219639781f5022631ac07084b10d3e157c48188fb27191e4e33c886484a71cbc150811318d6319c0fa80e10f26319434f88b1120622e4a9d98a704a60b3c59d48b183ca60745f048658c2a1cec1808a5130611f2613083130766075c3e4479384c21cbc1508c67022631ac39d81e517c24714ab88731172a318417d83b303ae52e48568b3b2a8a61ea089c72f24120a8463381f501c20f44be7927318ca18fcaf18c1d097a044a397c57103eb07945f0856f03ea005c63541f598d207d463383710b3a63f20fac72f0abe1afc0fa81bd003107d628882c52ace24ac63141e583ca07d41f9c56f24fd07d60f2886507e631841508c6725da477c59d879303ea31941e3952483eb07943c9886507e631841d48b9501120bcc17781f515aa075c2c090c08f27079443283f318c216d497682a118ce1cec8ef8b3b05921e4c63291c530361c144588ad50d060f1c8df88fb88b630723c9d1df16760b3c3c94865a5e207969f68c6923be2cec56a824111a2319c48d81e518ca1a8c1678843172a0ee4b6e941f04ea5594630860703a6318c9c892a724b21d5c331825d04b6058c2fe85df07e200c2421d1df00f21e449c892a707920fac1be825b11f621920f2cc6915aa2344633891b23be1e4442183b9172a01e495383c907d60df447d81e490871c5c47691b323be2cecbe7938f18d51e4e9f68ad48eab1d4cc0943c381c21e4c35f85710ea9094e303861129de318a00bc017079e31a4c8b8b95076a0f1489c401798d22cec1e186ad04a6210c5ca8a6925b2241ca1b948118ce005c628484398d22cec12991d524262b52129c3c318ca19ecbed91d5172a2b541bc96c530ce31840de82c92a4a319c4218252925f31a4497926911da4bdca38492f98d2338c5ca83b715aa24bc47f87c518d25b149fc8c60925f0edc56a995725922cecb0e8c62925715dc9f0490f8822541246ec4ff0b05234646e8ab714ee0514468838507924fb40dc91df07ca4c1481748dd94ee2adc1c283c906120eaccce88b70d021df2467c1490c890c1e08297a68037006c1834137803604da463c01b141106de00d81b68ffb006c3fe43eb80360faa21dc01b0875055e00d8156916f006c4674473803611ca319c01b0c650e3600d838c8a43006c290401980360062459c01b12fd154e00d855286e3006c1b845a9803616a243cc01b2631218e00d95f08c5b006c316462f803618ba425c01b12d1210e00d88b6862f006c18b4837803646c23b0c01b15f5131600d84c4858f006c163469980361a620dfc01b037d1a0600d89cc8c93006c5194239803608e2323c01b3355152600d85488c8b006c74f4601803619222fac01b25ad176e00d92d48af7006c965431180360c422acc01b242d137600d8cdc8983006c90144bf8036283225bc01b23e9125600d85f48923006c2ac448f80363b0a246c01b09b911a600d91328823006c6d1440d80365852146c01b05190f2e00d90b4875f006c85843a7803642521c8c01b075d0b9600d907a8583006c838429d80360b92045c01b1eb901ce00d8f5680df006c552406d80363c9a018c01b0061014e00d808a80a3006c1c8404f8b161624770404d8cfe11a2021d55f2c2500ee0d18f9c803b3e3c0cb8ec0803700ec029801b00da00741608a72803b006c029801d037a01cc028804d009e01bc5dd82bd1b5626d416f8159078a24bc46392d9120e010a037c3cf00a5010e03990f100dd006e00d86bf008501d634f8fac80db477c029c01d037a0a7403987a7009a013c03685851386274402983bf078a36ac0b5893c80a7270c00d805313a2116c03986ab00de127cbf1890310ea125420b89f312a101b600e81bd00d901be14e806f128a27444e2406f803601bc03a84c105830f3c5dd403b803a06f401d429d809e0a74026801d037a462a14ec29d037a007214ec01d00360134027859b0ae600ec50c83a713450a6e8fe87a8838b3b5c0ce8fea80e72884be7805280db0134027918a80a7006c021c06f00ea1302011c3d12d1900862bd91a2803f04cc25f401d9b1a006e021806d003606f400f801d0042008c14d97f88037010c00d806d00a6292453c81c504de210c4da80730ada4e4c51f407394f201340278a7319c63e6c4c9817f0b4d014e029801f003a0084011804d317a5fe2036c01b009a013c03981c500da462c52f8f9a80db006c039829d038a01340368051009e05d40bf81811f224f041ee83df1d6e4eb40448fcb0582013403680d300a2272c49f84b5052a521473742c1817e12ac4a4429d838a0134027829d02ea0f3c7c8429d809a013c8c58e831f360f2c4214073837a0a6c4e140719096240a01dc07100de007c2b798b130aa549a00dc0430076276c026806d30c22754028804f00e601d4a27953f07a224fc32389df0c22006a01dc0430076014c026806d07a20f5201dc3bf00760084027841106123a8201dd86100a601340398075289e10343ad8647007625644a8861100da463c8cd848f127d00ee039986100ea10343ad8647009a123401d806d053a0b02246c3c113691036a279861009e01cc206953f12b910361e089b730c2) (ReplayFast.packedGroup 6 0x195c3278ba305f61ca42e28a1f143608042b283b5050a23d447992f91066173c1928321080204e410280fd01f61512102c7c12ba9080629d8204838f2e8c2e2853b06e2071c341845d1436287c26984d117460bec11f87290b8a16d43c3853b23fe4a4c1028565076a39943ce83a111e605844198dcf064a08a409c81190fca205c3de87d50bd20a7c10041c797460bec39485b50f0e0eac0e3880a87572e8c2e2853b06e323b410282858aca0ed443d41c78e7208fc2e285b50f0e14ec22e86832526179c0e38205840a32520e3c6830f0e16d422e92930d362e8c95682fb047e181c39485c50aca0ed443d8545128623d4479815f02c24be441985cf064a0c8450f8c89080204e408c85ff0fca07dc0e387bc83e7171440d8ba30b8a14ec97682850ac215c457181d7192a0ee485481f32a1e0564ada428595c64bb45d18c9507722e8c0eb81bd0b0e08fc2e28565128634a450f8403050a0dc4649861502ae323a142d0a920ba4ca4aba90ef0d8a444211fc23f0cf22e8c39485c50a7608141428c9487530624ac58774850b1594c2888f511725dac614423f9746323c1d48c950aca3dc4571823f076a2fbc96e96f0847f15947b88ae305de1a4434187290b6a1e1c3ce88f511da4be4b8181d3050a621411f8b47301a30a21d4c5c50a76081602686971035074610281d0809f013c791858d1dc50c0e220947884c7161c34f845d0ac21f2429f404d87e601320f2ca4f0c2a19e42da869f3062126c23e952f120610e40a092f91172275c28c85cd0d86388c27988870966098c49295ee809b1a5c15092ed0752038402686790b6a079434f87850ac212c422e853f117e21ac45c8487314e54ec132861515bd01360f283a9009a1a5c15092ed01c21a7c2b084b108ba14fc9c688b918fa2b64c538d2f059e05641d68b3e809b4bb41d4869f0542161cc6286a9316231f472c8ad90e761c843d48903128a34e40de856f0cb61bf438287a306064f7c1df95b1009a2cfa1d4c3a9250625121d4d2ed03ca1a5c15085870ac225348e292090e0a4f7c1d48c7d16862b7c2da86830d5a09044eb889312064d7c3788a6c8753471438293df24124bb40f2845d0b0e158434b873b07522a3456c86ad14da16d43418d2f1206056466f89d68753471438292092ae2606c0f285870d2e0ea443983bf28060eac0f9817b0b023a748a88273218121ce976873b08ba161c2b08873243d25366458add0e76477c345845d1c0a2d043d4929711fe1bd4455d28b27051c8639187211731059e12e816725451b7ec1083c5274518c631886de8eeb5d5c3ba45618ac20382434c60b0c22301a05ec0bd3165180607886008e671bf4b334697b10e1a5a397c34311d11a5e9f681f4841b3d245cf41f583ea1cbc434820d0d7e1a5c0898bef14ba0a84c57937f0e3a324c64086150e662d1cc4281d3186e30a435088a08e671ccc61448698e5e07d45d18bef0542324c1068697128a0bec3c3845d096215844558c8110d22d1c35187c9326d21a62b084b108ba19f416f94610156121c43492ad312d22ae33e86150e622d1c16f988528c2074c05588aa92935d4c0c5472fb0aa27dc35480e1041a1a5c2b681130f0e1174129872f173e0bec3d092090dfa31f49068b430d46091c94799368e5f08344fb86a901c215b408982530d2e03842b681130f42482437e920d0e5e2cfc5cc82fb184205743f9472f8c2a1cba398c6a3048e22ea397c7a10dfa483407084b10ada044c35f878b097a05748cd901d0c7e05d49ce86b720fe1d849ec425397d61ed45ef920926f22f9458f8bcf282e25acbb241f5854207d45f582530d52044c395d39301c11aa634b98ae84a71a5c10681f50ada297437e87030e561cc4c57894518fa2fac2588679173e1a7c3d382fb078a4aac624890311fe181c30488b923b61b2416482530d52156c0ac9381047e0a14144833d02e6218c5a1987519091aa633494ed067a17fc6424253a4be635cc4d41f5841a1a5c3ad81f514ba1cc412989453062240c43a88b92a7656c4b0e993f167d094e10686150d2e094c4a241f58d2e07d44a2872f041907d6106869f0d2e2514c77890303ea044c48186a912922f92354c20d0d3e1a5c9da855f0d5225124a4c8ff23b608343ad8b992b620becb0e9898841b1a5c1068945b15e038220dc7030dfa106c282493fa2be51bc835493da44e27ac14546fb85f61fca128c1450ec20cc2106c6fb0b0e55c4c21981b24120944335820c84a309441e782ef0b0e642405995bb030205ec1f68345106e24c43598a6a926355dc229971886f70dec0f388e8925f1d6459246fb8df6615c08946fb8df64fb45f446fb8d2e4e4cc4b8c8f112e1bec96c9887168225e45ce4105820a0482495d8bb0b65246e2a985b291f73ca465988c1273a47c2459c37930260d6c3ac962691630f140564811906e2042425c1b50819010602086b11096020445940418d6212e4020486594aa044a3e4c5610d531174258938c84eb0edc121827487871bdc8dd4113822631a400b8c6b0d525f3c1e18c648d53005c63581e517c21e24a2797cf2b2e1fec59d8c65183a318c3548c50802f044c0f28be1002e24ba089c11303ca2f8415093b53036319c6308c650c2a62445ca98550f922b52397c61504a73e4cc1841f5917254ea089c1e517c21cbc1508c670226)))) (q (q (ReplayFast.packedGroup 6 0x3a0406680d901ae3c148a490f50b460eaa042c0db010a025c8a1408580220514a6096571e0a00b40698084812f03a489f801101c644540ea80db030205f48058f7301f6452c8a7809721ea05040a280ff08ea17148a49593074e42b4be4941a81d30044071911503aa036c0c0817d20163dcc07d914b012e43d4b5287ef1116032c0a28df501d245244ad80d32d3a3c148a9844f29fd03a62d18b0d309d025e7b9805500c62a4478280972c61036e8a5801101ee3a040be81d520163dcc07d80e3222a050406d9143009610cc3e9822504420fe487a90ad227e04c4ac940db83aa402c07d801101d2038c88a8141028a530406d85fb0fa608541148f1922a503de0719115229605040088145046e450c27f80db2cae589c01680f71ee6530c8a48477227e171c1fc87d284cb0994b13423781c644548a58141086600cc025829325861fac0ea900b00220514a658f732c4e05fc27082368527038c88a8011028a089411483f921ea454c23e83a7229108de8a7914b0866012c0558033222a0504739923f08fe51e43ed895b227e5f24ae680f10ba60e4411b881883ab038c88a8011028a6674b0c817109fe452c7b99143006a012c21981731d0259c40ba8f05229e033414980f1064e408c4fe847f2f924c840ea913e864f0854114805308a6454a149d14f027711ec8a440e380220f7489c80e31e0a04ec0d0900a84e30f8487a413b81c63c140088df512ee0514afe999d2c3205c40ba817309fe0d248a58f73229e450c869813b08663a040668e490dfa37d41f08381052602244dc826108fe0c9c2ec913e81c7004407191ad004a58c2071c01109ee13fc8a5914307c20f7421980e302fe06047b98e490276108a071c01104e213dc8a584ff228610cc1ee84e12ce2402c07193411bea25dc37e81452bfa1014aff8f7302020ca223ec477227d108e0448e8101ae00440718df512ee01e40639631172e009c8e483490526434a202c55b12b64dc43db858084e306f4008d06304e210148a5858b229e161c00884230a9624e41e8857e88470044b1390632016064cbec8f04880b586420299912fb11016b0c89f884e3418c0088423080a450c0088271279a3c94a60913f229211dc7404271880a450c23e914b01b6418c008838b0bf6589c138447d880a450c00881492c5600b40954405a0c637d4025847d0292586480584931ee600d4202911503260654b0295fd1e0a44e4015802502160d5c38d8d4b01121b1441a8435264229f48a9440588fa5864805840520c5124e008962688fb0044b13914b0866418c0258011071609c4211d7e5201610160ca8345227109c67b9827122950fe688a8221084509c68318035027e4c0488a9063027e06cc4c3811a8023418c1c584e109ee13fc8a59143027e012c21982711ee600d41fc84051d020044a83923e884717348564011a29610cc0259063027e161c9a5842320c6452c9a591151ee604fc0448011044a31e4b5487eb2996402a211d1151ee600d48a5959522a65f241149478880b13dc8a584ff2286418c1c584050b1653048a78f0502f625d2202d14b0866418c09f84e111090fe683183f9068a44e40cd98fe87f3418c138818f030a0d1408483f92272066c78243f98a96640c8ef925307d10e2e06a80cf31fe3a02138c4fb1bea0996497958a81b710f41c58085a9864522008cf050bf6418c88a80891be637d46f780ab033644e40c993d122a2402c08496052296101486994eb04c220641ab80112286595c27f808501b6021c21140db805e0fe459281ec802353ac1388265052a00cc112813d01b610cc23e894f27321f849218513002262e42498b20880b418c0cd835322710ab615688d713d600ac397973680d704d4272913f22a610d401980470bce43d428d8405150a216442a88611b2217942f5861321a617a4035451b808e454c89f84e5026a179c87a8511086a00cc2ff88611102146cbe486170f8603541f090628bff179c87a8435006636442f285eb0c16183c86994790bd354540668f048bcf10d401980d7044e1f343e1947910b62184202860b1b21174e0da83a68b9f00642d645cda22a37d410d82250452434c87a8a6722a5171e02593cd228516aeb478f048a8b453c268c1752015122614085d31f890e2e219843922860fc489f429380920f841ee808910320a4c89c43358716632419a447d809610cc36244638202534a037c23300dd118622885ab1525100ec5a853080ef113c4748077046e175c3a6964488031afc00c43f388a2536a1d6cf751e82067c79e43ab978212f21cbc0a30ab90dc63a58079071e22dc3bc43258d3e630a190c0fd19010a7e3d5952913cd0a161238828847f23d44818973256d08166fb91ba8403144c8ae41f39ca6390c0cb8e6083ab08dc1c841c78c2a075c45041618782117c0ae83970dea1ba437786f70ca903f629d80fd17de013464a81f3047e181c0b08c8f0d224534177878101561b8c5a3849f1852520ca43940a82c303f45f78ba30d061ca40b088f511da21d4956853b009a32542b28c29257212940ac940b075a2d1a0b0c53b009a5b7c64a415f88c2118c3de40fd875608fc07e85c9174607542e3803703e609842e292ad08ba287c1008565076a0a14ada935f11ea057c0b084d110d61efc24084890fb6036405740fd87564ab40e3824b049a) (q (ReplayFast.packedGroup 6 0x86c86b405d837a04641f083df00ba339c7cc91ad02fe295497b8e331942468a02ec2ef05be0a740858011023204ec1f083df0592017404a855f0276562c0ea4095812a084c2b38bcc8427084c88c831b2b163dda109c271042502562b38c1880bb098402e8341042602541388c190cf6244c47a88b913a62f721a0c12f00bb44648b4901502fe06047bb8e871a9a0c6cbef87eb0fba0172154c62f31e50a760de80e083ab0b7c1f083df031a09fc097819c821706f40a28011023204ec1f083df02e24eec084967102e605d42d385fb02160b7c177808b085a075411b829d055204bc7bb91191d0e3c5401a813906360334b018221045242cc8b7833d0c4627aa154cb59198e2ed466288e3180908de8b48293046d0a760a293bb021259c40b981d52afa05d40b98109333a0a740e4943f2eb2135425e85552c3204bc7e6429d82ea4bdc1d7848d0aa20a720eac42d02ea05c4008835d0e320c2c07081d505264bdcabe83af053b12fc25e812f25f63f32149cf87063644b2138c3c1076a2dca0eac1d5046f04bc109d349170907562fd8f772232435c7438f15006a04e410d8500821705140b885a702e659c49dd999d02b2004408c813b02460f841ef930704260d7418596bb03aa2a240a88f770216435c8598e872e2a070c40a41d580220f841ef81ad053a08c411b81d5021629146094237ad5e107c3024231ae2a0f145bb83b917d9084e0088119027603bc0de814502e2169c551930702e659c40ac812307c20f7c0d682c9205e5624216815105ce0844109971515760f1433f8be70e8201d4255999f07722f6a109caa3260e07540858abb18260f1433d8be70e8201d42558ab083ab2a9c54d92c9078a56b20a8cdcd0bf62a247bb9119021642ccb8a8f150272088454380b92c0504ee0a280ef07c20f7ca0192a723be5bac184999d27760d74116902f2fae617c109412f878a0f1c58f411987be0f8409d812f241206f434b9329054204640ba856d0b0205420cecf77223242cc030901482a3409c7c4912f00c2430208cc697025e48243d191e33036004407f822d2fae084440d932902a204641e28bea82a318fc0a895b11f1644c4824909d2535054664181511f1641245ce4151b18e21a41d98af682770514080817f31220482097ce5b025d04c61578f90825f4824c43906082333d6c8308b9f02173d647b540ff8dfa26aa07bc6fd0e0a5f5c1ae40e9a9de2c02071cfc72012067c89a40d987a21902042c2af24a501ae03580e3002301ac0088fc9010a3c14066819d03aa3a02042d67122a2530403580e91bea3a040c680d901ae16748a483ab21e901ae042809701ee256c9a5806b1e0a00447e4819d09a103de035801127a203dc8a18445012e161ca6740f780d6025c2c38085229600447e480e91ee603e4097804708661f4c07b80f1021644fc042914b00223f24272843301d23dcc07c812f110603fc30b983922a5042e225813080d7025c2c38085229601ac216843d2d1e4522035c097010a042c8a1806b22924d2c042914b00223f242729631196653040148e8108fa04642044131842a0fe40a8805282330a3c0088fc901d23dcc07c812f006a011c22791530de643d41f083f9205901ae042914b00223f242c394c12d1e3a04225845300d5042e04b858729823a0444791492c6e11f204bc09700223f240748f7301f204bc08c87e50fe265aa04bc085229600447e480e91ee603e4097804709c213948a181190fd6025caf7810a812f00447e480e91ee603e409781190fde222c042914b09ca450c2708df500d2147c3ad809720c604c488a97c9044a086c22490f521a6489421382310552303a098c2150262454c1138270826305440088fc910f211248a48ae9081a3c14740819d08f6151204bc1ad00223f249e881910332402c89c809727390216037808520c60e2c2c380111f9203a47b9812f006a011c9e881910332402c89c997f011204ec980808520c600447e48191201604c48a49151086210dc8a18341227d04ee10c822521a60d0c88a4085837a01be11b9149027601bc0b98e8108f60212037c13b00de0044149413b80223f24805813b0322418a16dd5bb030904ee805806f00223f240ce8cb31e0901be11b914900223f240748f7301f204bc02382db0276402c0ce819f1e0a44e41ef83dd0572022488a8eb701be1f4c08c929b085a01bc3f5413b85b605cc7408175229e08dc09d42db846e452400893d100223f240748f7320c6037414780f9025e011c08c87eb0fce06644168803227206cc15982b90112434c10c98db096a0b6a1c8ca2702dd0a4e9ce93d080df0c4c0088fc901d23dcc0978035008e4454990806f0112037c11292c32ca210fc89f8b7b22a508de22882932016004411b8fc885275534098d6a901ed03a6074829301d204c48a480f100223f240ac819d033e454478291390b4605fc9a08768826303a40bf914f026211ec7404329804a048204bd3590572025c044432782fe05f4745429382e2402a11bc19d0b5507560b9900a826305f4074410ba79a44fa07bc01127a103a60088fc920c603a40088179229e05dc74093d12d5204ea074c1912015038e1c59062802300448a840db80c6017c28c40978432434a042c175229d004600880e3010a168427b96050056042ca748582810b00446fa80db010a) (ReplayFast.packedGroup 6 0x2b621efc56d2cfa0bec22d82a13086322c35098f90cc2478c381855b02b219dc34b8adf2aa63d2a1ecc2a10d2e2b342b683d5aaa601aa1d5c2a1184a0a8456f920904861a843c482a118fa044c4048895312d097ec2182a10756309434b82a115be0a84ab88b9f0766090c17d845b2876097c08943ab809a0e2e1508bea871312c436341ef839208ac4f5980f03dd0d86682855c86bf0edc035435d876601aa07fc74f0f1a0f648d4821129de39eca3380ff2ece26bcb2b414d82e2053219ac33508210d3612e8030868314e41f7432d832e3bba18bc227043243a2186c58901c10b8e3ac949906bd0b1e35c92c6855f196ca964277a9820af2106c24f0512197c5cb4169b29e427c18f9110829b05e418b40b5841a1a12054c14d2eb5025e7f2908713460664cbf916880fb1594089401b829e0bcc322809700fa0174286806d08aa0044a8b80230a1a03848be814f09ea13b42c092fb0f1e59dc0b4801b2eb5025e03e814f00da1154179864505ea4a2402e850d012e1e2c34785f70db663e435990532389025e0a7806d00ba01f42868455089a0bcc32282f525120bbc0c1857109aa1e3c0bc814f12de545c054820f0aba13d400d812104ee00ac39b96bb254101f600885212c4e01f40bc859914d501f6290962705e6053c32282f5251201b422a844d085a0044c4780b52eb63a0c03c97ff0626004417782f526ba38ec2d78eb30b0e0f441ed85850f1e5e942a8810706aa4d9403e8a0324c2109453a8845043a4c0473b8f6680fb161c04b807d24c238ec75982af0452490421240979c76025c930860b0c262b241578533277d0abe42285eb223e39e423b911a816b053c03682f508aa113417782af016a009c012812100f25ffccaf8cf4855f00440c542ad803216ca154d69f03150a7671e8e4f032e395a149c3d51e2909c606f80d71d25013e0278ee484bf4b3c971945c84a3090c1db815d241e32d41d088950dda23dc6b24237a41e23b49568cb4846b61fc93a97648463589ca348184842f0f145f24213870a03ba0dfc38500ba0fb40df86810b96383c1f694cf0dc5083e26d83fc83ab116c3c48247282e1abc45e405d80ba0f4499341cf81f24ba20dbc3bf01dd01de03b8f98833b166c1d5415187b620020a2c549308d04ee1e8875482631c8469b4119861a00ac08493c881df03bc1f2410780f20b1a07ec6312b0d03de31788e481371e1c92e4073830a5da40c7405d85e60bd41c280f700ba0aa431787050efa176c31d81b71a060e2202ec10701ee0e143a682f305ea01cc04d870f0e0a0d8402e8a6f055a4a24b2d405d80220bbc17383850e9a03dc17a80fd00e6041c04d870f0e0a0d8417983bf00ba0a8408c852d0262260cbb4890882630bd4177935c8233041c1738011030a042eadd8f9a813701cc00882f505de0b9c179838501ee0efc083805d11a20a842ed814f249e1d34333810b06c20c2c04d8c0f0b06046204dc25f013602940c241198ae2153c262410b8c4e199c1a68cdb0ece00bc01581cf09be1534607407380220bd417782e705e60e1407b83bf020e017418b877d31e63ec4b3a85db261a57cc0bc858314d5017607e96c311a20e141508073123e15ac21d877d1f6259d448d860703ee0174997877f24da240c45a85ef17ce2c045e288471991041e468874d070a199c17982e705de0bd40088651020e01cc48f856b0efa1b3c2ed86d5013a0942083c0f706a60bd417780fd070a562cb61932911a20b9c1508011020e33b42c1882f1546417c7b790ab21a2444c36982170a65041e3a686670ca20bd417780112c2e5cb49ff833081fb5b0c3a6866700f211cc19640f7870a03be00883e680bb334c07e8cbc802301743c681b50ea663f4083810b15f257f4497810b2b1606d402e87cb02160f843c683df0ea6041c0088af92f62513cbe7865b01de06f42b8401180ba0f7c083878d036a1d4c0858af92f620f84a2797cf0f96196c0778011037a03da085c05d07c20f7c5698234820f0f7c1f0805d289e5f3c3e5865b01de1d4c0da9273002206f403c873301fe08b4beb893d28a605f40c097b101ef4bdc25e82931762465a077c69701ee1e8202ec10b00ba2b4c07781b500a60f7c1f0809506b61ccc00881bd023205cc0ba91e3020e0b7c157820b2b124c1c551918102621784a8c85632cd25c52098c165075e341426d92fb2aba3f3411883c51565041e1f0805d07be1ccc56980ef036a014c0858107023205d48f18173085a02541ad80112b0204c4ac48151260d04c61ef83e100220174569809501de06d4029810b020e04640ba82370e66478c0b9835b037a04c40e4833d13d60a0431191f3080e0ebc97b41318e66478c04a975925ee05a4098892716461434070957d1fe604bc8b2413186b61d5c107835f22ea123438c92fb083a17742c1411986b603bc7c882af018d041e08581b507be0f8402e8ad306b61c1c39981710242041c09894c682170f7c02e83e106b6169c9198cf502e21d5c09889ea81f715640264095a806477c810405d80ba0f847cc81bd19ce46b452a817f02324bdc03ac5812345017602e829d021603bc0a28011023204ec1f083df05924c1c04a8a89078a0b8c1738abb00ea181c78c91a90cfa1c045f34075a60e53bc5f387410cfa12c403a4095ab16405488c8f77033a03ec18d950d2b12))) (q (ReplayFast.packedGroup 6 0x226232fc0171e89196e00b999e8caf005c9834655802e6192328c01725ed193600b95188c7f005c99b463b802e29ea318c01714fd189e00b89968c47005c4f04617802e285a30ac01716a1184e00b8b648c1f005c58d460b802e2d2a302c01717b5180600b8c2a8bff005c5c745f7802e2c1a2f7c017189517a600b8c148bcf005c5fa45e3802e32e22eec01717f9176e00b8cae8ba7005c64a45cd802e2d122e5c0171981171e00b8c028b6b005c64d45ab802e335a2d0c01716dd167600b8ce08b37005c61a4571802e2d5a2b7c017188115b600b8b348ad3005c64e4561802e328a2acc017193d155600b8c468a9f005c5b5454d802e313a2a4c0171615151600b8c108a83005c617453f802e32f229cc01719a914b600b8ba48a53005c5d6451f802e2ab228ec0171789146e00b8a968a33005c5774501802e2b9227ac017159d13b600b8abe89bf005c58044db802e2d72268c0171875131600b8bbc897b005c60544b7802e324225ac01718fd126e00b8c8c8927005c6434481802e316a23ec017174111ce00b8ae08897005c5f6443b802e309a1fbc01714250f8600b873681af035c9814361825213542ae953706c10e5e46080c909aa0e5a1d8d24703090ad6a6082b529c9079e2d381e70d6a5f3c335858307620bbcb1394e52b7605dc53543b182fa0044bfa41e783ce169c1d8814b2e3203c4abb43b185de0de41f6430b86165e1a1c4c08f019a1f64057416982d2288a1aec5ad0c8a16ba1a6c6bd14c24c12187c45f285223d447697c30a510a869b88cb30b650a1eb5496710b65097e22d846e842f05fc0b8855a83cb005c2b841d787ee00c20b6c3890c990596187834d076104c62b1815d327623b4c2886eb0dda51942a040ff848220845c1827881db075c97c882114e21eac30394ef163d013607f9750802f005c34b98c531620a84098816d01da14ec2c3825f009a623c03583e103ca085a076c69701da0594c62825f037a62c42b785b30a2201340b6988f050e2b645fb8ba727de3292143c49b17f22ea41ae8aea81db15bcc2a8165009a10ec2d19891311e03b4abd8949031e009423940edb11e15bc21d85a30312062c07698bb050d10ee2b798910d2e06f42d689832af603b40c4814f050d082634f8ce90d85074623386730e0a149420882092daa414c09481d1006105962b4981b0d2e0a842b49891037a23c421d857302ca11cc0c7903b2af6112a239d75b2e6e24aa225d0eb055910ee8f197a90f49043e91c8573021e0f7a213c6070c22109a21cc6070c2253bc55344278cde2c7a212d4ab05c256ea211c59d080d107e1e2815d1c9501c61e380710ff110761e79434881b5ad4156425386f2094a203c599003110161bc83010eae0f3cb8d43f984fe20721f7c3c1082e02fc784410f8e320c2c08784b687cb1a1c38f96490f390e863cc879b0dd61bb432785e3074103c622980f100a50f7e3ac8a4a87ab513c58f43ab8d46651a131cb3116c208d622f841724d655fa021c67b008507d635186a1161d00ee28e8f1100763b3a0c6c14f011503ee13f8233161a207205ac4f1125d002600494cc802f03ec0c680b501c2005c1ea8be8831b03840b69393002d02d6c0d855f01c205b400b826304be1cec0fa80b527262acc58f812f238502d634783cf30f64ad417380ef07d2602c300401782da02d4c218016816b044c13181f504be05b405a83ab031a470456e418d8ada4dfc13181f501c205b412f8217046a06345614217842e2b621d5d37f04c607d40708be904be05b439d82a10d3e4adc48188b907be2b64c53953b059e0eac58f43df82da248c12f40b5a6fe098c0fa80e104be05b439d80b517022dfc95b86151f2502d6131825f02da038415083c528f6240c45c83df0d3e629ca9d8aab0c0e53bc05a43df82da097c1e2947b1206098c5dc8aa90b6a090c5158b8c84c703840b6825f0f16546c1ef8263125e13240899831115623fa131c16d04be1e4ca8d80170f6a098c62a43dfaa3655c40b680e117d24e4c089421797ca085cc4a43d582da097c22e856104c614fc5f288b9124509ee4e999873171094e1e780ee831b090c30a82fb076656bc1ea8df9115a056408a8823031a02ac13d416d84a605b497686972412206a0b6d57104a6323cc58825325da097c34b80e107be0f94258845d0f0e19f45f78ae31902090c0b688ba87cb0f7c15098b101c212c412f86970cfa55c403c825325da2fbc5718c8102261e24121856d0f3e196c1f28c890d3a22ec22d8c2887cb0de440688e887bf62c4070825f04a64dfc1ef81130f6a31721efd37f0226094cc5880e10f1624bc2649383112605b43e44253af9e346c1ef8ceb2412038434b856108ba1e1c976825f07ca19f4258825300d6625c44992ad25f221ac45c889b0906121c24085910b2a035421c851707de185439898df31161b2c492930a87df2b641d98b9887cb158422e8be9173a2b746f383e197d22e741d98adc84a70a8467583df01c24bb412943df87a2611408943d9817e2f5a1eac2fb2b5e090c1d998168757181c42f866e8717404c80686c12001097e15083d518e60e2c12f8c8a87171afc1508c8b07aa31cc1c583d90d2e0eaa1eac38b0d2e0a842b783d515bd0e2e07d838a87b303ec15083df17b20f641efc2a101f62fac2b692090d2e0f7c2da8def2aa6) (q (ReplayFast.packedGroup 6 0x6504a0a8a92839b02340a988c70e1905b68b68f3503463f9a046c1bd2c4202341c2850c811b02340dc8836811b0e14223844d06f21d641c0808d04b6054c00883dd196605b40e6820b0a7209541b2958913d617f433486f329ca0604b3b425589ee0d24c5e8f6d1651082e22681cd088e1b8c10584f7069262f47b68e991661082e22680830eb20d944f581c9065e58f42c08508839b07349ea416d802205b4141926529da05cc0c087cb2cee1604376416d811a32cc00883dd02da05cc0c082891f223db427884f72346155c337416d80de0234659844706f2096c00883dd103205b410590912f6213dc32681e52301082e10592a52fd605d43268074841704bc32b416d8dc61dbc1498aca811b096c00886e307ba14440d6828f26f20de41c283810eb2477c0358089037220dc22680e10416195c24a808d0692562419f881904aa292c1f085df236e05b49c48e9322c2407413182d884ab19342f08593269e22741e286c70d661f144898a9a811b11340088089051e1b8c15e831704aa206400880892c620234414816d1d251256008817304ee0a261a494c11f21082e008820d02fa05cc058827709b2082c160803125f6198433497f284ab3f0412a827705125104013963087fb12548e7425b847a06e424b410da82e521c8fd4041a7224a9c1e4867304ba096c0b180ef252a00c4323890b00820ff4bf684d70219100e03c805d1c1e14dc0a984030ff90baec4989032fdd0a7e03682ea82770f443c683790276328414f41c5871e03ba00ec53d038a064400e453d9f463e3c0c98ea88a735f140ba966e89d75e2408940238afa008c2c044e9905e13a42c3811500e513a68c8817b210619640c994c11e5d139e797858f1e51129e2538ebe89c7086c29944cb81a6197a264c1bf0e4a13243b98c228993132c1df84c889970de407744c98e4a159ca228773104e044c52a8c1a893b00445be429b8d3e54ec258860712660a6a0f3c1e719e90fae29181bd0aee173a12cd87d04b262e2154ce2926f9082633d87830e7a184434e87232b225b4c6928fe30412281442e89010432162406f836b062a138c6ed4279ab760aa207fc21b1b39034e1dc83b30bd101c60698b4304821a8c16780710b3a1e0c07f8b9f0772529447a882104f237bc5c140ff8b3a210c67a8c171302074c13a407181fe316403883eb23aa5b945cf884317b103fe07f83eb878e2644481882528b217ba07fc3c723aa0fac5cf83b901fd0fae1f58bea81ff1e1435182cf0cfe478439388f527ae1bbc07f40d381a62d0a14fc6a501b1034e3a983d10f1a034c14f83792cd62c94c0988e90b4e27ac0a195fd2a010a7e5cf83b3077214e2069c6a3059e0f440698c7309960a7c5cf849d09ce529224ec3d101a6132c14f8b9f093a14e214fd50118e61e341bc8ca118b21d4cb3581232a021e341bc8ca126ca0a7c0e98cf4853f1324167867f053e1eac303881f10465ebc43e88d50826274ca4684e88997132c27582cf07a2034c639867f173e14e4a5288f51172274c9318bd88a73498c2f444eb8d460b3c1e880d318e61e242658b9f09d616ac2db83c12a7203fc42444eb8d460b3cb3084e791ea22e4c5344cb8ea60f44c0989eb19e912761e0953910922094be885ee882f0d7c58f440d878a4f2a1f7d4c12ba10f661e8811884d30edc29e42639c16067c7644119a89e034e13480d3023249ccbb682630dea190464b8b4d1956105c05f962507b232cc2d1926307dd0f661ec94d908190f66790907711824e749a9426381a6046461686f50c81034e931976d24e6046429c80d316622f5c1e0916d084615948b440d3aeda49cc08c853908be0f6458f8b6112a62d244ab815d0d4e21fc3a284cb04c6105c8498889087e08744498891112e225443a887d25b223dc24e84e709d6262405b80d3026a048cace8e83002202221ecd76d24e6046429c86af017e15142b283d88a8b0f040ae8f15273a405229cc5550ab2153c29c854508be262c9b7888887df2fe45a68c2d07de0f0405f93cd1e1e3c2c23a8f0687b32c7c5f383d917ae28ec5f943ef97f2325c5a68c2d07de32aa379c17329c90466bb682c524e61bcc37a86410ea606f41a08e830232589c93197dc8c8315d43dc86410e16634a37ac4232c491bce1508cb300311bc60b581e4861f1594187452794aa278c2c1447f8c12481c93b995a862302ccc8442eb837a0fb418882eb121e104402982b501e900b60168025025245d2193c651314101460dc814b01de0c9c2938050864f508c193414b837a14340bf847f029603bc1c7876b0ee204143c791370dd91bae34b80e088ff0f4423f42518ac60942325c26d01222cb223fc17102fe05f41ee864b2bf21bac23f46ed8ca2468a375c5570a1a4bcc549447f8afe45fc8d1847f1d3901a6034831b28da145408d425784ae4f92322c14f0c89125e22a815500a50e2e7cb8eab0d820e2c24b8ed1033e3aea24bc1a303423e7a1c5ceab1f2e1b0424b838a864b009c0158708802f005c19240e9802e03a2039c01700e51b3600b86cc8bc3005c2f046db802e2f2a36ac01712a91b4e00b8dc08d97005ca5e46c7802e2aea362c017164d1ace00b8c128d53005c5444697802e55f2347c01719851a1600b8aa28677005c19d4683802e423a1ebc01707ad19be00b90548cd7005cbb44667802e) (ReplayFast.packedGroup 6 0x41dc1b6836f2442118c9cd40078096016c110806b063204f400c83d100220f3c1e48cf506da195c41d87e700b2018c06e80d5019e001c02a8f9b03e63af40bb8117208d0156cbf937123e1001e09e822106320db441c8817077e0b241a9800704ce01540e181fb03fe0a8c92592c880b3012c09e822100d60c641b6883b101e20e440b883f079e00dc1df80110a66000402c835300fe17ec961842d010e27647ff81c32bee07fc2e285e50c1a60dc11d92fd00ba52ba043ce431d3a39bc0c981c32bee39540ff96190c1a526c2198e9680ff0d3c072997f2c52371c19881851d3a34040a18a1080b301fccbf962900b101fe0088f9b03e602640bd80970b1a5a5c90a4001901e2ae418c8273000202ba02dc05b00d633d402583530816115cac58f5e80f7034c5cf40618cbe2e7a02dcfb7032e0644777997f1ff5016672981911ca9001e09e803706320db441d880f03b2524c0039603019e035402acef52c5239ba00cc261009601ac008801932fe015402c8fb5206a04cc01b831904420db441d87e7101e0774a4985c5207a016c65b904680b765fc0088eeb0bf6016c06681771cc1016e177804b07b60044b01842d0116053c841807b086633dc83b4059803265fc1778261009601ac008813d00b2040c67a817702425cdc9fe8179010e016c0d98803100a2ae441e8061063257ea030ceef330a39aa02dc587098e464202cc055003265fc130804b00d6004409e8059063208841b6883b101e0764006950d208d01661968fb680ab0984025806b07b6004467a83532b16102c012813d00aa115c7af405586320db441d87e7101e0162012d035207a3d5458c88a32925006667a82ef05da0b7c130804b00d6004402d8f9b2b76030c014802501420a2c34a840f05b60484b9b818b010e04b400c84c700aa3984839847720fd01564a08055063208841b6853310763d94cc7865880b7562c1a98057027a425c205836d10761f9c40780591ebe35347fd405983b2524c00695e11ec1015e7aa8ff900c240d202acfb703223fea025c3db009639f4008905700aa44bcb148efd0326401cb0c83db2256004482b804b1cfa01accbf80991dfa05ec067912d0b1605dc7b4811b063e4324851404b87b6378c008905707a202ac025858700aa44bc02b84a92256162c896819d1dfa064c52f900680af58640c2834f1bc6050c080912f12f62842025c3db0022012c02acfc320ae1eec0c8997f200d012e1ed806b0022415c06a80550366200c55c804b04e6428c13080ab1bc60f2402c805701c20f6c6f1810102860d3c035801120ae03540258273214608cc055805b03160ec41988019066a28449db405bac4e378c0a1817906ba13ec13240579f321a14b5d8057030901660a486d91f321a14b5d83b100af063c2b5943e80ab378c09f83fb1f1a1b64895404bab9a02bc803808f32fe3bf2016c23307f100162738eea8007339414480850456000c659835307c5000e144800304560ae4b18808507c5000e1158289057233941ac8003005a1384131975104220d4415d80b5010a530402d80590052027c051816506c20014b20825b078a290c0ae900503fa4092002c05700b2012c87e8e8d2242405c002831306da20ec55c895f2281001602590fd1c1a0a3c67293db2b1642dc02a8f7c80070a24108820719ca0d6415c828f04560214a60800500060164025962700fe00a404f842b21fa3df47469121165a5434138826106261d2203fcce504c60a24108804b018a58c4041807f085251a480b819520e9098e14482110572012c8ac8263085210ac041925484c70a24108804b0572456491d8dfb19ca0aec11580b50a220214a6084fd125e09ac01480a32c825a0c9ed826284d74554a608e852c8e11dc8af422b85120d2467240b58512339405a835306a20d241ac826b2b1608ac27c94d9147a2302115cce5009638347be912104560dcc38d422b809653047468ce502920a2400280592a1a0c7485b822b067a41bc2ec918308ee45c2135cce5016a562c1448ce5069244a4a608e95010a44141a980b5000a000c02c8f832a1a0c7485e958904c220a4147939d19660a3202ac05500ae016c1358734851b474480f40b580f20a24672804b06a60d441a48359016a0a3446082112b1e53647138b24816b01e47069187135e02d4b96428d89f2389c2814289851232cc02490390512012c86d8ce5273a4dc446093e51ffa0e5c86f84f921c616c42c791af146205744d642898096012486d94c11cda0f3c14496310052028400882bf2a222ad4b4190d908ee437a144c04920720f3c86a828900925304736828f000601649c590c7105209b48684289832a3ff2138d01722423df403090b684c7015402b90f7222e458c74290af22d6263c135875d1999096e024804b17ce64644df42558aca3dc20a9d93d28f6322a0a5ce832c320d0203dd05721064ee4845406f80de0234077406f87a2008612a8153037a02340378181269a0a34753950b0ca20082037c1bd00de004404482550eb6054c0a5808d08c22a4c2168455089a412c12d91272262401c73e82270d8201ea12dc08904e2089412d831b02720ddc41d883f0fce4b0c00295e084b702247a18ff100f6393212ac1bd0a19082e5f3851d0766137a0a9c20b037a05d40a9817329ee6654a0a420b82ea06f40b981b9037e))))) (q (q (q (ReplayFast.packedGroup 6 0x86c09e85fb04663cbc22b8ea3028600647218033000a03ccb4a82f700a6002c79b86bf085a3c842f58054800b3cbc77585fb1e52001421e93008033004469380fb0306013c2d980e0802b3e8407d9350801f13e4a6986dd00565aea004c04b00223bac09e85fb000e0004119806b04c20bb413f8fa11c860d4c77a821b00123c844298f2f00163a8c18d80691951002eb1384ff1e6900260258001000e0d4c77a821b04fe390c0088fa105de0984775813d00d60024751831b29aa20ec2fd8ca906ee10d4217875b1e6e535c78d4009800209fc721803300223e84130804b1dd604f469385fb000e1b640a183531e5e3bd4219821b00164c0479b83a70009001e0008233009601ac0089221000e098416f82ed04fe0a0413e8019008e003c0cb8015055600247d08f9b03e649840198229003e07244f581cf208e040c0128f21086a490cb01875d06265cdc79740258bf2029c0eb401f845200cc023922120fa073c823800b1e42007c79784413269007e0a79288801700cca7896010fb6002a00acd2732fe28da004c019001e065c008800705da0b7c261800104fa0a0413f82ef04c2012c910806b07a20aac7d08f9b03e6009483e821b039e411c01680151e5e3c8410d8033008e10cc272801f0fa20022012c1c906aa277415883c9158d003e008800705da0b7c261801900020a0413f82ef04c2012c910823300d60f446cc8e61055600cc7d08f9b1dd6023c05787db10ae1fa43fa8cb71eaa0094845802d210600dc092800f002a41dc2198e730832086c2f289eb207900568cf827d0502298400a839e806f366427093af089217cc9128a60805b11540c64025808e08a434995e920fe1914841401980223ed4000800704fe394c06a80331aba0a04130804b244201ac15585fb1d7a023c05787db157220f440181b3003207247dd821b0049006602580110002001c1408d5d05da0b7c26182ab1f3609fc72982611f6a035475e808f015e488455c88030366161c13e83d1003200542c040198022012c9108fb50002001c13f8e5301aa09841408d5d05563af404780af1572200c0d987db107a17ec019806b003200963e8842d01160db41ba831b0a2a3cfc0a78fe0803308a410d8fe905623eea003c3cf24a6012c012802d1f76086c02480111f6a001c72980d500660f3c91080192602161c01b96952ada5c4c7f486bf08a211147f091a700ab1d7430e40378b0e3e6c8c58fb5242a16343358fe4803300941e7800107b6004401b8fdd2d2a3fa400c84411fc1006601b80191fb900de6ae843f086e3fa47eb807708e10066079918b046600644578fdc805b000491683db079e27ac310958906260f2400885a706aa00947da80071ca60354019804b244200b4114836d0a6620fc2c386ff1fb202142fd918b27723a947f0402da45a3fa402a861f19f900961e7800100960044012802d045200dc4f5922d06aa0f240c8805532fe33f430f902880ab562403c81c924c2462c7cd905109120ac415b8ac6806f012c016821b002241f4025802d04360f3c11490e91b7e000411980e505ee5a843678a2c805b00440259221000200dc994831306da2104caf802707b63d6c0128047079e001c119819700aa0bdc061801b005a3e840f98f2f0dae00cc1b1921480ab004406580e501e614cc7cd8057242900de0128047079e001c008804b24420004119806b006e273c98282f70c86032c07981cf032e07cc7cd9215208e00cc02a81b300af16340ed4055a442201440386932ca249842eb8f1a806f1a34016c025008e0f3c00380110096488403581cf005a3e8401b8533032e07cc82380330036580c797800508825a54930403785ea0f3c000823307a20f6c00883132d763b34ac493d5079251f42618f9b208e160ca1f801b02f216cc3688014805b0bd40634025879e001c008804b2442494c0088e6100663664000804b07b63e84012907f005a08a410d908b207a562403b847720e500b60088e6100663e84012907f008e0004025806b039e3d54016908b006e10c421b907720e60fc4a7140378066580c189847708e241ca016c01120fe39847d080330002012c1ed8607087e490cb01939b062611dc00d96bb20e64c140178408804b011c0008233009601ac1ed801101e65a5417b908b0452073c7aa801b21064e6c2209242803310b421e843f086e014c7f092611fae053c2eb87de800f0064add8001005a001c025806b004a00dc0bd809902ee5a5c0089351299227ac04b9047242a41f42c6831b09c500de0088f9a804b657c01390c8800f00447da80192b761744000802d009601ac1ed8011000d0066075801105664d747cd40079eaa564c07c92e90452086c845903d0c3e27aa000c04b0022001c01b8019004a018c03380011cc203ac9ae8056806f0044003804b004a018c03380011cc200dc0bb96292b163e6a01bc3db11d1000681a822100d60c640008e00804b0f6c474804b0022001c81a822100d60c6401b801907a20f6c1e783c90cae00941398e612c5217ec77580552c0602e430789fb163d015609c92212b163d52012c3c900d60f3c81a822106320efc28f8a871536091c02a903d004a524c2508607101e1d0494f883b12020db41b788a70282570202ac6ad03ee0f34412994c804b422c81a822100d60c6481e80252926128440785eb1076) (ReplayFast.packedGroup 6 0x338c64783d10a7100b624d8a55173a5fac5f480410d0e00b41e883cf191e27c45a04041893615e46718c8e805b5fac5f48a55173a135424d97fb0d0e00b4020815906c203242de404189361a1c1da82fb0e4e01043fd975101c2308c3f98b40805b29545ce875909aa1c4ca54815900b21fecba88213283200b202cc49b076a0bec3938041881a323a002c113093600140118c8b32220104bf58c8f16822fa41e2947b199623fc5ce839b0602101456e8c831026296463d4041b222126c0118c8b18ae323c1e3873f2912240c47f91db00822fa442193ed173a5b9456e4041b222323c1e396e3093629a40568b9d15ba0c041bc939718f607e46114023837a0102002c0e1093601645ce8023191e338c0028be88047126c02c8b9d0e4e008ca3b93671845016662b884306722fa41bc83010936323c1e287430f5a23fc3e2839b15ba4e5c67f937c80af0714000853680ab0d9c01b404f837a012e1bc803680335874b1c91a9042228f435c801880830e1401bc3ed000203ba012c029273a00948c540298e8e00961a2912e80470f44109401b879e0b7c00d820c803f09dc106401b82e60fa200cd3cd005200bc38295850cc65ca200ad30f00024ce2007d05f1e06066c89a400d8caa49b2004c001001e003400480e100321e9c17782e705ea0044a128015227a051400d85811329005600780092fd60792007c2e7002a003400480e100320bbc0008011004a003c335916c802b000400889bd001a017400480e100320bbc17380010022003c1fa80550a19003600480190f4e0bbc17a80110dae1b4400f800d00da111400a8583004613543c7809d00e609944d34015803e0024070801905de0b9c000801129ba45b40f28649001f0b74354806a801b582c004c01905e6000494a8411006e003c35699170f4e0bbc173805d05ea0044164804f0abe055c004971f002a0034362926d120623fc412928b23b6112ca4b91c7016e178477f400da722198c020896e80130bcc00092950822013c01b800f05ea03bc41b801905de0b9c02e80110592617c00483fd24b218cc1f040098f4e055c2af86ad0d8a012c00497ef253e0032025c5dd09da18143458cfa806f15ac027400f85e6000494a841100321e9c1738011001e14842d981570b99003e1798001252a1044c8b80ef05de0b9c00885cd006e2c7c007891a806f27ec0354019af9e00641738b46805b1d64adb89270a1e10848ba4019809600dc07080012d1a0bbc008805700b200b400c801f2a2e016c378866b22a20b7432b405b89aa0004173855d00ab13dc24e402d805a038402b8059000203bcb4682ef002220bc9a5854b254a0152016c0e100ae016426a878f000203bc17a8011161a016c0398837088a00b202dc17909aa1e3c00082e704ca127202cc4d50f1e0004b46869705de004489e8025178209945794057800203bcb4680e10022079401285a90b025372012c01105de44f48c8801b2956009201bc00100965a3417980110a4200dc20885b302ae174a027c2ef05ce004489e85b304f2006a025d7cf0096017400880e12a3a143417382f50002160c063916d1e5a066c840404b80d60bbc173805d05ea0004008811901de012c027405586f2195a027c0c70b0a61ac2af85530ac215242a6853f0d16090435780bf1a3e026a025c00102320bbc2b58145322e195a01bc001252900d62f48d070bdd00b6283834b0a090096786818a803f000400885a907cd006617982f50002125c07740158256245c118400f85e60bd424b85a912de4e42006c73b0b55002648188ff104a4a2c8ed80090482507430291c70a81002ea7e83a30486146a004c4ed308213d2003c07b00c100161e5816b04de1372000d3590002001c1a98233009601ac1e883db002217ec00283cf0012002c467814907920d3c36c8337001a0424b0c961729a662f42788bc3001e0bb41778281011603dc22a83e10c06078c35e834d097e1d82007c04b00d6196c18d8f88801b00040088ecb0309002e0258011001a001c1a9806b0bf600140049089000e012c0088353207a086c035845700163d52006c01100d6012c003800106a617ec002800907a20f6c067800f006a045418d800d08ae4ee410d8fff21ce43a408483c9069e0d5c00c816f2fba005405284068033152c2a8818f17861754ac94015a87e15fc53e84fb0e350036067804b0002001c1a990e504364684035831b022a00d409e823307a20f6c0088f992a1a580c299836d001a10b42c384e91072237407988172312014c0ff8127082a2e4a007c00500960044035800706a617ec0048015001e3e1400591a0802b0044035804b000e0d4c2fd80050012086c7b0800b21cd003e0028193019e17ec0078f431f12012c09e800107a20f6c7cc80150366161c2c58a5f1f0d00564028807107a57bc1ba96ab1ef61d6c7c5847105de535a007c0050326012c008806b000e00041a985fb001208cc1ed8143001e409c0bb81791d3a468ca6e835d08f618f41d39198801f001c005c1432bfa0992004c7910f1e36646df813d019e064c10d8d711c6e04240b79619013238b468084570066350cb13817909fe38cc709858b334900161e7801100023bac6938009002a012c00383531dea086c09e85fb046601ac00286d9119e003c7518f291e4200d418d9540800b00447758d27002a)) (q (ReplayFast.packedGroup 6 0x2542cb40eb810e021404c9544805f00bc19240958962045a01fd2c917ce0f14507947b187d003e07084b1019900169538791000a4e4492c86630ce6003c5298151007d003e1e49871001e498c00283c927225fac2c0825703cd00fe1e4835b045a0252002c005001f06f4bf58175079203cc9318326800b210c1e48309001e4f7c002939127ca00fcac5818f02d6272201fd3ed02ee05ec81d83c906124f7c07583e310860f249f6803e801f4fb4007957b0792500c9c8825d27da477c0a182c102dd003e0a5855f23be056442183c927da03cc93197eb272205ec0bc94030266058c9f2800f215e3a147ba8273063e2a8428f8aaf0f5e2a1a0a5d2632fd616041e480f3127e0382079c16d077e052c07989c88287050cbf2800907c505be3c8816e82c7498c0b1416f84ca1bc40c7416da54e477c9ce41679db23b82099d1c92d760f8a079d7eb01e604ca0a5c0f324c6052c0b1d7eb0b01052e8ef83bf036e0234a01816703725b2c0b68309254e0d2c41b8163333a0b9420d803081e703cc8ef83bf029650940e08e68829706f44e44143afca51a408183e281e70efc00293ed037a477c1df92a730e25a7c01b80fb01e6070a099d2630b0103ee0a58156815315cc0154097843e0e22047c1bd005615cc2b5808f2c4e0624bf28036811f050c5b4808f0ad603ec04b8f9b029205bc7cd818f006e04cc054416f821e4d720a1c02b0ae6167c02c410f838a0e0c01b4097837a15ac004810f16d20a8404780970285043e0de802b298215cc0a490a121d604249c4818700a5039601585750ae603943038c2918ba33c4252845b0ce22324644886f0f9e22a405f841323522d1a072c607005615cc07292b700465c7a072c67d037a240c45c98a5093e055a062c48108764934678402b837a00ac2b5810f2dfe5af424885af0b5a148c29283e1018a05bc0ef80e4818b00ac2b585ad14aa16bc2288107130500ae0628491004e07ecb4c802b231507ee2b585ae818b15ac0fd8491004e031407385ae83f700ac1e781e680571244015972d0ad616b20e8c6072856199a09ac5ef017e1682036d40b31a2516a031c3d90226018c070813503a2038432884ab0d42117c0ae92b91126225c956887525b2226ca05806d0b2a173405b819b13fe11ccc4686f71ce10746070843b026b05742b18cf92b9103c68c5939d0e8d018e93180630cf601a40788c7326f22fac09a8b4f2fb6647c5cf41358cf630940b08b4281e3498c5f580630f1a044c2b180f102ba07441da8b9f026a1aecb9f8c2500a24daa09ac131168503c60ae856303a2028e1db8ade80f7495c46440638bc6018c05185aa80c717bc34e85b724c617a42f1815d0cfa11740b084a50b42018c35d8c59256231cca1d910f00f6224c1648875306a0f4c03687150bed028e22e92630bd21d3c35b85ef118a224cc4b888918e64ac462c40a18146028402940e38012021206bc2951dd5014638f8cd8807724343ca40338ace0382001c713037a004401d80031fbe038ca0690f70e26023488b901100a22f241d6400383fa3f4409a8713002243dc80881b5037a00ec4479159086603c400194c103f5000e01d80030066024406b826d01c503c610a822701e245aa0fed15f0e2606f4186916683f739440cf8e8483f30b7cb4f41e783ce3caa0f9c5d907c107c62b880bf0b3507be03e84b683cf2664a5041e3a9823e52021c69d0c22010a0eeceff03b33ab40ec41dba8c20a0cc0182ae83b355a47d341d78506496c0f841d1846e37aa0e4c0710bed053e0a781c92865073e0f486950ef60b7c1f1884b28c101fe7e0827728c101d629d856300e9001603f800482a71afc0a941c988060012004c0090009071614f800483871afcbce41bf83ce00120d9d7cb000906761888004832f1afc1f54191884a00120c6d549000905be0e88004809b1afc026416b8d7e108a0b2c1ef0009055e35f82ac829f0dc40024149837e00120a2c9310009050e4088004827f055c002413d8c66001209cc6e50009016602c800482670e34002412d85c2001207ec0fd000904866a48004823755dc0024119a87a001208bc6bf0d1d0456c2c80048213383c00241078d7e258a081c6bf139d0406340800481f7251c00240f98472001207bd877000903bec96800481cb17d400240dda17e001206ad94b0009034e95a8004819f601c00240cdaf9e0012065d7a3000902d62088004815f5c6400240ada63e0012053c8db0009029630f8004814718ac00240a18c52001204fc6b500090276358800481371a4400240998d1a001204bc4bb0009023e25c8004810f1b8400240858dc6001201fc0a9007e1bc403f842307d25a7c4e4407f801261c203dc45f13a6577c2a14077819247dca60820c80db12ac24c406987a20464c0440678cfa0eaa031c6a7046901861e387f880bb1194107405b8f1e194202cc0090a5501061558398805b152c0834005805a323c020800509361594002815d00b2126c1d088ed255a47fc95c839d196a0efc08c8c3280b3126c02083b7076a00140ae8b9d15ba5014b628c7a80830104a27804124c60f4408c821318022c7c24d8c8b07262f5a020cc8f005b001424d804117d2227c01680e08083126c42193ed23be2e7456e96e5168100b60118c8b0e760014523849a800b00140898a55173a126cbf58be9005a) (q (ReplayFast.packedGroup 6 0x3c584419f801e2a620cdc00f15a106660078af0832f003c5814195801e24da0c3c00f181905e60078c3c82df003c5af416d801e2efa0b5c00f1745058e0078c8082a3003c5714133801e2fba073c00f18b9038e0078b4681bb1e3c381870b09aa2be2065c2530126001405680e1173e1a1c2b38fa9162e0f145ba40ab813e0372049c14901c2001433d869f019602ac019823f10d622e407195312a76629c11380e70ee647ec37480930b71039e2648c2081c72b0c11f88b90cf6001414784ab2132274c34f8ab3124a24841e291e726e606bc0d887ec815703842b380e325fe24143e38903117221d443580ad019619ec54f869f01c20a3c16f93692efa54ecc5380ab0b2a1644113896d035e06c4220959c81c702b40028b768197032c070869f116219ec0028bcf006608fc43588b913a609b478040cb81c21a7c4588005015a032c5f387410ace14ba065c69f11620014065890311722f3cc98909881971a7c458867b000a63dcc9e92b7077e1b9c38b88f51172101409b8b78815b038407381510ace001467191e111da46cc9648be711ea22e497c83b90d1202b40718261062653bc065860714e22894c3f8bd481c74b245f3876d0d3e04cc1df8136815b001467191e111da46cc9648be711ea22e41dc8689015a271c3b6869f077e038c09b967f17e102b600280ac82a3003c614800f01c2039c8f088ed23fe00141dc936332f62fba056cce3259202b45f340e7801e038408f800502761c9c18985670d0e1dcc32b8ac10f3a23d443a80e702a24cc43538211160505460a8819b26c505462b387270d0e1e7447691ff273e064c9b140e7801e038408f800502761c9c18987730cae2b041e780e10d0e159c393879d11ea22e407382c913a60022073c5670e4e1a1c3ce88f510ea128c15e80b72662194c732848b032a23ba020d64b0012027c15e8fc101ce010209dc00f1562338c568411f81c2159c39382df023e614425888f70f8e0f3c92883e8815747ec3e780ab016e076a08fc3cf0365043e076848c80af13543a5857b00ae50bc0dc8217039903b6007858281c70ee48f088f525f203b42f68be681b31d341c283cf039d03361648d2a80a70e3c0f5942b03d20ccc31b811f00a6022ca2540c98ace4ef4a0940818df25172007c00f019901a61c98b1e807754e40d093f0801f01ac007803b067101360a89742807704ec007d26301c600ecc88800f0cfa01a41618081009a06040bd964b019215e41bf893b006e0d1410983a501c2523459c810f1f5d0326034804d02f606041e889bc809b00ec03480e30586644402685790a9603240008011093a589c03940c982da038a026d26301c600ec03482c3009a05e4c88855f0cfa003c0b1866d11ea22e436482c929ca0362040c0e300760b0c3c695bb004f031c064925327ca0ad4040802708ce075a034c0e3058600ec0b785793222498c026964b001e465c2b388fb02d601a20b7c03b3222498c026964b001e00cc8ca406997a60ed45c5403b807601a20b1c213270a0004a72403b81c6498c3c687510586058c2c3816f015602c4add804d0cfa12c42b3964b02f2061c435886d11ea234c9be803b0d861c7410986070eee0e441a293c0830f159c258867d1e0263745958bd111c62e220b7c1630b0e12c40b741798d4607d41da8b1e82df038c161964b02da00040089253288505b6a7287ca82d702fc5898b1e82c71fec07041558486091c28d414b962a196a071d263148a0132046c30b03d900a601480e280df01bc04640e380de00da046c0370052055404680e308a214c41c380b481c700a4b1d80e2811b00a40aa963b2d6e038a014c15502c60fcc1c2850d2dae1664014817b029500a60b183850a1a02342cc8367005226f20b1c155070a14d422696b71d160234286963b02c600041a283cf1d8e40c4add84752429058e745808d0b5e03eca5594352b75052e8bf8e9d08ee46620a2d5231319050e396990c818303040d3409388b61a8433d8783311a28bc0498284826719ecc7b965f18b1025639698f30e1e084c1c286390c6e000434c407b809a174a031d3c713ad013633e8063012a003c0a1807b0b8e16d43c483d1042631ccb25859b08b624a42e5804d03e215c43e7824707820814438407b80c6050c03d813282870f4435186a10d3a15bc2b68213009904ce04a800f00c60b142f383d5289e0f4410985e92c96181428980bf22ba04cc79188c11fb501ee04a800f00c60f44b258143058a19f410983390586051422d804d029e052c2b4807b0a01053e3c48c590bee06ec2d5404d86720064026414b91f224a40a5851d003213120a5c5130e46499c30394ef041645120a2c7890c0217bc2ff84f505f61c8c0e388cd09a200642b74143858a084c0a186010ada17bc1e082008287084c162867d021e182c2d08513232504ce0cc819f034641e480c96711e450256031991100d1018e04a9911032e018c2254095a89e1734b258095289e1e3433e86a30266171c302941710e221bc1e88213251623242f494b70d86391c9b084ed0c0e12f45f397af0d2a1adca8084ff0cea558c388910f0bb904ce070964b012a19f41e8810f087504b622d845d0a8101ee03d9360821f0f046fb81d4820305240de810e80330f3c00c40dd825a03740a295988043002429b814f020200849d84117835a) (ReplayFast.packedGroup 6 0xf140a98013120621d42f781350f9d00be0108b9e8027001400585e9078a054c481802f03de001400585e900260f140a9890310ea093c16f8017015217bc3e788a9016e0b1c36a402f80260984005869f005217ba009c005001617a41e2869f0bee19fc12180130bc6054c48188ff23b6018a009c00b0bee072400285e90d3e1b7c5cf8405001600142f480170152053c2f7400b80aa005c0de806d017a0f14ac888ff23b601643038611002602a4023802f0a3e03a417d800b02b2062c0c495bb2c4e016a017c0590c2200bcb0e8492805f011c00b8013015202f40028055037a018401780c5009900be1d48159005d011e00b8013015200ac3c780590c22181c05e83c52b22240c43a806d000a01540de86dd008e00840e8877502224d92023c0e909ea146c05f87ce802701b400980dd08e5004e02c86110c32186c05e83c52b2224143ff88ff23b64a2c036801701ca48a40ae80470026147c31383bd0a3a213cb0e860f28b6213417e82ff02be151a009c3c52b2224143ff815d008e23fc9458d3b23b6161c39182fb083e4e044cd8c450c9e093412584d307ee004a023c047008a06aa009d591120a1ffc48088a7120622e443a873b0d3e1f0400987bf110e1fdc43387e3083222a4060805f0966036c09286c92b8e16940d240c18f660302072c0590c2202f41e2959111fe476c0368055002e06f428c85290bb6587430a899b018b05640c581892b76562c02dc159037a3e6a02cc0bd078a564448188b9002e031402c8cf10a8101660728017017a0f1407880c52b2223fc8ed847d02ba0f1400b899b00b2016a078c0bd078a564448188b900da33c427a40e580da11cc00b80dd018b02a406240dd804202f499e8112817b00142254091817e1812036c06d000a01da036d591120622e433f8261000a005c0de809100da17341bc8405079e0f8c942849281235644481882528b210ea02ac005002e06f420085110ad6157c22583c5267a178c027869f067601543b1407d8b4e0de40bf803680db12dc0e3844b08fa60442394065959a17bc1db8bd8802f0384b2584b1017a01944b283cb00f64664076806d00fa449c0db80110112089427080e1002e12c433e993d1892240c48288750f8e045c0a084410eba18ec31885ef017651e203ed64b01c212c403280bd0796259403d919900da0f748b08077878a112a036c0ed1c4203848c884f7242a00dca60818f12963a2a032c0e10962592c05e806d051e019403e91f11c4200dc03b814701ba099203ec0bd0a96466203bc07d20fd0196008818102ea05fc0448e93203a3e04035809112be628c3ed80650fd2532a036c0e10962592c0368011196606040ba817f01123ca4749901d1f0201ac0d0906922c20f74893406d81c212c4b25806d017a388401b814701ba099403b40bd83d6466203bd07f006e01dc03ed01d030a064ca608f2880ef152c9ce93d280db03c433591f080c3087c58f867d0b9a2d0c5888a0101c5016e00285cd121a13ac47691b300b60bc4071405b969e0754097959080675564c114029894a097c22d867d10d621d445c848709321b2405e98a480372cac5e896b31711000e00d8003079e00a407080330b9a08ec328855f043610ec22c84a308dd00a600183cf0246006c2af81bd0216062a001c1230036157c00181bd0316078c0c440038246006c2af80e10ca200cc02d823b0da60f1400180e1093a086c21d86610cd25044251867501663e5cb2580f88007157c001823b0066194401082df2c3a01fc1068493046607dc05980b1120622d443b85f10c0e104c07684d50eb2142c03b81b3319e0e2a00dc021003600a202cc1bd083900a60ac8123273a00a2026c6550f120084123804d0a5a17fc3a1806108b62d548ee88ff08f20f0a026c3c113364b6448382fb23ba018439d802318b100a6010802900fa044c23e85cd089610ec17d816108f201b2014c021005206f42af80a900b204cc5e78b1f17be04bc22d80bf0e861ec424f84a5009901660108029015200bc343805916222e4c5c3816b0e86116c8ee86f705d5016634381bd0e4e0ed40ec93ce809b01642d9402f838e173423e844b15ea1202014c0e100661b4c2e6847d0df610ea010c04f0ca20084014800911d500a6010855f005e00840548029037a055a017c0a900520394a1586dd037a2bf402694c1020e3e6c222817700ba00bc1d7404d806e063c0c582870099008652a855f004200bc08740218042157c52a850d045605340be80112822086a010c55f131a00841c781e1091a03b408e838f091e03843c780791a1e1354132821b0656085cb2596f3096200040fc8202801f003c5b64021801e008211dc00f0dd501d600780748473003cb9a422f801e08ba11bc00f19250536007814c802f003c00b4235801e0c82119c00f0d9904fe007813e8463003c36d422d801e170a115c00f10c508a6007881a8443003c32b421f801e345a10dc00f2ced0856007863e8427003c49a420f801e2b02102c00f16cd08060078c4283ff003c59b41fd801e2f720fdc00f16e107d60078c4c83e3003c60b41ed801e32ea0f5c00f0b0107a60078b1c83cf003c5ff41df801e26fa0edc00f1375075e0078bae83ab003c5a941cf801e32c20e6c00f1861071e00785d2838b003c5c841c3801e2f1a0e0c00f170906ee0078aae8347)))) (q (q (ReplayFast.packedGroup 6 0x1c7425a84850cca220c2e48141064500f6130803d001600bcc9e8903117254ec34f98a7044e19f443a886b035e06c416b882b087623f413d955a807b002c258825f087500ce0058033163e12c412f8604806719f400380330e5a002c017993d120a1f1c48188b90026181436982588067002c017993d120622e425e867900661a0cc5c86048067001c3a5802f327a240c35c88c50c0900be00981b68057006c302400b8016038200dc5ff304213d200bc005002e0bc4225401780161caa009c385000d002e0118007800a005c5f58017000e00ac009800b078a010c47f87c5136600bcc2840178026002c00d800700561a7c33d80170e7600cc1e28d130086240c48088ff1172229c3e29851004206f41e7961d2fce2e6a019c2df000a06f41e7961d2fe201fcbae8be6800f004c00b800b0036001c019803d0cf6001414784270b4e0de41e784051166333c5f381f7059221dcb988e22807b00cc003802b0036004c34f800b0cf6005c0de88b1078a010c1e784051206240445c88a72fce2b6a019c013000e1cec015801b0d3e002c33d98311206240445c88a7006622c41e28d130092244448a84390d86388c2e095c101be282a019c02b0016005c009801b000e60c448088a7120622e433d8005051e06f421383cf1c464a742e040078056006c00280130d3e002c33d8adf116200cc003940f11ea23b445c91b331ee010c62c83bf026e6222019c01300161a7c56f88b13272006a015c01b000a004c34f800b0e3e014448695bf2a6222c456f401b80261a7c005801b0dce1ba438f807116862b7c53693ed120656fc1238a2f1849006e009869f001619ec00b81bd007a0f1c01980430592000448188ff000a22e43e286c930a2127c2af8279008a008417884a5003603ec0154045802e00f40198001008a06f40058013078e010c47f87c50d3e19ec164890311721b24c2881030abe44f423d84eb023a02a4929812b03c60a72022c00b002600f41e3804311fe1f14a07869f0cf600cc164890311721b2400284a5029500f6009800b002e013402188ff0f8a6144022803c809b03cc1e28b1e808b11a4275403d80261a7c0058b1f11622a3401080608067004c34f800b0cf6005c1e380431206240447f88251172229c3e2940f30a2013439d804f007a4fb401989a90d92097c303805b008a0162019c00b0cf6004c1e38043120622e447f87c5281e614402680490d3e013c01e93ed104a129402d80450065012634f84f30c362812022c049008a0a9c12389a080b7002c01093ed133e0ed44b840338016004c1e3804311fe1f14c28804f007a12bc2358475093e240c45c806700424fb4a07804d0e76157c48287ff1202229c34f867b0f06005c0de85870f66018c3e887c310a200cc3608a0510ba48fc02d89fd062a0c64036807b1a1235cc6c2989d00bd01ee26688bf11b2092412284ce80db364c0b38291117d00ce009873b078e010c48188b9001619ec00b81bd1fc64a1c82290431af635fc4528607006640fc5f383bb06323ba43ab8f39205601bc29281f30209018e25283c700da1b04031406d940a050442e40639af600cc5e7404f8026002c1e3804311fe1f14a079851009a1cec48088a7120622e441288210d3e19ec00b81bd0b0e47844d882cf11865a044f382a50d92087405c86070c32129c8218d7f114a40fcb018ee901fe3d1c36c8fa4807b002c00983c7008623fc3e2940f30a201342af89050ffe24044538903117219ec00b81bd0b0e001402783132fb65b6448e891915b208241eb808905a200f43038625314a281442e836b087a1d5cb2a805b111a0d9c18981a91daa048c046405f93720a446bb977e80b702dcadd989f034d00f61e3808905a20c4c39d81bd0b0e0164c528a0510ba0dac18c843d2caa40ccac4847b007a56ec72f405985a20b4c2c386190f660154c3881bd0686486c81e937101ad01560de8036809f002c00983c7008623fc3e2940f30a2013448188b9009e01549578ac280ab1b04009825f1585013e1e3867b1c466294502885d05a60b440a0836d108224844928362809b01c4002800b009a00840518abc809b004c005867b173e5f6c5ec865d04bd010ec9e8013802e013c009403b82de05b4bed81868027004c002800b0076018433d97db02d500ee002813280330814ad281c2802700140058017037a0f3c11b871f0026587416f807f07c607dc1b3837906924ecc10681c317ce0ed402640138016005c00282370e3e0a3c02a8221281e23d447988b9114e004c1098195037600640cb873d0c22010c67797792b8212cc257814106d2567200cd4ef0c0e33c40cd401380aa1c7c0028221281e23d443a88ed23fe22e40098059007653bc3038cf103fa090c02d81cd0152006202dc15d010227ba02cc71f000a0884a0788f510ea22d447691ff00b223cc45383cf037a161c2db873d0d3a18440218cef2ef2570416482d50a220af420094ab045a12ccc46846b08da3974cbd853280b3001411081f704225e0c0cb803b83862f9c01d87cf0401015638f83cf000a0de467a8ccf03a60b240a882750265004e1e7800500aa01642d3801319e9016638f8221281e23d445c8cf103361c7ca0788f5117233c497c81c52b5e05e202ac60729de08e2026d4c103b9002e0058047800a01ea009d22d1165002e002800b0bd2) (q (ReplayFast.packedGroup 6 0x4004808904da01aa008c001000a06e400180070022027c04e80c70026005400b81eb01da13545468019017e390c00f806b0a4e088200fc001001202240dc80c7000a06b401f8021120a3c543ff83dd034e01ac31a8efc803304ec2938a9c802f000400480891e6a3a741c48097043243040b290e6802b000400880130372027c06380e1000e19a40b98181043601d40f58a8f257e2b12009c00101c2001c33480090ace53943798181043607ac8d14011800206e4008811b307202ba008c001000a06e40da81ad0006002400380e10026127c00840138002021409e80a115b2656c00888ed094646cc01f819a8023159c0648595157a068c44e889b078a1f148d9937d0dce1eb2007c00101120b2c166856703e2077c0ed9413019223cc47b849f095a229c3e38085027a164c30380a1030e145c5f38f712c0616ea003c005038e01dc00780070225003e0e380e105f22254c4b844a800f0044001800700020024007807d01ee0464c1d822a800f00440708007000614342968b9f01da4db2008c00714aa11f2007c001001233d42d38379037e0c0436e803704a6085c0b29578800f00040a4800f04c25fac0088013079e001c48188ff10ea476ca9c8b1f038e038418994170055004e00980112fd603840e38655002a458436f86ca802b4dc40e386550dbe3c540488b1e80270004004801104c20c4c3c7809f00260104ac483ef236e2edcae840138002027c13080eb02420644ae84011afd601dc0e3400f80020524239800100121e3c0e380e127da00443628007120621d40098085022a03bc04e94e524ca2b9c0ce800f016256644f598cf088a01748c684c101da1d6426a83df0a1604a40188d0d07c1004e000809b27da03840e386c5000e2404453890310ea002404483130c0e004c04380d5013a0ad44f59643001e17ec3a0949b002a5b4c27784a3095a08642f7862325c21c8c28b875e802b17ec79490e122ee04d40688219052a00e421787230ebe145cace40138002114cc1c959903720674ac180a7006e072c1b38347060e01cc0124011800202aa007c613282e15ba005c71f0b7e46e2003c1c728f64aa42f74003829200060008003008d0006001800f000208d404a80068003003c003801501c2158c000800b0006001411780e3236a04ca007c00b001e01bc0358003000e001411080570225003e0058003000e0014a3a822100d500060009205000d00060018001037a02b40b540018006001c00a823b002200040078007002a0384002800b00060544099825110c900461e785a7000e0e3c1f1817102fe05f4003801501c20e3c14784b12c96451c88091252036192c747400f828a001a005c00b0026001c01180030022003c1e7961d262e047c03f80d90372081c31780170386007c0b64017ac96001c52a85a719ea07949d894ad03d605f4744400f800e008c3a6800f0166005c52a805303d60794b2584431d11005e008800f01660a0c0e98007004606e41f483bf01c2001433d80030032009c01494b1002e079a014c007004603840028003038207a409881d6804f02cc0dc878f004e592c07a40178cf61c9c3cb8cf3279d003e003802301c2159c002867b0006005c288862f06f6003cc7a8019838a07f4bed81fe802f001c01180e10ace00140018019002e0df431693b08033001ca3a821f000e008c0708385000a19ec0018019003e00ec0a18607001e0aa200fc007004611fc0704011800e008c07085670e9a0e14002867b00060b2400082df05da0ba410f862f0022049c045801f0ef6326400c803b0c1265a200fc007070a008c070856705be0bb4174862f0022049c00280030c5a4ec400b4011a4a6004400082e3093a19ac579401ba75656ec06183290309004e00180e68017001c005856700460382005c4e1000e004c67a81d30016639c303806f2761004e00980050006005e0b58133142a038a009c003000e0b7c1c280d9079e4c5c00f820d067a05f40c0816902d5002e001800700a6058a001c0030016161c003801301260082009c017001612c400185670d3e001c009801b019a629a00dc0030016232c46487c523664df4373926e802f002c2588003002e19ec00383bf00de64f462488ff0c0e1f149be871d2489005e00b811300360efc005993d11fe1f1448188b90006001c014872d0ace4df4373829a8053001c52a838500360efc005993d11fe1f1448188b910d6000c00084e10d3e001c3ad85670962120ca9d995b1226479c9b98223130a06bc0d883028037000c005801b0b0e024c003401b80161a7c010993d120622e4014801b0592629a014c00b096206b4005802100061a7c2b391e680430f1c026401b9a56001a009c1ad23cd000e005802f327a240c45c8305000601bc009877d000d000e0028033000e1d2c005802f327a240c45c887510d6161c34f867d0962629c001964b0036157c328847309aa1b7c121843b08fa28aca5d845b2ab615ec70c826d090a104c2ad83ff0059006e0038013001600bcc9e8903117254ec30384b111fe476c34f93730a22643403c801b00521b7c23e400384c2001c009800b005e64f448188b92a76181c34f98a7044e12c433e803309c224143ff87c7120220cc43a886b0eb600f42ca85970042000c28884410c2e0fdc23e843b034a64340a182fb282e116c05d815b2b4e) (ReplayFast.packedGroup 5 0xd9c00186070e4e005ca908019195a2d8c1878afe80331d0439384cb2add005e0018313002e052cb2f8bd9187e2ccc3a089f4802700040038011047a02d40de85b30016029400a8313000611540808511000a0d9c30381c704421a1c00981cd03ea08042b2873d07c9004e00080070c0e000c0088367062608f400281bd016a16cc28884550202005400580a50132034c00480fd0d36071c1188013003206640b0819e803300040038607000600441b38313047a00140de80b50b66144422a8101002a002c052809901a6002407e869b038e08c400982fb003207540fd82050e7a09a200cc001000e181c001801106ce0c4c11e8005037a02d42d9851108aa040400a800b014a0264069800901fa1a6c0e382310026088400c81ed039e1cf43b288e123b660b200cc0070002181c001801106ce0c4c11e8005037a02d42d9851108aa040400a800b014a0264069800901fa1a6c0e3823102c2004e0e3821503e2083c0fe81e7163e2f9c39e868908be09042db87d6801700040038313002208f40de80b50b6611540808005045200040038011047a02d400181bd0b6656a409c800908aa063433b801502020014009800b15b2006457684cb0bee2af454a85651c81002e00080070006004411e8005037a02d42d9845502020054004818d0cee56a409c801306ce181c00f83b3143a341c26d800b16b5007e00a8003000a181c00c8bfb181209542f440198002001c0018011047a00140de80b50b66115408080150012063433b95a90272004c3558bb2802700441b380030c0e0c4c00b80130c0a2f640a5800a8027001c00181bd0c0e004c50e873b1871005e27a8ac515622a2c5668565175500560038001011d004e00381bd0c0e0ecc7318a1d165d004602a8006801f071c22585cd13ea11ca003c0010012003c1f480e1000e004400983bf325251ea009c013001e000c003803700d60ed41bc8b9e8027004c001800517d5004e008800f000e038400080090ace1a1c8528b16802300440008013000e01ac00a8395076a08840e280ab03d2001c1c980e0802b0014000806b0026001c070822103fa02ac03440138006001c0088b9f00d60ed41dc81f127da068a008c04b001f001c00780cb002200140d6800301c201ac1db81fd03e2128c064400f8022000c00380e10026005403580010012022413683b70d12098400281b9036a06b42b3810d001e01940108b16802b001c00284170021004e00380050022105c000869b0cd200240708003000e00140448011002602fc14b8015255622c447f986917b10056002835f03f9004e0dc80c700223cd40f580131c8605cc0c0821a8027))) (q (ReplayFast.packedGroup 3 0xc4c008800b001a0014001873b001d000e00180050069004e1898011001611cc006c00700020024044823d016a06f413080af019e040420e94e506860d14041842d0212113c00d817b03063b6c7588831003a24b401c948a8017001c0008009002208f405a8003000a06f42d9851108aa040400a800b0132029407e80d30d36004c00686870d1600642fb851b09da1d0400f94952fdd003610a80030c0e005c09680190b6e1d04010801f11ce003445f81550c0900862fb85e913ea168200fc01106ce181c3918764801b1d0447388df116a5dd48d9887702aa003414c8b1e80330c4c10585ab17ce607c30940178022) (q (ReplayFast.packedGroup 2 0x24345cf808f0b824e942754011800605ac007c00b11d6001a006c00b000e23ac001847c801306f400340038002001c00481bd000600da005c0010011000e0038001000600161c18381016a0212001c0110706000400381bd0016000c09f81c68007001c000800b037a04fc0008007001206f498b85cd0026) (ReplayFast.packedGroup 0 0x480370002001c00580050006003c0008007002200341b386070292)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36676 : (runProg 6 (evenMask 217) (s36676,get4 s36676 0) p36676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h38 h42 h47 h64 h78 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36676 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,Z7334,(R u1 Z4 1)⟩,⟨(R Z942 u27 27),(R (R Z4568 u42 42) u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u38 Z1718 38),Z5568,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2662,Z6622,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z169 68),Z3725,(R Z7480 u47 47),(R u68 Z169 68)⟩,⟨Z1115,Z4724,Z1115,Z1115⟩,⟨(R u38 Z1945 38),(R (R Z5778 u42 42) u106 106),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u53 Z2758 53),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3883,Z7674,(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5185,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2234,(R (R Z6028 u64 64) u128 128),Z2234,Z2234⟩,⟨(R u121 Z2932 121),(R Z6995 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4288,(R (R Z7817 u64 64) u128 128),(R u78 Z693 78)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5336,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6306,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3105,(R (R Z7162 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3531,(R (R Z7391 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),(R (R Z4588 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,(R (R (R Z5711 u42 42) u103 103) u106 106),Z1805,Z1805⟩,⟨Z2694,(R (R Z6672 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z213 65),Z3763,Z7520,(R u65 Z213 65)⟩,⟨Z1151,Z5080,Z1151,Z1151⟩,⟨(R u38 Z2031 38),Z5814,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u53 Z2809 53),Z6895,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4149 u42 42) u106 106),(R Z7715 u47 47),(R Z490 u106 106)⟩,⟨Z1310,Z5227,Z1310,Z1310⟩,⟨Z2273,(R Z6092 u47 47),Z2273,Z2273⟩,⟨(R u57 Z2948 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4379 u103 103),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u15 Z719 15)⟩,⟨Z1472,(R (R Z5380 u42 42) u106 106),Z1472,Z1472⟩,⟨Z2487,(R Z6362 u94 94),Z2487,Z2487⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7187 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3586,(R Z7424 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),Z4640,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),(R Z5745 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2714,(R Z6728 u47 47),Z2714,Z2714⟩⟩,⟨⟨Z304,Z3806,(R (R (R Z7565 u47 47) u64 64) u128 128),Z304⟩,⟨Z1178,Z5114,Z1178,Z1178⟩,⟨(R (R Z2079 u102 102) u103 103),Z5845,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z2878,Z6919,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4214 u42 42) u106 106),(R (R Z7751 u47 47) u94 94),(R u4 Z566 4)⟩,⟨(R u91 Z1370 91),(R (R Z5273 u42 42) u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2318 u47 47),(R (R Z6166 u64 64) u128 128),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u57 Z3010 57),(R Z7065 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4513 u42 42) u103 103) u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u15 Z1567 15),Z5408,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6454 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3323,Z7244,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3642,(R Z7451 u94 94),(R u4 Z153 4)⟩,⟨Z1076,Z4696,Z1076,Z1076⟩,⟨(R u53 Z1888 53),(R (R Z5762 u42 42) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2740 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3859,(R (R Z7622 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1212,(R (R Z5155 u42 42) u106 106),Z1212,Z1212⟩,⟨Z2189,Z5872,Z2189,Z2189⟩,⟨(R Z2909 u128 128),Z6940,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z619,Z4248,(R (R Z7786 u64 64) u128 128),Z619⟩,⟨(R u91 Z1391 91),Z5303,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u38 Z2350 38),Z6242,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3074 u64 64),(R (R Z7106 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z895,(R Z4545 u103 103),Z895,Z895⟩,⟨(R u96 Z1649 96),(R (R Z5543 u42 42) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2610,(R (R Z6530 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3382,(R (R Z7286 u64 64) u128 128),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3477,(R (R Z7359 u47 47) u94 94),(R u1 Z12 1)⟩,⟨(R u91 Z952 91),(R (R Z4574 u42 42) u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5574,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2667,Z6638,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z173 68),Z3730,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R Z1126 u94 94),Z5059,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u38 Z1949 38),(R (R Z5782 u42 42) u106 106),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u53 Z2762 53),(R Z6860 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3910,(R (R Z7684 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5191,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2238,Z6041,Z2238,Z2238⟩,⟨(R u121 Z2936 121),Z7002,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4294,(R (R Z7826 u64 64) u128 128),(R (R u78 Z701 78) u94 94)⟩,⟨(R u91 Z1430 91),(R Z5365 u103 103),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2465,Z6322,Z2465,Z2465⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,(R (R Z7397 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z4605,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1816 u103 103),(R (R (R Z5716 u42 42) u103 103) u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2698,Z6682,Z2698,Z2698⟩⟩,⟨⟨Z225,Z3780,(R Z7527 u94 94),Z225⟩,⟨Z1156,Z5084,Z1156,Z1156⟩,⟨Z2035,Z5827,Z2035,Z2035⟩,⟨(R u53 Z2819 53),Z6904,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u91 Z535 91),Z4168,(R Z7724 u47 47),(R u91 Z535 91)⟩,⟨Z1317,(R (R (R Z5258 u42 42) u103 103) u106 106),Z1317,Z1317⟩,⟨Z2278,Z6102,Z2278,Z2278⟩,⟨(R u57 Z2955 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z4384 u42 42) u106 106),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R Z1495 u94 94),Z5393,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2495,Z6378,Z2495,Z2495⟩,⟨(R (R Z3232 u47 47) u64 64),Z7193,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3594,Z7429,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1039 53),Z4660,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1854 68),(R Z5749 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2718,(R Z6738 u94 94),Z2718,Z2718⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3826,Z7576,(R (R Z333 u79 79) u103 103)⟩,⟨Z1182,(R Z5142 u103 103),Z1182,Z1182⟩,⟨Z2083,Z5855,Z2083,Z2083⟩,⟨(R Z2883 u64 64),Z6926,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4228,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u68 Z581 68)⟩,⟨(R u91 Z1375 91),Z5281,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2322,Z6178,Z2322,Z2322⟩,⟨(R u121 Z3027 121),Z7071,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4524 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5412,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2576,Z6474,Z2576,Z2576⟩,⟨Z3339,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3671,Z7457,(R u4 Z157 4)⟩,⟨Z1087,Z4709,Z1087,Z1087⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z5766 u42 42) u106 106),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u117 Z2744 117),(R Z6803 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3866,(R (R Z7632 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u96 Z1219 96),Z5167,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2211 u47 47),Z5970,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u57 Z2916 57),Z6944,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4258,(R (R Z7793 u64 64) u128 128),(R u78 Z634 78)⟩,⟨Z1409,Z5307,Z1409,Z1409⟩,⟨Z2377,Z6278,Z2377,Z2377⟩,⟨Z3087,(R (R Z7127 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z903,(R Z4552 u103 103),Z903,Z903⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z5547 u42 42) u106 106),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2620,(R Z6546 u94 94),Z2620,Z2620⟩,⟨Z3415,(R (R Z7292 u64 64) u128 128),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,(R Z7367 u47 47),(R u1 Z17 1)⟩,⟨(R u91 Z961 91),(R (R Z4580 u42 42) u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5582,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2671,(R (R Z6650 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z180 1),Z3737,Z7501,(R u1 Z180 1)⟩,⟨Z1132,Z5068,Z1132,Z1132⟩,⟨Z1990,(R (R Z5786 u42 42) u106 106),Z1990,Z1990⟩,⟨(R u117 Z2783 117),(R Z6871 u47 47),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4125,(R Z7693 u94 94),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R (R Z5198 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z6054,Z2242,Z2242⟩,⟨(R u121 Z2940 121),(R Z7006 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4299,(R Z7834 u47 47),(R u15 Z706 15)⟩,⟨(R u96 Z1438 96),(R Z5372 u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6340 u47 47),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7176,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R Z7408 u47 47),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z4623,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),(R Z5731 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2703,(R (R Z6698 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R u78 Z262 78),Z3786,Z7537,(R u78 Z262 78)⟩,⟨Z1162,(R Z5104 u103 103),Z1162,Z1162⟩,⟨(R u38 Z2044 38),Z5831,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u117 Z2833 117),Z6909,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4180,(R (R Z7732 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1330,(R Z5264 u103 103),Z1330,Z1330⟩,⟨(R Z2290 u106 106),Z6126,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2977 121),(R Z7031 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z767 15),Z4400,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1499,Z5399,Z1499,Z1499⟩,⟨(R Z2505 u128 128),Z6402,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R Z3237 u47 47),Z7198,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3601,Z7438,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),Z4678,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1862 68),(R (R Z5753 u42 42) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),(R Z6761 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3830,(R (R Z7594 u47 47) u94 94),(R u4 Z340 4)⟩,⟨Z1189,(R Z5147 u103 103),Z1189,Z1189⟩,⟨(R u57 Z2100 57),Z5861,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2895,Z6930,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z589 68),Z4236,(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R u68 Z589 68)⟩,⟨(R u91 Z1381 91),Z5290,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2334,Z6210,Z2334,Z2334⟩,⟨(R u121 Z3037 121),(R Z7079 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z859,(R Z4532 u103 103),Z859,Z859⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5534 u103 103),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2598,(R (R Z6490 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3353,(R Z7262 u47 47),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3682,Z7464,(R u68 Z161 68)⟩,⟨Z1092,Z4715,Z1092,Z1092⟩,⟨(R u38 Z1931 38),(R (R Z5770 u42 42) u106 106),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u117 Z2750 117),(R Z6826 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3875,(R (R Z7649 u47 47) u94 94),(R u68 Z378 68)⟩,⟨Z1224,Z5171,Z1224,Z1224⟩,⟨Z2219,Z5986,Z2219,Z2219⟩,⟨(R u57 Z2921 57),Z6960,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4273 u42 42) u106 106),(R Z7800 u47 47),(R u78 Z679 78)⟩,⟨(R (R Z1417 u27 27) u32 32),Z5311,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6292 u64 64) u128 128),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3094,(R Z7135 u94 94),Z3094,Z3094⟩⟩,⟨⟨Z914,(R (R Z4558 u42 42) u106 106),Z914,Z914⟩,⟨(R u65 Z1689 65),Z5553,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2639,Z2639⟩,⟨Z3422,Z7301,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z7383,(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R (R Z4584 u42 42) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,Z5586,Z1789,Z1789⟩,⟨Z2683,(R Z6661 u47 47),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z206 65),Z3756,Z7510,(R u65 Z206 65)⟩,⟨Z1140,Z5072,Z1140,Z1140⟩,⟨(R Z2001 u47 47),Z5794,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2805 u102 102),(R Z6878 u47 47),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4133,(R (R Z7704 u64 64) u128 128),(R (R Z462 u14 14) u42 42)⟩,⟨Z1299,Z5205,Z1299,Z1299⟩,⟨(R Z2264 u42 42),Z6078,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2944 121),(R Z7013 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4306,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u15 Z711 15)⟩,⟨Z1450,(R (R Z5376 u42 42) u106 106),Z1450,Z1450⟩,⟨Z2481,(R (R Z6348 u64 64) u128 128),Z2481,Z2481⟩,⟨(R Z3181 u64 64),Z7183,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3581,(R Z7420 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),Z4632,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),(R Z5740 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2707,(R (R Z6710 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u15 Z289 15),Z3799,(R (R Z7551 u64 64) u128 128),(R u15 Z289 15)⟩,⟨Z1172,Z5109,Z1172,Z1172⟩,⟨Z2073,Z5835,Z2073,Z2073⟩,⟨(R u117 Z2845 117),(R Z6914 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4190,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u4 Z560 4)⟩,⟨Z1338,(R (R Z5268 u42 42) u106 106),Z1338,Z1338⟩,⟨(R Z2294 u106 106),Z6142,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z2999,Z7038,Z2999,Z2999⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4414,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1518,Z5404,Z1518,Z1518⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6426,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3260 u128 128),Z7216,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3632,(R Z7444 u94 94),(R u4 Z146 4)⟩,⟨(R u117 Z1065 117),Z4686,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1871,(R (R Z5758 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u53 Z2736 53),Z6785,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3837,(R Z7609 u47 47),(R u4 Z347 4)⟩,⟨(R Z1206 u32 32),(R (R Z5151 u42 42) u106 106),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2125 121),Z5867,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2904,Z6934,Z2904,Z2904⟩⟩,⟨⟨Z599,Z4240,(R Z7779 u47 47),Z599⟩,⟨(R u91 Z1387 91),Z5297,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2345,Z6226,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7086,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z885,(R Z4538 u103 103),Z885,Z885⟩,⟨(R u91 Z1597 91),(R Z5539 u103 103),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2606,Z6506,Z2606,Z2606⟩,⟨Z3373,(R (R Z7277 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3691,Z7474,(R u68 Z165 68)⟩,⟨Z1100,Z4720,Z1100,Z1100⟩,⟨(R u38 Z1938 38),(R (R Z5774 u42 42) u106 106),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u53 Z2754 53),Z6832,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3879,(R (R Z7659 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1235,Z5181,Z1235,Z1235⟩,⟨Z2224,Z6006,Z2224,Z2224⟩,⟨(R u57 Z2928 57),Z6976,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4280,(R (R Z7811 u64 64) u128 128),(R u78 Z685 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5331,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2439,Z6298,Z2439,Z2439⟩,⟨(R Z3101 u128 128),Z7146,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z924,(R (R Z4563 u42 42) u106 106),Z924,Z924⟩,⟨(R u65 Z1700 65),Z5562,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z6578,Z2658,Z2658⟩,⟨Z3428,(R (R Z7306 u64 64) u128 128),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3470,(R (R Z7342 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R Z943 u27 27),(R (R Z4569 u42 42) u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u38 Z1724 38),Z5570,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2663,(R (R Z6626 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z170 68),Z3726,(R (R Z7482 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R Z1123 u94 94),Z4726,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u38 Z1946 38),(R (R Z5779 u42 42) u106 106),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u53 (R u38 Z2759 38) 53),Z6850,(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3884,(R (R Z7677 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),Z5186,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,Z6030,Z2235,Z2235⟩,⟨(R u121 Z2933 121),(R (R Z6998 u47 47) u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4290,(R Z7820 u47 47),(R u78 Z696 78)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5337,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6310 u94 94),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7164 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3534,(R Z7392 u47 47),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z4589,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1813 u103 103),(R (R (R Z5713 u42 42) u103 103) u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2695,Z6674,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z214 65),Z3775,(R (R Z7521 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1153,Z5081,Z1153,Z1153⟩,⟨(R u38 Z2032 38),Z5816,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u53 Z2810 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z493,(R (R Z4150 u42 42) u106 106),(R (R Z7717 u64 64) u128 128),Z493⟩,⟨Z1312,Z5231,Z1312,Z1312⟩,⟨Z2274,Z6094,Z2274,Z2274⟩,⟨(R u57 Z2950 57),Z7022,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4380 u103 103),(R (R (R Z7850 u47 47) u64 64) u128 128),(R u15 Z722 15)⟩,⟨Z1473,(R (R Z5381 u42 42) u106 106),Z1473,Z1473⟩,⟨Z2489,(R Z6364 u94 94),Z2489,Z2489⟩,⟨(R (R Z3207 u94 94) u128 128),Z7189,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7425,Z88⟩,⟨(R u53 Z1032 53),Z4647,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1848 68),(R Z5746 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2715,(R (R Z6730 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R Z328 u79 79),Z3808,(R (R Z7566 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1179,(R (R (R Z5138 u42 42) u103 103) u106 106),Z1179,Z1179⟩,⟨(R (R Z2080 u102 102) u103 103),Z5848,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R Z2880 u64 64),Z6920,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4217,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u68 Z574 68)⟩,⟨(R u91 Z1372 91),(R (R Z5274 u42 42) u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2319 u47 47),(R (R Z6168 u64 64) u128 128),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u57 Z3011 57),(R (R Z7067 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4516 u42 42) u103 103) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,Z5409,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6456 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3327,(R (R Z7247 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3645,(R (R (R Z7452 u64 64) u94 94) u128 128),(R u4 Z154 4)⟩,⟨Z1077,Z4700,Z1077,Z1077⟩,⟨(R u53 Z1891 53),(R (R Z5763 u42 42) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2741 117),(R Z6796 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3860,(R Z7624 u47 47),(R u68 Z365 68)⟩,⟨(R u96 Z1213 96),(R (R Z5156 u42 42) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2191,Z5954,Z2191,Z2191⟩,⟨(R Z2910 u128 128),Z6941,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u78 Z631 78),Z4249,(R Z7788 u47 47),(R u78 Z631 78)⟩,⟨(R u91 Z1392 91),Z5304,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2351,Z6258,Z2351,Z2351⟩,⟨(R Z3075 u64 64),(R (R Z7117 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z897,(R Z4546 u103 103),Z897,Z897⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5544 u42 42) u106 106),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2611,(R (R Z6532 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3385,(R Z7287 u47 47),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3483,(R (R (R Z7361 u64 64) u94 94) u128 128),(R u1 Z13 1)⟩,⟨(R u91 Z954 91),(R (R Z4577 u42 42) u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1761 u102 102),Z5575,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2668,(R Z6642 u47 47),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z174 68),Z3732,(R (R Z7488 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R Z1127 u94 94),(R Z5062 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u38 Z1950 38),(R (R Z5783 u42 42) u106 106),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u53 (R u38 Z2763 38) 53),(R (R Z6862 u64 64) u128 128),(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3970,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5192,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2239,Z6042,Z2239,Z2239⟩,⟨(R u121 Z2937 121),Z7003,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4296,(R (R Z7829 u64 64) u128 128),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 Z1431 96),(R Z5366 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2467,Z6326,Z2467,Z2467⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7172 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,Z7399,(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z4606,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1817 u103 103),(R Z5723 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2699,(R (R Z6686 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨Z228,Z3782,(R (R Z7528 u47 47) u94 94),Z228⟩,⟨Z1158,Z5085,Z1158,Z1158⟩,⟨Z2038,Z5828,Z2038,Z2038⟩,⟨(R u53 Z2820 53),Z6905,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4172,(R (R Z7726 u64 64) u128 128),(R Z541 u79 79)⟩,⟨Z1322,(R Z5260 u103 103),Z1322,Z1322⟩,⟨Z2285,Z6110,Z2285,Z2285⟩,⟨(R u121 Z2973 121),Z7027,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4385,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R Z1496 u94 94),Z5394,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2498,Z6382,Z2498,Z2498⟩,⟨(R Z3233 u64 64),Z7194,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3595,Z7432,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),Z4674,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1857 68),(R Z5750 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),Z6742,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z334,Z3827,(R (R Z7577 u64 64) u128 128),Z334⟩,⟨Z1183,(R Z5144 u103 103),Z1183,Z1183⟩,⟨(R u57 Z2095 57),Z5856,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2885 u64 64),Z6927,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4230,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u68 Z583 68)⟩,⟨(R u91 Z1377 91),Z5283,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2325,Z6186,Z2325,Z2325⟩,⟨(R u121 Z3028 121),(R Z7072 u94 94),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4528 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1581 96),Z5416,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2581,Z6478,Z2581,Z2581⟩,⟨Z3341,Z7259,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3675,(R Z7458 u47 47),(R u4 Z158 4)⟩,⟨Z1088,Z4711,Z1088,Z1088⟩,⟨(R u38 Z1926 38),(R (R Z5767 u42 42) u106 106),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u117 Z2745 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3868,Z7641,(R u68 Z372 68)⟩,⟨Z1221,Z5168,Z1221,Z1221⟩,⟨(R Z2215 u47 47),Z5974,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2917 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4270 u103 103),(R Z7794 u47 47),(R u78 Z635 78)⟩,⟨Z1410,Z5308,Z1410,Z1410⟩,⟨(R u78 Z2378 78),(R Z6284 u47 47),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3088,(R Z7128 u94 94),Z3088,Z3088⟩⟩,⟨⟨Z908,(R (R Z4553 u42 42) u106 106),Z908,Z908⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5548 u42 42) u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2623,(R Z6550 u94 94),Z2623,Z2623⟩,⟨Z3417,Z7294,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,Z7368,(R u1 Z18 1)⟩,⟨Z966,(R (R Z4581 u42 42) u106 106),Z966,Z966⟩,⟨Z1765,Z5583,Z1765,Z1765⟩,⟨Z2675,(R (R Z6652 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z181 1),Z3738,(R Z7502 u94 94),(R u1 Z181 1)⟩,⟨Z1134,Z5069,Z1134,Z1134⟩,⟨Z1996,(R (R Z5787 u42 42) u106 106),Z1996,Z1996⟩,⟨(R u117 Z2784 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z436,Z4126,(R (R Z7694 u47 47) u94 94),Z436⟩,⟨Z1288,Z5201,Z1288,Z1288⟩,⟨Z2248,(R Z6062 u94 94),Z2248,Z2248⟩,⟨(R u121 Z2941 121),Z7007,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4300,(R (R Z7836 u64 64) u128 128),(R u15 Z707 15)⟩,⟨(R u96 Z1439 96),(R (R Z5373 u42 42) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6341,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3158,Z7179,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3566,Z7409,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z4625,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),(R Z5734 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2704,(R (R Z6700 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u78 Z268 78),Z3787,(R (R Z7538 u64 64) u128 128),(R u78 Z268 78)⟩,⟨Z1163,(R (R Z5105 u42 42) u106 106),Z1163,Z1163⟩,⟨(R u38 Z2046 38),Z5832,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u117 Z2834 117),Z6910,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4182,(R Z7733 u94 94),(R u4 Z554 4)⟩,⟨(R Z1335 u94 94),(R Z5265 u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2291 u106 106),(R Z6130 u94 94),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2979 121),(R (R Z7033 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4406,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1505,Z5401,Z1505,Z1505⟩,⟨(R Z2506 u128 128),Z6406,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3257,(R Z7199 u47 47),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3603,(R Z7441 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),Z4679,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1863 68),(R (R Z5754 u42 42) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3831,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u4 Z341 4)⟩,⟨Z1192,(R (R Z5148 u42 42) u106 106),Z1192,Z1192⟩,⟨(R u57 Z2102 57),Z5862,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2897,(R (R Z6931 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z590 68),Z4237,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u68 Z590 68)⟩,⟨(R u91 Z1384 91),Z5291,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2336,Z6214,Z2336,Z2336⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7080,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z864,(R Z4534 u103 103),Z864,Z864⟩,⟨(R u96 Z1588 96),(R Z5535 u103 103),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2599,(R (R Z6492 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3355,Z7263,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3683,(R (R Z7467 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1093,Z4716,Z1093,Z1093⟩,⟨(R u38 Z1933 38),(R (R Z5771 u42 42) u106 106),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u117 Z2751 117),Z6827,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3876,(R Z7650 u94 94),(R u68 Z379 68)⟩,⟨(R u96 Z1226 96),Z5174,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2220,(R Z5990 u94 94),Z2220,Z2220⟩,⟨(R u57 Z2922 57),Z6965,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4274 u42 42) u106 106),(R (R Z7802 u64 64) u128 128),(R u78 Z680 78)⟩,⟨(R Z1418 u27 27),Z5312,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2428,Z6293,Z2428,Z2428⟩,⟨Z3098,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z915,(R (R Z4560 u42 42) u106 106),Z915,Z915⟩,⟨(R u65 Z1692 65),Z5555,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,(R (R (R Z6567 u64 64) u94 94) u128 128),Z2645,Z2645⟩,⟨Z3424,Z7302,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,Z7384,(R u65 Z23 65)⟩,⟨(R u4 Z978 4),(R (R Z4585 u42 42) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1793,(R (R (R Z5708 u42 42) u103 103) u106 106),Z1793,Z1793⟩,⟨Z2684,(R Z6662 u47 47),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z207 65),Z3758,(R (R Z7511 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1141,Z5074,Z1141,Z1141⟩,⟨(R Z2002 u47 47),Z5800,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2806,(R (R Z6880 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4134,Z7705,(R (R Z466 u14 14) u42 42)⟩,⟨Z1300,Z5206,Z1300,Z1300⟩,⟨(R Z2266 u42 42),Z6082,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2945 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4308,(R (R Z7842 u64 64) u128 128),(R u15 Z713 15)⟩,⟨Z1469,(R (R Z5377 u42 42) u106 106),Z1469,Z1469⟩,⟨Z2482,Z6350,Z2482,Z2482⟩,⟨(R Z3182 u64 64),Z7184,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3582,Z7421,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z4633,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),(R Z5741 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2709,Z6716,Z2709,Z2709⟩⟩,⟨⟨(R u15 Z290 15),Z3801,(R (R Z7556 u64 64) u128 128),(R u15 Z290 15)⟩,⟨Z1174,Z5111,Z1174,Z1174⟩,⟨Z2076,Z5836,Z2076,Z2076⟩,⟨(R u117 Z2847 117),Z6915,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4198,(R Z7742 u94 94),(R u4 Z561 4)⟩,⟨(R Z1339 u94 94),(R (R Z5269 u42 42) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2295,Z6150,Z2295,Z2295⟩,⟨(R u57 Z3000 57),Z7048,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4417,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5405,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6442,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3263,(R (R Z7226 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3633,(R Z7447 u94 94),(R u4 Z147 4)⟩,⟨(R u117 Z1067 117),Z4688,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 (R u38 Z1874 38) 53),(R (R Z5759 u42 42) u106 106),(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨(R u117 Z2737 117),Z6787,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3839,(R Z7615 u47 47),(R u4 Z351 4)⟩,⟨(R Z1207 u32 32),(R (R Z5152 u42 42) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2126 121),Z5868,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2906 u128 128),(R Z6936 u94 94),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z611 15),Z4243,(R (R Z7781 u64 64) u128 128),(R u15 Z611 15)⟩,⟨(R u91 Z1388 91),Z5300,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2346,(R (R Z6230 u64 64) u128 128),Z2346,Z2346⟩,⟨Z3052,Z7091,Z3052,Z3052⟩⟩,⟨⟨Z888,(R Z4540 u103 103),Z888,Z888⟩,⟨(R u96 Z1637 96),(R Z5540 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2607,Z6510,Z2607,Z2607⟩,⟨Z3375,Z7278,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3692,Z7475,(R u68 Z166 68)⟩,⟨Z1101,Z4721,Z1101,Z1101⟩,⟨(R u38 Z1939 38),(R (R Z5775 u42 42) u106 106),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u53 Z2755 53),Z6833,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3880,(R (R Z7666 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z5182,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2228,Z6014,Z2228,Z2228⟩,⟨(R u57 Z2929 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4282,(R Z7812 u47 47),(R u78 Z687 78)⟩,⟨(R u91 Z1422 91),Z5332,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2448 u103 103),Z6301,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3102,(R (R Z7151 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4564 u42 42) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1703 65),Z5563,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,(R Z6592 u47 47),Z2659,Z2659⟩,⟨Z3430,(R (R Z7319 u64 64) u128 128),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3471,(R Z7350 u47 47),(R u1 Z9 1)⟩,⟨(R u91 Z945 91),(R (R Z4570 u42 42) u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1736 u42 42),Z5571,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2665,(R (R Z6628 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z171 68),Z3727,(R Z7483 u47 47),(R u68 Z171 68)⟩,⟨(R Z1124 u94 94),Z4727,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u38 Z1947 38),(R (R Z5780 u42 42) u106 106),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u53 Z2760 53),(R Z6853 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3885,(R Z7679 u47 47),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),Z5189,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2236,Z6034,Z2236,Z2236⟩,⟨(R u121 Z2934 121),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4291,(R (R Z7822 u64 64) u128 128),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5339,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6317,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7166 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,(R Z7395 u47 47),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z4597,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1814 u103 103),(R (R (R Z5714 u42 42) u103 103) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2696,(R Z6678 u47 47),Z2696,Z2696⟩⟩,⟨⟨(R u65 Z218 65),Z3776,(R Z7522 u94 94),(R u65 Z218 65)⟩,⟨Z1154,Z5082,Z1154,Z1154⟩,⟨(R u38 Z2033 38),Z5824,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u53 Z2817 53),Z6901,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4151 u42 42) u106 106),Z7719,(R Z517 u27 27)⟩,⟨Z1313,Z5232,Z1313,Z1313⟩,⟨Z2275,(R (R Z6098 u64 64) u128 128),Z2275,Z2275⟩,⟨(R u57 Z2951 57),Z7023,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z4381 u42 42) u106 106),(R (R Z7851 u64 64) u128 128),(R (R u15 Z728 15) u47 47)⟩,⟨Z1485,Z5388,Z1485,Z1485⟩,⟨Z2491,Z6370,Z2491,Z2491⟩,⟨(R (R Z3208 u94 94) u128 128),Z7190,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3591,Z7426,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1036 53),Z4656,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1851 68),(R Z5747 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2716,Z6734,Z2716,Z2716⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3809,Z7567,(R (R Z329 u79 79) u103 103)⟩,⟨Z1180,(R Z5140 u103 103),Z1180,Z1180⟩,⟨(R Z2081 u103 103),Z5849,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2881 u64 64),Z6923,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4220,(R Z7754 u94 94),(R u68 Z577 68)⟩,⟨(R u91 Z1373 91),(R (R Z5275 u42 42) u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2320,Z6170,Z2320,Z2320⟩,⟨(R u57 Z3013 57),Z7068,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4520 u103 103),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u15 Z1569 15),Z5410,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2560,Z6466,Z2560,Z2560⟩,⟨Z3331,(R Z7248 u94 94),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3649,Z7455,(R u4 Z155 4)⟩,⟨Z1079,Z4704,Z1079,Z1079⟩,⟨(R u117 Z1914 117),(R (R Z5764 u42 42) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2742 117),Z6797,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3861,(R (R Z7626 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u96 Z1216 96),Z5163,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2198,Z5962,Z2198,Z2198⟩,⟨(R Z2911 u128 128),Z6942,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u78 Z632 78),Z4250,(R (R Z7790 u64 64) u128 128),(R u78 Z632 78)⟩,⟨(R u91 Z1393 91),Z5305,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u38 Z2356 38),Z6270,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3076,Z7119,Z3076,Z3076⟩⟩,⟨⟨Z899,(R Z4548 u103 103),Z899,Z899⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5545 u42 42) u106 106),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2613,(R Z6538 u94 94),Z2613,Z2613⟩,⟨Z3412,(R (R Z7289 u64 64) u128 128),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,Z7364,(R u1 Z15 1)⟩,⟨Z956,(R (R Z4578 u42 42) u106 106),Z956,Z956⟩,⟨(R Z1762 u106 106),Z5576,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2669,(R Z6644 u47 47),Z2669,Z2669⟩⟩,⟨⟨Z175,Z3733,Z7495,Z175⟩,⟨(R Z1128 u94 94),(R (R Z5063 u42 42) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1981,(R (R Z5784 u42 42) u106 106),Z1981,Z1981⟩,⟨(R u117 Z2780 117),(R Z6866 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4122,(R (R Z7687 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5194,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2240,Z6046,Z2240,Z2240⟩,⟨(R u121 Z2938 121),Z7004,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4297,(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 Z1432 96),(R Z5369 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2469,Z6330,Z2469,Z2469⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7173,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3548,Z7400,(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z4608,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,(R Z5728 u103 103),Z1818,Z1818⟩,⟨Z2700,(R (R Z6688 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u38 Z244 38),Z3783,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u38 Z244 38)⟩,⟨Z1160,Z5086,Z1160,Z1160⟩,⟨(R u38 Z2041 38),Z5829,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u53 Z2821 53),(R Z6907 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z546,Z4174,(R (R Z7729 u64 64) u128 128),Z546⟩,⟨Z1328,(R Z5261 u103 103),Z1328,Z1328⟩,⟨Z2287,Z6114,Z2287,Z2287⟩,⟨(R u121 Z2974 121),(R Z7028 u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z758,Z4395,Z758,Z758⟩,⟨(R Z1497 u94 94),Z5395,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2503 u128 128),Z6394,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7196,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3596,(R (R Z7433 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),Z4676,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1859 68),(R Z5751 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3828,Z7586,(R u4 Z335 4)⟩,⟨Z1185,(R Z5145 u103 103),Z1185,Z1185⟩,⟨(R u57 Z2097 57),Z5858,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2891,Z6928,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z586 68),Z4232,(R (R Z7763 u47 47) u94 94),(R u68 Z586 68)⟩,⟨(R u91 Z1378 91),Z5288,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2326,(R Z6194 u94 94),Z2326,Z2326⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7076,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4529 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1583 96),Z5417,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2582,Z6486,Z2582,Z2582⟩,⟨Z3351,Z7260,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3677,(R (R Z7460 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1090,Z4713,Z1090,Z1090⟩,⟨(R u38 Z1928 38),(R (R Z5768 u42 42) u106 106),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u117 Z2747 117),(R Z6815 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3873,(R (R Z7642 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u96 Z1222 96),Z5169,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2216,Z5978,Z2216,Z2216⟩,⟨(R u57 Z2918 57),Z6953,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z645,(R Z4271 u103 103),(R (R (R Z7795 u47 47) u64 64) u128 128),Z645⟩,⟨(R (R Z1415 u27 27) u32 32),Z5309,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u78 Z2384 78),Z6286,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3092,(R Z7133 u94 94),Z3092,Z3092⟩⟩,⟨⟨Z911,(R (R Z4556 u42 42) u106 106),Z911,Z911⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z5549 u42 42) u106 106),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2634,(R Z6562 u94 94),Z2634,Z2634⟩,⟨Z3418,Z7298,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R (R Z7369 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z970,(R (R Z4582 u42 42) u106 106),Z970,Z970⟩,⟨Z1773,Z5584,Z1773,Z1773⟩,⟨Z2677,Z6654,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z182 1),Z3739,Z7503,(R u1 Z182 1)⟩,⟨Z1135,Z5070,Z1135,Z1135⟩,⟨(R Z1998 u47 47),(R (R Z5788 u42 42) u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2786 117),(R Z6875 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z440,Z4127,(R (R (R Z7696 u64 64) u94 94) u128 128),Z440⟩,⟨Z1289,Z5202,Z1289,Z1289⟩,⟨Z2259,Z6074,Z2259,Z2259⟩,⟨(R u121 Z2942 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4302,(R Z7837 u47 47),(R u15 Z708 15)⟩,⟨Z1447,(R (R Z5374 u42 42) u106 106),Z1447,Z1447⟩,⟨(R (R Z2478 u47 47) u64 64),Z6342,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R Z3179 u64 64),Z7180,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3568,(R (R Z7410 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z4626,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),(R Z5736 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2705,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R Z277 u102 102),Z3789,Z7540,(R Z277 u102 102)⟩,⟨Z1165,Z5107,Z1165,Z1165⟩,⟨Z2047,Z5833,Z2047,Z2047⟩,⟨(R u117 Z2836 117),Z6911,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4185,(R (R Z7738 u47 47) u94 94),(R u4 Z555 4)⟩,⟨(R Z1336 u94 94),(R Z5266 u103 103),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2292 u106 106),Z6134,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2981 121),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4408,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1507,Z5402,Z1507,Z1507⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6410 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3258 u128 128),(R (R Z7201 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3613,Z7442,(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),Z4680,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),(R (R Z5755 u42 42) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3832,(R Z7602 u47 47),(R u4 Z345 4)⟩,⟨Z1195,(R (R Z5149 u42 42) u106 106),Z1195,Z1195⟩,⟨(R u121 Z2121 121),Z5864,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2898,Z6932,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z592 68),Z4238,(R Z7773 u47 47),(R u68 Z592 68)⟩,⟨(R u91 Z1385 91),Z5294,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2342,Z6218,Z2342,Z2342⟩,⟨(R u121 Z3039 121),(R (R Z7081 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z873,(R Z4536 u103 103),Z873,Z873⟩,⟨(R u91 Z1590 91),(R Z5536 u103 103),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2601,(R Z6494 u94 94),Z2601,Z2601⟩,⟨Z3357,(R (R Z7264 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3684,(R Z7471 u47 47),(R u68 Z163 68)⟩,⟨Z1098,Z4717,Z1098,Z1098⟩,⟨(R u38 Z1935 38),(R (R Z5772 u42 42) u106 106),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u117 Z2752 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z384,Z3877,(R (R (R Z7651 u64 64) u94 94) u128 128),Z384⟩,⟨(R u96 Z1228 96),Z5176,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2221,Z5994,Z2221,Z2221⟩,⟨(R u57 Z2926 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4275 u42 42) u106 106),(R Z7805 u47 47),(R u78 Z682 78)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5329 u103 103),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2430,Z6294,Z2430,Z2430⟩,⟨(R Z3099 u128 128),(R Z7142 u47 47),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z916,(R (R Z4561 u42 42) u106 106),Z916,Z916⟩,⟨(R u65 Z1694 65),Z5557,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2646,Z2646⟩,⟨Z3425,Z7303,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,(R (R Z7387 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R (R Z4586 u42 42) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1794,(R (R (R Z5709 u42 42) u103 103) u106 106),Z1794,Z1794⟩,⟨Z2691,Z6666,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z208 65),Z3759,Z7513,(R u65 Z208 65)⟩,⟨Z1146,(R Z5077 u103 103),Z1146,Z1146⟩,⟨(R Z2003 u47 47),Z5809,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2807 53),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4135,Z7706,(R u78 Z472 78)⟩,⟨Z1302,Z5207,Z1302,Z1302⟩,⟨Z2267,Z6086,Z2267,Z2267⟩,⟨Z2946,Z7016,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z716 15),Z4310,(R Z7843 u47 47),(R u15 Z716 15)⟩,⟨Z1470,(R (R Z5378 u42 42) u106 106),Z1470,Z1470⟩,⟨Z2484,Z6354,Z2484,Z2484⟩,⟨Z3183,(R Z7185 u47 47),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3583,(R (R Z7422 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z4634,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),(R Z5742 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2710,Z6722,Z2710,Z2710⟩⟩,⟨⟨(R u15 Z296 15),Z3803,(R Z7558 u47 47),(R u15 Z296 15)⟩,⟨Z1176,Z5112,Z1176,Z1176⟩,⟨(R (R Z2077 u102 102) u103 103),Z5837,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R Z2857 u103 103),(R (R Z6916 u64 64) u128 128),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z563 4),Z4200,(R Z7746 u94 94),(R u4 Z563 4)⟩,⟨(R Z1340 u94 94),(R (R Z5270 u42 42) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2302,(R Z6158 u47 47),Z2302,Z2302⟩,⟨(R u57 Z3001 57),(R Z7050 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4418,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5406,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6446 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3317,Z7229,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3637,(R Z7449 u94 94),(R u4 Z150 4)⟩,⟨(R u117 Z1069 117),Z4689,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R (R Z5760 u42 42) u106 106),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u117 Z2738 117),Z6789,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3854,(R (R Z7617 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R Z1208 u32 32),(R (R Z5153 u42 42) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2128 121),Z5869,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2907 u128 128),Z6937,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z615 15),Z4244,Z7782,(R u15 Z615 15)⟩,⟨(R u91 Z1389 91),Z5301,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2347,(R (R Z6232 u64 64) u128 128),Z2347,Z2347⟩,⟨Z3072,Z7093,Z3072,Z3072⟩⟩,⟨⟨Z890,(R Z4542 u103 103),Z890,Z890⟩,⟨(R u96 Z1638 96),(R Z5541 u103 103),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2608,Z6514,Z2608,Z2608⟩,⟨Z3376,(R (R Z7282 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3719,(R Z7476 u47 47),(R u68 Z167 68)⟩,⟨Z1103,Z4722,Z1103,Z1103⟩,⟨(R u38 Z1941 38),(R (R Z5776 u42 42) u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u53 (R u38 Z2756 38) 53),(R (R Z6838 u64 64) u128 128),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3881,(R Z7670 u47 47),(R u1 Z396 1)⟩,⟨(R u57 Z1253 57),Z5183,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2230,Z6022,Z2230,Z2230⟩,⟨(R u121 Z2930 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4284,(R (R Z7814 u64 64) u128 128),(R u78 Z689 78)⟩,⟨(R u91 Z1423 91),Z5333,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6302,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R Z3103 u128 128),(R Z7155 u47 47),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z940,(R (R Z4565 u42 42) u106 106),Z940,Z940⟩,⟨Z1706,Z5564,Z1706,Z1706⟩,⟨Z2660,Z6602,Z2660,Z2660⟩,⟨Z3462,(R Z7329 u47 47),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3472,(R (R Z7352 u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R u91 Z948 91),(R (R Z4572 u42 42) u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1741,Z5573,Z1741,Z1741⟩,⟨Z2666,Z6634,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z172 68),Z3729,(R (R Z7485 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1125,Z5057,Z1125,Z1125⟩,⟨(R u38 Z1948 38),(R (R Z5781 u42 42) u106 106),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u53 (R u38 Z2761 38) 53),(R (R Z6855 u64 64) u128 128),(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3886,(R (R Z7681 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),Z5190,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2237,Z6038,Z2237,Z2237⟩,⟨(R u121 Z2935 121),Z7001,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4292,(R Z7824 u47 47),(R u78 Z700 78)⟩,⟨(R u91 Z1429 91),(R (R (R Z5363 u42 42) u103 103) u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2454,Z6318,Z2454,Z2454⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7169 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3543,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z4604,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1815,(R (R (R Z5715 u42 42) u103 103) u106 106),Z1815,Z1815⟩,⟨Z2697,(R Z6680 u47 47),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z219 65),Z3778,(R Z7523 u94 94),(R u65 Z219 65)⟩,⟨Z1155,Z5083,Z1155,Z1155⟩,⟨(R u38 Z2034 38),Z5826,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u53 Z2818 53),Z6902,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u91 Z529 91),Z4166,(R (R Z7722 u64 64) u128 128),(R u91 Z529 91)⟩,⟨Z1316,Z5233,Z1316,Z1316⟩,⟨Z2276,(R (R Z6100 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u57 Z2953 57),(R Z7024 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z4382 u42 42) u106 106),(R (R (R Z7852 u47 47) u64 64) u128 128),(R (R u15 Z729 15) u47 47)⟩,⟨Z1487,Z5391,Z1487,Z1487⟩,⟨Z2493,Z6374,Z2493,Z2493⟩,⟨Z3211,(R Z7192 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3593,Z7428,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),Z4658,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),(R Z5748 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2717,Z6736,Z2717,Z2717⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3823,(R Z7575 u47 47),(R (R Z332 u79 79) u103 103)⟩,⟨Z1181,(R Z5141 u103 103),Z1181,Z1181⟩,⟨(R Z2082 u102 102),Z5852,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2882,Z6924,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z580 68),Z4221,(R Z7755 u94 94),(R u68 Z580 68)⟩,⟨(R u91 Z1374 91),(R (R Z5276 u42 42) u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2321 u47 47),Z6174,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 Z3026 121),Z7070,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z833,(R Z4521 u103 103),Z833,Z833⟩,⟨(R u15 Z1573 15),Z5411,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2573,Z6470,Z2573,Z2573⟩,⟨Z3337,(R (R Z7254 u47 47) u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3651,Z7456,(R u4 Z156 4)⟩,⟨Z1081,Z4706,Z1081,Z1081⟩,⟨(R u117 Z1917 117),(R (R Z5765 u42 42) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2743 117),Z6800,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3862,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u96 Z1217 96),Z5165,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2210 u47 47),Z5966,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2914 57),(R Z6943 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4252,(R Z7791 u47 47),(R u78 Z633 78)⟩,⟨Z1394,Z5306,Z1394,Z1394⟩,⟨(R u38 Z2362 38),Z6274,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3086,Z7124,Z3086,Z3086⟩⟩,⟨⟨Z901,(R Z4549 u103 103),Z901,Z901⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z5546 u42 42) u106 106),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2618,(R Z6542 u94 94),Z2618,Z2618⟩,⟨Z3413,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,Z7365,(R u1 Z16 1)⟩,⟨(R u91 Z958 91),(R (R Z4579 u42 42) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5577,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2670,Z6646,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z176 1),Z3735,(R (R Z7500 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1129,Z5065,Z1129,Z1129⟩,⟨Z1984,(R (R Z5785 u42 42) u106 106),Z1984,Z1984⟩,⟨(R u117 Z2781 117),Z6870,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4124,(R Z7688 u94 94),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5197 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,Z6050,Z2241,Z2241⟩,⟨(R u121 Z2939 121),Z7005,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4298,(R (R Z7832 u64 64) u128 128),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 Z1433 96),(R Z5371 u103 103),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2472,Z6334,Z2472,Z2472⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7175,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,(R Z7401 u94 94),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z4616,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),(R Z5730 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2701,(R Z6690 u47 47),Z2701,Z2701⟩⟩,⟨⟨(R Z249 u14 14),Z3784,(R Z7536 u47 47),(R Z249 u14 14)⟩,⟨Z1161,Z5087,Z1161,Z1161⟩,⟨(R u38 Z2042 38),Z5830,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u53 Z2822 53),Z6908,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4176,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1329,(R Z5262 u103 103),Z1329,Z1329⟩,⟨(R Z2289 u106 106),Z6122,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2976 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z765 15),Z4398,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1498 u94 94),Z5396,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2504 u128 128),(R (R Z6398 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7197,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3598,(R Z7434 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),Z4677,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1860 68),(R Z5752 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),Z6755,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3829,(R (R Z7587 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1186,(R Z5146 u103 103),Z1186,Z1186⟩,⟨(R u57 Z2099 57),Z5860,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2892,(R Z6929 u47 47),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z587 68),Z4234,(R (R (R Z7765 u64 64) u94 94) u128 128),(R u68 Z587 68)⟩,⟨(R u91 Z1379 91),Z5289,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2330,Z6206,Z2330,Z2330⟩,⟨(R u121 Z3036 121),Z7077,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4530 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R (R Z5532 u42 42) u103 103) u106 106),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2585,(R (R Z6489 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3352,Z7261,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3680,Z7462,(R u68 Z160 68)⟩,⟨Z1091,Z4714,Z1091,Z1091⟩,⟨(R u38 Z1929 38),(R (R Z5769 u42 42) u106 106),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u117 Z2748 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3874,(R Z7648 u94 94),(R u68 Z377 68)⟩,⟨(R u96 Z1223 96),Z5170,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2217,Z5982,Z2217,Z2217⟩,⟨(R u57 Z2920 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4272 u103 103),(R (R Z7796 u64 64) u128 128),(R Z651 u79 79)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5310,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R u78 Z2390 78),(R (R Z6290 u64 64) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3093,(R (R Z7134 u47 47) u94 94),Z3093,Z3093⟩⟩,⟨⟨Z913,(R (R Z4557 u42 42) u106 106),Z913,Z913⟩,⟨(R u1 Z1663 1),(R (R Z5550 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2635,Z2635⟩,⟨Z3420,Z7299,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R Z7380 u47 47),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R (R Z4583 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,Z5585,Z1782,Z1782⟩,⟨Z2681,Z6658,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z202 65),Z3741,(R Z7509 u47 47),(R u65 Z202 65)⟩,⟨Z1137,Z5071,Z1137,Z1137⟩,⟨Z2000,Z5792,Z2000,Z2000⟩,⟨(R u117 Z2788 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4128,(R Z7702 u47 47),(R Z461 u14 14)⟩,⟨Z1290,Z5204,Z1290,Z1290⟩,⟨Z2261,Z6077,Z2261,Z2261⟩,⟨(R u121 Z2943 121),Z7010,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4305,(R (R Z7839 u64 64) u128 128),(R u15 Z710 15)⟩,⟨Z1449,(R (R Z5375 u42 42) u106 106),Z1449,Z1449⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6346 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R Z3180 u64 64),Z7182,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3570,Z7412,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),Z4628,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),(R Z5737 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2706,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨Z281,Z3791,(R Z7549 u47 47),Z281⟩,⟨Z1166,Z5108,Z1166,Z1166⟩,⟨Z2055,Z5834,Z2055,Z2055⟩,⟨(R u117 Z2843 117),Z6913,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4187,(R Z7739 u94 94),(R u4 Z557 4)⟩,⟨(R Z1337 u94 94),(R Z5267 u103 103),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2293,Z6140,Z2293,Z2293⟩,⟨(R Z2998 u106 106),(R (R Z7036 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u78 Z797 78),Z4412,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1509,Z5403,Z1509,Z1509⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6422,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3259 u128 128),(R (R Z7214 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3620,(R (R Z7443 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u117 Z1064 117),Z4684,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1865,(R (R Z5757 u42 42) u106 106),Z1865,Z1865⟩,⟨(R u53 Z2735 53),Z6784,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3833,(R (R Z7604 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R Z1203 u32 32),(R (R Z5150 u42 42) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2123 121),Z5866,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2901,Z6933,Z2901,Z2901⟩⟩,⟨⟨Z595,Z4239,(R (R Z7775 u64 64) u128 128),Z595⟩,⟨(R u91 Z1386 91),Z5296,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2344,(R Z6222 u47 47),Z2344,Z2344⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7083,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z882,(R Z4537 u103 103),Z882,Z882⟩,⟨(R u91 Z1592 91),(R Z5538 u103 103),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2602,Z6502,Z2602,Z2602⟩,⟨Z3359,(R (R Z7271 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3686,(R (R Z7473 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1099,Z4719,Z1099,Z1099⟩,⟨(R u38 Z1937 38),(R (R Z5773 u42 42) u106 106),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2753,Z6831,Z2753,Z2753⟩⟩,⟨⟨Z387,Z3878,(R Z7657 u47 47),Z387⟩,⟨Z1231,Z5179,Z1231,Z1231⟩,⟨Z2222,Z6002,Z2222,Z2222⟩,⟨(R u57 Z2927 57),Z6973,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4278,(R (R Z7807 u64 64) u128 128),(R u78 Z683 78)⟩,⟨(R Z1420 u32 32),(R (R Z5330 u42 42) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2433,Z6297,Z2433,Z2433⟩,⟨(R Z3100 u128 128),(R (R Z7144 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z917,(R (R Z4562 u42 42) u106 106),Z917,Z917⟩,⟨(R u65 Z1698 65),Z5560,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z6577,Z2649,Z2649⟩,⟨Z3427,(R Z7304 u47 47),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3530,(R Z7389 u47 47),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R (R Z4587 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1799,(R (R (R Z5710 u42 42) u103 103) u106 106),Z1799,Z1799⟩,⟨Z2693,(R (R Z6670 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z212 65),Z3762,Z7518,(R u65 Z212 65)⟩,⟨Z1147,(R (R Z5078 u42 42) u106 106),Z1147,Z1147⟩,⟨Z2030,Z5812,Z2030,Z2030⟩,⟨(R u53 Z2808 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4148 u103 103),Z7712,(R u78 Z478 78)⟩,⟨Z1305,(R (R Z5225 u42 42) u106 106),Z1305,Z1305⟩,⟨(R Z2268 u42 42),(R Z6089 u47 47),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z2947 57),(R Z7019 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4377 u103 103),(R (R Z7845 u64 64) u128 128),(R u15 Z717 15)⟩,⟨Z1471,(R (R Z5379 u42 42) u106 106),Z1471,Z1471⟩,⟨Z2485,Z6358,Z2485,Z2485⟩,⟨(R Z3205 u128 128),Z7186,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3585,Z7423,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,Z4636,Z1023,Z1023⟩,⟨(R u4 Z1837 4),(R Z5744 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2713,Z6725,Z2713,Z2713⟩⟩,⟨⟨(R u15 Z301 15),Z3805,(R (R Z7560 u64 64) u128 128),(R u15 Z301 15)⟩,⟨Z1177,Z5113,Z1177,Z1177⟩,⟨(R (R Z2078 u102 102) u103 103),Z5841,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z2859,Z6917,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z564 4),(R Z4212 u103 103),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u4 Z564 4)⟩,⟨(R u91 Z1369 91),(R (R Z5271 u42 42) u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2316 u47 47),Z6162,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u57 Z3002 57),(R (R Z7052 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4419,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1553,Z5407,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6448 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3321,(R (R Z7237 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3641,(R (R Z7450 u47 47) u94 94),(R u4 Z152 4)⟩,⟨Z1070,Z4690,Z1070,Z1070⟩,⟨(R u53 Z1885 53),(R (R Z5761 u42 42) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2739 117),Z6791,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3858,(R Z7620 u47 47),(R u4 Z353 4)⟩,⟨(R u96 Z1210 96),(R (R Z5154 u42 42) u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2131 u106 106),Z5871,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2908,Z6938,Z2908,Z2908⟩⟩,⟨⟨Z618,Z4246,(R Z7784 u47 47),Z618⟩,⟨(R u91 Z1390 91),Z5302,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2348,Z6234,Z2348,Z2348⟩,⟨(R Z3073 u64 64),(R (R Z7094 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z894,(R Z4544 u103 103),Z894,Z894⟩,⟨(R u96 Z1640 96),(R (R Z5542 u42 42) u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2609,Z6526,Z2609,Z2609⟩,⟨Z3378,(R Z7284 u47 47),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3722,(R (R Z7478 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1114,Z4723,Z1114,Z1114⟩,⟨(R u38 Z1942 38),(R (R Z5777 u42 42) u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u53 Z2757 53),(R (R Z6845 u47 47) u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3882,(R (R Z7672 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u57 Z1254 57),Z5184,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2233,(R (R Z6026 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u121 Z2931 121),(R Z6992 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4286,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u78 Z691 78)⟩,⟨(R u91 Z1424 91),Z5334,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2450 u79 79),Z6304,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3104 u128 128),(R (R Z7157 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4566 u42 42) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1712,Z5565,Z1712,Z1712⟩,⟨Z2661,Z6606,Z2661,Z2661⟩,⟨Z3465,(R (R Z7331 u64 64) u128 128),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36676 ok36676)
