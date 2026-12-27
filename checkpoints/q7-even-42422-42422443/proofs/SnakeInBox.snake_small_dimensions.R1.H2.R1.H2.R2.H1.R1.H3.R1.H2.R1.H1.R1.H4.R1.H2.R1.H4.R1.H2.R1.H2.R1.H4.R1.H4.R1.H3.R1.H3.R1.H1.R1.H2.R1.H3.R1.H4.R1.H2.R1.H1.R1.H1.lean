import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s32683 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 7674692299359418548256) (lf 90117)) (node (lf 7046766631) (lf 918833285130780716) (lf 7046766631) (lf 7046766631)) (node (lf 14966988999) (lf 1022408384810631188) (lf 14966988999) (lf 14966988999)) (node (lf 2056395) (lf 936825693676224524) (lf 2056395) (lf 2056395))) (node (node (lf 1384593) (lf 117656804573212) (lf 972868784883220518) (lf 1384593)) (node (lf 16174686377) (lf 8265123225404600696878) (lf 16174686377) (lf 16174686377)) (node (lf 1098997070428668052) (lf 1044959918857977888) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 811091) (lf 1044931877552914446) (lf 811091) (lf 811091))) (node (node (lf 83417800140907063963435012) (lf 1026922978682372154) (lf 936856480001851454) (lf 83417800140907063963435012)) (node (lf 9224218816401005428890) (lf 14630469686) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980353243) (lf 138003474776124) (lf 16980353243) (lf 16980353243)) (node (lf 14093884496544902529086) (lf 7674674278363839266836) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805797015) (lf 360476) (lf 10805797015) (lf 10805797015)) (node (lf 127008023044291) (lf 9372026973210245202010) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705812644037) (lf 5682272791614206427148) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260709) (lf 7969714100451206758426) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1138823) (lf 3408231) (lf 990900780410650656) (lf 1138823)) (node (lf 15637881001) (lf 1008908577555300396) (lf 15637881001) (lf 15637881001)) (node (lf 15101206733) (lf 846759199962005526) (lf 15101206733) (lf 15101206733)) (node (lf 16980517101) (lf 999920072951316492) (lf 16980517101) (lf 16980517101))) (node (node (lf 909820593553113227) (lf 98964972404780) (lf 120958090723376) (lf 909820593553113227)) (node (lf 33538930286613) (lf 981883680853508148) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441649815) (lf 846767996055027750) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 120960238354446) (lf 1859795) (lf 1859795))) (node (node (lf 1677910037) (lf 13691314252) (lf 990906280519008326) (lf 1677910037)) (node (lf 139100906021045) (lf 8265123232001670463546) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321431) (lf 124809335308356) (lf 15101321431) (lf 15101321431)) (node (lf 139654890127584) (lf 1044916484390240276) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 10625756950164750401552) (lf 102258474139676) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564270279) (lf 139653412798566) (lf 14564270279) (lf 14564270279)) (node (lf 135805189808295) (lf 990876589812301836) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211569) (lf 6936804518712649908250) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1351813) (lf 3441009) (lf 8560081973902582349860) (lf 1351813)) (node (lf 33538393350181) (lf 1144034160575987756) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107619411) (lf 1022418280818081818) (lf 6107619411) (lf 6107619411)) (node (lf 17114718439) (lf 120956345565198) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731791) (lf 981880385338818606) (lf 7674692312553558081592) (lf 2214731791)) (node (lf 9002857885867424759972) (lf 8265123228703135580212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348809) (lf 1130517867491098672) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800663) (lf 6936669407425293664276) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877013) (lf 15033475168) (lf 14563877013) (lf 14563877013)) (node (lf 1450145) (lf 9371909871923351961676) (lf 1450145) (lf 1450145)) (node (lf 53332287299617) (lf 1044959922616074328) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260685) (lf 7231844335302459260950) (lf 3260685) (lf 3260685))) (node (node (lf 88253503491431971867082756) (lf 13690830876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663171) (lf 1022424876948422668) (lf 1663171) (lf 1663171)) (node (lf 128108608659625) (lf 7231862344203410636812) (lf 128108608659625) (lf 128108608659625)) (node (lf 3309885) (lf 990910675612794906) (lf 3309885) (lf 3309885)))) (node (node (node (lf 204817) (lf 3539325) (lf 990888686185218086) (lf 204817)) (node (lf 96768768688294) (lf 918829986595913774) (lf 96768768688294) (lf 96768768688294)) (node (lf 14564352149) (lf 1022413883174158368) (lf 14564352149) (lf 14564352149)) (node (lf 16175177961) (lf 972865486348091406) (lf 16175177961) (lf 16175177961))) (node (node (lf 1204243) (lf 12080021509) (lf 936852081955291196) (lf 1204243)) (node (lf 12416622745) (lf 1008908577555300406) (lf 12416622745) (lf 12416622745)) (node (lf 12765696389844703002650) (lf 124809335210040) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056379) (lf 8191075026037589147668) (lf 2056379) (lf 2056379))) (node (node (lf 120409073868947) (lf 1135039056553410672) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840311491) (lf 125358687682646) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101272225) (lf 972854491231666188) (lf 15101272225) (lf 15101272225)) (node (lf 3211543) (lf 8191201127926667378710) (lf 3211543) (lf 3211543))) (node (node (lf 88858040197222780681601030) (lf 1135030259721961500) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301381) (lf 103360737280014) (lf 121510062301381) (lf 121510062301381)) (node (lf 909355) (lf 990888684440387596) (lf 909355) (lf 909355)) (node (lf 3391821) (lf 792721499508572192) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155655) (lf 3244383) (lf 8560136014899087638560) (lf 155655)) (node (lf 3825606697) (lf 1080962874132037676) (lf 3825606697) (lf 3825606697)) (node (lf 122059750981830) (lf 124804502372372) (lf 122059750981830) (lf 122059750981830)) (node (lf 1941613) (lf 1044912086343729164) (lf 1941613) (lf 1941613))) (node (node (lf 1646761) (lf 125353386082332) (lf 990910676418101286) (lf 1646761)) (node (lf 3691421747) (lf 9371954891426951331886) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 846766896543399972) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023669) (lf 103358254252046) (lf 2023669) (lf 2023669))) (node (node (lf 12147925139) (lf 12483338298) (lf 120960238354494) (lf 12147925139)) (node (lf 33539064504349) (lf 15301640246) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353229) (lf 1044959920737026108) (lf 16980353229) (lf 16980353229)) (node (lf 17114783967) (lf 846758097967349780) (lf 17114783967) (lf 17114783967))) (node (node (lf 10738679958) (lf 1080959575597105180) (lf 10738679958) (lf 10738679958)) (node (lf 4899528773) (lf 9371972933313251541088) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229092) (lf 675616914080448524) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211559) (lf 6494001596149522546714) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3211625) (lf 8560226086891635212320) (lf 1335435)) (node (lf 3020251171) (lf 1144016568389681196) (lf 3020251171) (lf 3020251171)) (node (lf 16174948553) (lf 1022425977131155478) (lf 16174948553) (lf 16174948553)) (node (lf 16980484301) (lf 747678904554258446) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000833945388945089052676) (lf 112159112134700) (lf 8560172052492199690288) (lf 81000833945388945089052676)) (node (lf 93091568025196665124454420) (lf 8264979113515059462196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 1022424878693253158) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 122060555403278) (lf 2007157) (lf 2007157))) (node (node (lf 2214797333) (lf 14362402902) (lf 999920077514719312) (lf 2214797333)) (node (lf 69823216705591) (lf 123157785346106) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967070935) (lf 1022435875957178438) (lf 14967070935) (lf 14967070935)) (node (lf 3260675) (lf 990910675210141716) (lf 3260675) (lf 3260675))) (node (node (lf 1335331) (lf 126450682740764) (lf 1335331) (lf 1335331)) (node (lf 15638012101) (lf 138001326563388) (lf 15638012101) (lf 15638012101)) (node (lf 9076843046387410583718) (lf 6493974566855176880140) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424565) (lf 846761396502233114) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3359091) (lf 846766894060372004) (lf 188423)) (node (lf 90673421238059478307651620) (lf 15301640236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107586579) (lf 1022424877887946778) (lf 6107586579) (lf 6107586579)) (node (lf 17114718383) (lf 792718200033984526) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 11677319173) (lf 972878680487870520) (lf 3288473613)) (node (lf 9002857885867424645268) (lf 9371927873127721943092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691792317210438467608) (lf 138003474677808) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986667575) (lf 990876590349172756) (lf 7986667575) (lf 7986667575))) (node (node (lf 7969822190145161576596) (lf 1144037459715145824) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13356277955) (lf 123158993305676) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212121) (lf 1044959923018727518) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211535) (lf 6936723451720333836310) (lf 3211535) (lf 3211535))) (node (node (lf 99517145063587) (lf 1026938369496236060) (lf 99517145063587) (lf 99517145063587)) (node (lf 14698504331) (lf 120955675107340) (lf 14698504331) (lf 14698504331)) (node (lf 132506789388457) (lf 8191093036038052151308) (lf 132506789388457) (lf 132506789388457)) (node (lf 3547567) (lf 6936714450018637217824) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598041) (lf 3441023) (lf 828753595062485030) (lf 598041)) (node (lf 130853696299174) (lf 1026916379263418414) (lf 130853696299174) (lf 130853696299174)) (node (lf 14832836805) (lf 1022420480244023328) (lf 14832836805) (lf 14832836805)) (node (lf 16175145169) (lf 90164114522126) (lf 16175145169) (lf 16175145169))) (node (node (lf 10134659219) (lf 102263641554998) (lf 1044938474622795836) (lf 10134659219)) (node (lf 34638710399003) (lf 963882476215304246) (lf 34638710399003) (lf 34638710399003)) (node (lf 121510733439131) (lf 124807186726972) (lf 121510733439131) (lf 121510733439131)) (node (lf 1711436586065756220) (lf 990882087907393556) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 18143888236557) (lf 16912539772) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369576645) (lf 9372026971011221946454) (lf 15369576645) (lf 15369576645)) (node (lf 811075) (lf 6051198665889813790732) (lf 811075) (lf 811075)) (node (lf 3195163) (lf 7969876227838769135638) (lf 3195163) (lf 3195163))) (node (node (lf 127004935774371) (lf 1144040757645852700) (lf 127004935774371) (lf 127004935774371)) (node (lf 130306155323533) (lf 124807857881102) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176133264657432618) (lf 7674674273965792755724) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3178833) (lf 990888685782564896) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286731) (lf 3490145) (lf 972865486348337184) (lf 286731)) (node (lf 11879653543) (lf 102258474139692) (lf 11879653543) (lf 11879653543)) (node (lf 130856783528134) (lf 1022435872601735188) (lf 130856783528134) (lf 130856783528134)) (node (lf 7584194605) (lf 8560172032700990390284) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812045835) (lf 229381) (lf 8560118009296671146032) (lf 1812045835)) (node (lf 12550840499) (lf 126455514972206) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 1022425978070679588) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007219) (lf 1044938474622779406) (lf 2007219) (lf 2007219))) (node (node (lf 10256632912558071889926) (lf 1144016568994218042) (lf 999917870841004094) (lf 10256632912558071889926)) (node (lf 68723570860061) (lf 16912449590) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701915) (lf 138003205521470) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114833121) (lf 990895282047123476) (lf 17114833121) (lf 17114833121))) (node (node (lf 14899478678) (lf 918833285130780700) (lf 14899478678) (lf 14899478678)) (node (lf 5436416069) (lf 139653010145376) (lf 5436416069) (lf 5436416069)) (node (lf 57731273252903) (lf 5903651734897633214476) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375405) (lf 6936768489915630878746) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597603) (lf 3342697) (lf 1044956070567280672) (lf 1597603)) (node (lf 3959775243) (lf 981902372551442476) (lf 3959775243) (lf 3959775243)) (node (lf 132505178579145) (lf 138003474464790) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584210991) (lf 972858889278226446) (lf 7584210991) (lf 7584210991))) (node (node (lf 79174300680324) (lf 360455) (lf 8191291214212866113584) (lf 79174300680324)) (node (lf 103915996995749) (lf 9371783757939645825076) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804116066455) (lf 124809335062566) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 6789077440436839301140) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972959257) (lf 1026940570868416602) (lf 5972959257) (lf 5972959257)) (node (lf 12685090993) (lf 9371972912422530613306) (lf 12685090993) (lf 12685090993)) (node (lf 17114587351) (lf 1022435876628267088) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 6493947550754970746902) (lf 3178761) (lf 3178761))) (node (node (lf 12013838499) (lf 981886979388424220) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 1022405085738827788) (lf 1663051) (lf 1663051)) (node (lf 57731273498697) (lf 7674566187574735667212) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277113) (lf 8191201130125690634266) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1368199) (lf 3187075) (lf 8191201135623248773156) (lf 1368199)) (node (lf 1433647) (lf 16912449580) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 1022435873004388378) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 120956614033422) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 1144009971319816197) (lf 7969876246530466807864) (lf 5436219409)) (node (lf 34638307581975) (lf 125356405981236) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384921) (lf 124806918291512) (lf 14564384921) (lf 14564384921)) (node (lf 139654554501334) (lf 6493974571253223391252) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 50031738724379) (lf 15301910628) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 131955086458956) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 720652908340822028) (lf 15101321433) (lf 15101321433)) (node (lf 3326223) (lf 8191102048734865047574) (lf 3326223) (lf 3326223))) (node (node (lf 810740302977712260) (lf 1144031961552699420) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12249124497688531386436) (lf 1044959917515800588) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1049465172316979368) (lf 7674593209172499939340) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342661) (lf 6494001599448057430048) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1253511) (lf 8925839388) (lf 846767993571999782) (lf 1253511)) (node (lf 62125695672337) (lf 8264979110216524578862) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564237461) (lf 1022424878290599968) (lf 14564237461) (lf 14564237461)) (node (lf 8892402629997261095088) (lf 972868784883023886) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403111059) (lf 138546787041285) (lf 990906279847919676) (lf 10403111059)) (node (lf 94905178115550791936065562) (lf 1135019264605519926) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956933029675210) (lf 936852083230507068) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980549821) (lf 6789194534027151147028) (lf 16980549821) (lf 16980549821))) (node (node (lf 33537051025421) (lf 1144052852877934716) (lf 33537051025421) (lf 33537051025421)) (node (lf 12027664485213765386246) (lf 8412724223781565628506) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859779) (lf 6936642381429482881036) (lf 1859779) (lf 1859779)) (node (lf 3211553) (lf 999920073622405142) (lf 3211553) (lf 3211553))) (node (node (lf 8486285992611741450374) (lf 17046683676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898132676) (lf 138003205521422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941707) (lf 846753699920838668) (lf 1941707) (lf 1941707)) (node (lf 3178841) (lf 828750296527601696) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 7674728328156437577760) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 138546787041324) (lf 12416524453) (lf 12416524453)) (node (lf 12396716465226405969936) (lf 1022401787874983958) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389501005) (lf 7969930265536739541004) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476770955) (lf 138546786828293) (lf 990895283926171696) (lf 11476770955)) (node (lf 12550824083) (lf 138550143057966) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1022439172210409508) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 122052099424270) (lf 2023603) (lf 2023603))) (node (node (lf 14429659287) (lf 1080976069681348684) (lf 7969930296323065118788) (lf 14429659287)) (node (lf 68723570745373) (lf 8043744288718243676218) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025195735) (lf 138004279394366) (lf 123710025195735) (lf 123710025195735)) (node (lf 16980517089) (lf 936830091722735636) (lf 16980517089) (lf 16980517089))) (node (node (lf 53328528777233) (lf 1080962874132037660) (lf 53328528777233) (lf 53328528777233)) (node (lf 7047094345) (lf 138553766936676) (lf 7047094345) (lf 7047094345)) (node (lf 135805726957799) (lf 6936669403027247153164) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408175) (lf 7969786158045244817434) (lf 3408175) (lf 3408175)))) (node (node (node (lf 303109) (lf 3539307) (lf 6936768495413189017636) (lf 303109)) (node (lf 12550758563) (lf 1144031961552699436) (lf 12550758563) (lf 12550758563)) (node (lf 132506252353737) (lf 1130491477735243802) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 747680004065902606) (lf 16175194343) (lf 16175194343))) (node (node (lf 1215980696489771014) (lf 95666437537838) (lf 8560262124484747264048) (lf 1215980696489771014)) (node (lf 101716973625493) (lf 8265105214304626065460) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 846773493613166640) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443547829) (lf 5903651739295679725588) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393367) (lf 14630821978) (lf 12416393367) (lf 12416393367)) (node (lf 1548449) (lf 138550948364346) (lf 1548449) (lf 1548449)) (node (lf 1843297) (lf 1044959922079203408) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 6125039690877872898070) (lf 3293449) (lf 3293449))) (node (node (lf 8338730055520019054755) (lf 1144016568389681180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679563) (lf 1022418279878557708) (lf 1679563) (lf 1679563)) (node (lf 62129454227529) (lf 8560009903114404757516) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440955) (lf 999883785980330010) (lf 3440955) (lf 3440955)))) (node (node (node (lf 204807) (lf 3416479) (lf 1044956070835716132) (lf 204807)) (node (lf 61027123601455) (lf 6862999539014284247086) (lf 61027123601455) (lf 61027123601455)) (node (lf 14698569923) (lf 1044959918455324698) (lf 14698569923) (lf 14698569923)) (node (lf 16175194345) (lf 828750296124751886) (lf 16175194345) (lf 16175194345))) (node (node (lf 11879587985) (lf 918833288956182580) (lf 999920075904106552) (lf 11879587985)) (node (lf 11511025036863824265240) (lf 138550545711156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1794139) (lf 1022431476971077688) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 7231844334202947633172) (lf 1007675) (lf 1007675))) (node (node (lf 14698111123) (lf 15435874311) (lf 14698111123) (lf 14698111123)) (node (lf 97926681079912863791333380) (lf 119861129461846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305041) (lf 828739301008326668) (lf 15101305041) (lf 15101305041)) (node (lf 3277077) (lf 990893083158052886) (lf 3277077) (lf 3277077))) (node (node (lf 1026919682362613892) (lf 1135026961187029020) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12249124497688531337228) (lf 124805575901198) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 893027) (lf 792710504392294412) (lf 893027) (lf 893027)) (node (lf 3293511) (lf 7969741125347505913888) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1253509) (lf 3624108037) (lf 8560136018197622521894) (lf 1253509)) (node (lf 11216124826914660876304) (lf 112161863598126) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16443285653) (lf 1022435873407041568) (lf 16443285653) (lf 16443285653)) (node (lf 958515) (lf 96761184387086) (lf 958515) (lf 958515))) (node (node (lf 14161240211) (lf 963872583899070522) (lf 999920076172542012) (lf 14161240211)) (node (lf 102816351084699) (lf 14362001462) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 1022435875286089788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9335178535360133824700) (lf 990888684977258516) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537050976269) (lf 112155286667292) (lf 33537050976269) (lf 33537050976269)) (node (lf 14430052551) (lf 9371972930014716657754) (lf 14430052551) (lf 14430052551)) (node (lf 107598678076773038304280644) (lf 7969660049559096819724) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326241) (lf 6789122479731647971354) (lf 3326241) (lf 3326241))) (node (node (lf 1384489) (lf 981880382318559276) (lf 1384489) (lf 1384489)) (node (lf 8707854107422429315212) (lf 1022399588717477908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 990895281510252556) (lf 1958091) (lf 1958091)) (node (lf 3293529) (lf 990893083829141536) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 7969840204539308245024) (lf 155653)) (node (lf 3288670245) (lf 963869282075574316) (lf 3288670245) (lf 3288670245)) (node (lf 16040730823) (lf 1022418280415428628) (lf 16040730823) (lf 16040730823)) (node (lf 2056363) (lf 972854491232059404) (lf 2056363) (lf 2056363))) (node (node (lf 1646737) (lf 123151744991239) (lf 120957419634726) (lf 1646737)) (node (lf 16174686353) (lf 119858445107246) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269451923604) (lf 1022408385884373028) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 811059) (lf 101159230963726) (lf 811059) (lf 811059))) (node (node (lf 10182728842672787832836) (lf 1080966174076698682) (lf 972885277557686334) (lf 10182728842672787832836)) (node (lf 1126002723126591642) (lf 1144034160575987766) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139103053766861) (lf 999902478013808700) (lf 139103053766861) (lf 139103053766861)) (node (lf 14093884496544902398014) (lf 7969822183543728963604) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14966595739) (lf 138546786959388) (lf 14966595739) (lf 14966595739)) (node (lf 15503909063) (lf 138553095848026) (lf 15503909063) (lf 15503909063)) (node (lf 134705812644005) (lf 5903633720499123699724) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309861) (lf 990879889286758426) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204359) (lf 3424615) (lf 8560181050895361425440) (lf 1204359)) (node (lf 8560118009301034123428) (lf 1080966172666970156) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16174948557) (lf 124804636590102) (lf 16174948557) (lf 16174948557)) (node (lf 16175177933) (lf 1044956069225103372) (lf 16175177933) (lf 16175177933))) (node (node (lf 1155085) (lf 3624239109) (lf 999895880608235568) (lf 1155085)) (node (lf 31339638464533) (lf 12080037940) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 1022420480646676518) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859763) (lf 1044949469739221006) (lf 1859763) (lf 1859763))) (node (node (lf 2214797335) (lf 1144026464598868044) (lf 990910678565584966) (lf 2214797335)) (node (lf 16980091061) (lf 119859250413626) (lf 16980091061) (lf 16980091061)) (node (lf 1843423) (lf 1022439174357893188) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 8191237155624174780436) (lf 3162371) (lf 3162371))) (node (node (lf 1319065) (lf 112155286749212) (lf 1319065) (lf 1319065)) (node (lf 15638012103) (lf 138554572243056) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394310) (lf 8559982881516640485388) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244337) (lf 828746997992718362) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1613957) (lf 3457393) (lf 828752495550857252) (lf 1613957)) (node (lf 26941055082509) (lf 15033172012) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 846761398985261082) (lf 5839151171) (lf 5839151171)) (node (lf 1958119) (lf 999881586956746766) (lf 1958119) (lf 1958119))) (node (node (lf 3288473615) (lf 1008901980485435399) (lf 990895284463042616) (lf 3288473615)) (node (lf 9002857885867424759956) (lf 8855419039062914973748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 1022435874480783408) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523800631) (lf 693635710636474388) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416458905) (lf 15033491552) (lf 12416458905) (lf 12416458905)) (node (lf 103366442483872) (lf 8265123241897275113548) (lf 103366442483872) (lf 103366442483872)) (node (lf 1585320401457315920) (lf 124809469722718) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293453) (lf 7969714098252183502870) (lf 3293453) (lf 3293453))) (node (node (lf 88255274378863047984037892) (lf 1135019264605519900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1794251) (lf 1022425976460066828) (lf 1794251) (lf 1794251)) (node (lf 132506789404873) (lf 7674584201973245181964) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162431) (lf 6125057710773940551712) (lf 3162431) (lf 3162431)))) (node (node (node (lf 335889) (lf 3359103) (lf 8191147093527231856678) (lf 335889)) (node (lf 1071953480082866342) (lf 963865983540707374) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14832787653) (lf 1130500274231050272) (lf 14832787653) (lf 14832787653)) (node (lf 132507057856721) (lf 120957016735758) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1543675923) (lf 12080685108) (lf 972880879511126076) (lf 1543675923)) (node (lf 101716906541208) (lf 12482723894) (lf 101716906541208) (lf 101716906541208)) (node (lf 12765696389844702937114) (lf 138003474743352) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2072701) (lf 8560009907512451268628) (lf 2072701) (lf 2072701))) (node (node (lf 120409073868939) (lf 1144046255808168048) (lf 120409073868939) (lf 120409073868939)) (node (lf 15369543875) (lf 9371972927815693402198) (lf 15369543875) (lf 15369543875)) (node (lf 8302034753247350751392) (lf 120955674411020) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227927) (lf 936831191234363414) (lf 3227927) (lf 3227927))) (node (node (lf 88859811084653856798556166) (lf 1144037459110920220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323589) (lf 124807186710542) (lf 130306155323589) (lf 130306155323589)) (node (lf 811083) (lf 8191147079233580695564) (lf 811083) (lf 811083)) (node (lf 3457357) (lf 7231916398394055458848) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286727) (lf 3318163) (lf 882793492458749984) (lf 286727)) (node (lf 7046832169) (lf 12080021548) (lf 7046832169) (lf 7046832169)) (node (lf 130855844004038) (lf 1022424877485293588) (lf 130855844004038) (lf 130855844004038)) (node (lf 7584194661) (lf 7674728317161321299980) (lf 7584194661) (lf 7584194661))) (node (node (lf 7379454317793767374980) (lf 126450682527751) (lf 8560289140584953397286) (lf 7379454317793767374980)) (node (lf 3959857203) (lf 125356003328046) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 1022420480512458788) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056437) (lf 936852081955274766) (lf 2056437) (lf 2056437))) (node (node (lf 12147957909) (lf 12482723847) (lf 999913472794427454) (lf 12147957909)) (node (lf 68723570860085) (lf 15435874358) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520908) (lf 124807723647038) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17114718431) (lf 7231970434992514236436) (lf 17114718431) (lf 17114718431))) (node (node (lf 122056529363094) (lf 11677319196) (lf 122056529363094) (lf 122056529363094)) (node (lf 5436416071) (lf 126458870415456) (lf 5436416071) (lf 5436416071)) (node (lf 9003056068993060733092) (lf 7674521151578461880332) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227943) (lf 747682204699901978) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3228009) (lf 990910676015448096) (lf 1597579)) (node (lf 3959791659) (lf 1080976068271767596) (lf 3959791659) (lf 3959791659)) (node (lf 15101206673) (lf 1022431474689376278) (lf 15101206673) (lf 15101206673)) (node (lf 1957999) (lf 792714901499052046) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 125353251864620) (lf 7674737344151785357360) (lf 81000834017446539126980612)) (node (lf 103916265447603) (lf 8855274923874838855732) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804653068487) (lf 1022425978204897318) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566565) (lf 127558113624078) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410069) (lf 1135024762902249558) (lf 1044956073788506192) (lf 3825410069)) (node (lf 69823216705583) (lf 9298167921729048674362) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587355) (lf 124809335324742) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 8191327227616722354196) (lf 3416479) (lf 3416479))) (node (node (lf 2617548835) (lf 442396) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 124803965108236) (lf 14564335817) (lf 14564335817)) (node (lf 9076870067985174806694) (lf 6789122472035066576908) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522871) (lf 7674692296060883664922) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3424627) (lf 7674692301558441803812) (lf 319495)) (node (lf 90673421184014633310388236) (lf 15435874348) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1761491) (lf 1022425977399590938) (lf 1761491) (lf 1761491)) (node (lf 1958063) (lf 828746997589819406) (lf 1958063) (lf 1958063))) (node (node (lf 5435957261) (lf 11678031918) (lf 120958627594296) (lf 5435957261)) (node (lf 34638441930791) (lf 123157382692916) (lf 34638441930791) (lf 34638441930791)) (node (lf 1549291054346862616) (lf 1044959919931719728) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 17114783975) (lf 8191048004439824875540) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 1035953267681312868) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 9371954907919625748556) (lf 13624713411) (lf 13624713411)) (node (lf 15101321437) (lf 666609712007069708) (lf 15101321437) (lf 15101321437)) (node (lf 3244303) (lf 7674593214670058078230) (lf 3244303) (lf 3244303))) (node (node (lf 125905424130211) (lf 1080981565829988380) (lf 125905424130211) (lf 125905424130211)) (node (lf 1679437) (lf 124809334849548) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461640) (lf 6494001588452941152268) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178821) (lf 738678303980027936) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598057) (lf 3473791) (lf 7674674288259443916838) (lf 598057)) (node (lf 130853629149350) (lf 11677384750) (lf 130853629149350) (lf 130853629149350)) (node (lf 16443482329) (lf 1130506871300915232) (lf 16443482329) (lf 16443482329)) (node (lf 16175145137) (lf 846767993437601806) (lf 16175145137) (lf 16175145137))) (node (node (lf 10403094675) (lf 125353251864630) (lf 990899682778054716) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 981896874993221686) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733373595) (lf 882808887701962812) (lf 121510733373595) (lf 121510733373595)) (node (lf 1711436586065690684) (lf 6494001592850987663380) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 33537319477275) (lf 17046683653) (lf 33537319477275) (lf 33537319477275)) (node (lf 15369609413) (lf 138552827412566) (lf 15369609413) (lf 15369609413)) (node (lf 811043) (lf 6124985642184786214924) (lf 811043) (lf 811043)) (node (lf 3490077) (lf 990900779739562006) (lf 3490077) (lf 3490077))) (node (node (lf 127005338443943) (lf 16107044892) (lf 127005338443943) (lf 127005338443943)) (node (lf 121509793800333) (lf 124808529051662) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958125) (lf 7969822179145682452492) (lf 1958125) (lf 1958125)) (node (lf 3244369) (lf 8191147090228696973344) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3514795) (lf 120957016981536) (lf 548875)) (node (lf 12416524455) (lf 117653515976748) (lf 12416524455) (lf 12416524455)) (node (lf 1712209) (lf 124809334915092) (lf 1712209) (lf 1712209)) (node (lf 8389501029) (lf 7674737324360576057356) (lf 8389501029) (lf 8389501029))) (node (node (lf 5033271307) (lf 1089564) (lf 846773491130138672) (lf 5033271307)) (node (lf 12148170915) (lf 9298194936729743179822) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 1022431475628900388) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056439) (lf 114354578505742) (lf 2056439) (lf 2056439))) (node (node (lf 10256777027746147745798) (lf 963882479369502796) (lf 1044953867785797694) (lf 10256777027746147745798)) (node (lf 33538661785629) (lf 17046683702) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825498701911) (lf 15235514430) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089213) (lf 8191201126827155750932) (lf 2089213) (lf 2089213))) (node (node (lf 14899429526) (lf 1008905279020367900) (lf 14899429526) (lf 14899429526)) (node (lf 5973286981) (lf 126459138850916) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798918) (lf 6125012663782550487052) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391789) (lf 792718200973688858) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 747687702258040868) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 1008923970718318636) (lf 11745452195) (lf 11745452195)) (node (lf 132506252353741) (lf 1022439171270885398) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735143) (lf 120956211331086) (lf 8523735143) (lf 8523735143))) (node (node (lf 918813498284261508) (lf 1105964) (lf 8560226095687728234544) (lf 918813498284261508)) (node (lf 103915996995733) (lf 8043699249423435006004) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571270) (lf 138003474595878) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072821) (lf 7674521155976508391444) (lf 2072821) (lf 2072821))) (node (node (lf 5973155865) (lf 1035947770123173978) (lf 5973155865) (lf 5973155865)) (node (lf 12685090977) (lf 126456320278586) (lf 12685090977) (lf 12685090977)) (node (lf 1827031) (lf 124809335406672) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 693636810148102166) (lf 3211529) (lf 3211529))) (node (node (lf 11476983971) (lf 1008908577555300380) (lf 11476983971) (lf 11476983971)) (node (lf 6107537483) (lf 1022407284762116108) (lf 6107537483) (lf 6107537483)) (node (lf 57731273498665) (lf 7969714092754625363980) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309881) (lf 936833390257618970) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1630343) (lf 3219847) (lf 936838887815757860) (lf 1630343)) (node (lf 34637904994343) (lf 17046683692) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698602707) (lf 1130522264061280282) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510992464) (lf 999883785980035086) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715085) (lf 1144009971319816199) (lf 990906279579484216) (lf 10805715085)) (node (lf 93696104730988573316399126) (lf 126455917625396) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272265) (lf 138001057824824) (lf 15101272265) (lf 15101272265)) (node (lf 1024123) (lf 6789122476433113088020) (lf 1024123) (lf 1024123))) (node (node (lf 10404224881745549475850) (lf 15301640199) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 55530236715075) (lf 138552156323916) (lf 55530236715075) (lf 55530236715075)) (node (lf 123710025113761) (lf 738667307118739468) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178773) (lf 6936804516513626652694) (lf 3178773) (lf 3178773))) (node (node (lf 1026913085091496068) (lf 1008926169741606940) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12248998395249496195084) (lf 124804502028302) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1080992019110232232) (lf 990883186882166796) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3162439) (lf 6789149504627947126816) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384583) (lf 98964972404764) (lf 7674692302657953431590) (lf 1384583)) (node (lf 11215841098488869093392) (lf 102266258800686) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16443449493) (lf 1022425977802244128) (lf 16443449493) (lf 16443449493)) (node (lf 974965) (lf 120957419438094) (lf 974965) (lf 974965))) (node (node (lf 12013723795) (lf 138547525812278) (lf 8191291220809935880252) (lf 12013723795)) (node (lf 94905178124557991190806554) (lf 1144026463994478646) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029675162) (lf 1022431477239513148) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980484317) (lf 6936768486617095995412) (lf 16980484317) (lf 16980484317))) (node (node (lf 18143888187405) (lf 98959536521244) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736542807803314182) (lf 123159932829786) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859747) (lf 666609714825691148) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 8560289131788860375062) (lf 3244321) (lf 3244321))) (node (node (lf 1035920284480454790) (lf 1144052852273938460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8117504253868195217548) (lf 15235514382) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941675) (lf 7231970430594467725324) (lf 1941675) (lf 1941675)) (node (lf 3211609) (lf 7231952427191074488352) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 7969876233336327274528) (lf 1138821)) (node (lf 15637749925) (lf 139646432886828) (lf 15637749925) (lf 15637749925)) (node (lf 12396716473473078722576) (lf 1022405086409916438) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8389500973) (lf 990906276626694156) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624254603) (lf 138546786828295) (lf 8191201142220318539824) (lf 13624254603)) (node (lf 837768498751226002) (lf 139649654702126) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804653084887) (lf 1044959919126413348) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 120959432949774) (lf 2056419) (lf 2056419))) (node (node (lf 14429642899) (lf 13690830853) (lf 8560226106682844512324) (lf 14429642899)) (node (lf 11658900734477227950124) (lf 8265105217603160948794) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15101321435) (lf 1022425980218163268) (lf 15101321435) (lf 15101321435)) (node (lf 2072817) (lf 972858889278570516) (lf 2072817) (lf 2072817))) (node (node (lf 1297054836503805968) (lf 12080021532) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7047159881) (lf 139653278580836) (lf 7047159881) (lf 7047159881)) (node (lf 135805324288199) (lf 693631312589963276) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440943) (lf 990888685379911706) (lf 3440943) (lf 3440943)))) (node (node (node (lf 565253) (lf 3285391) (lf 7969786163542802956324) (lf 565253)) (node (lf 12550758539) (lf 1008926169741606956) (lf 12550758539) (lf 12550758539)) (node (lf 132506252353681) (lf 1022407285701640218) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114734831) (lf 828744798566531086) (lf 17114734831) (lf 17114734831))) (node (node (lf 9961448974183116652550) (lf 95666571755566) (lf 999920075367235632) (lf 9961448974183116652550)) (node (lf 134702591025317) (lf 117659824472116) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 1022420481317765168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007221) (lf 6125012668180596998164) (lf 2007221) (lf 2007221))) (node (node (lf 14563877015) (lf 14630469639) (lf 14563877015) (lf 14563877015)) (node (lf 12416589985) (lf 139650460008506) (lf 12416589985) (lf 12416589985)) (node (lf 53332690018385) (lf 124809335472216) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326217) (lf 6493974572352735019030) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 1008918473160097820) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 846753702403866636) (lf 13758980291) (lf 13758980291)) (node (lf 62129454227497) (lf 6493992581253686394892) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473723) (lf 1044919782925123610) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598023) (lf 3441021) (lf 6789194543922755797030) (lf 598023)) (node (lf 34637770711055) (lf 8043591159733843034158) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569875) (lf 1022407286104293408) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074449) (lf 87965091233806) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027071633) (lf 1008905279020367879) (lf 1044956072177893432) (lf 14027071633)) (node (lf 1405154423445192728) (lf 139650057355316) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 52232909905947) (lf 1130517868027969592) (lf 52232909905947) (lf 52232909905947)) (node (lf 2072827) (lf 7674566191972782178324) (lf 2072827) (lf 2072827))) (node (node (lf 12550627467) (lf 1144040758250029158) (lf 12550627467) (lf 12550627467)) (node (lf 11953940559313576148996) (lf 9371927891819419615318) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101304993) (lf 846753699786244108) (lf 15101304993) (lf 15101304993)) (node (lf 3293461) (lf 846759197478977558) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 1144034160575987740) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 124805710135310) (lf 114912724082829) (lf 114912724082829)) (node (lf 893003) (lf 7231916387398939181068) (lf 893003) (lf 893003)) (node (lf 3342663) (lf 990883188224344096) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384581) (lf 3624108039) (lf 882796790993633318) (lf 1384581)) (node (lf 11879702697) (lf 117659421818926) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269854691524) (lf 124809335013408) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 974947) (lf 936845484885409806) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 1008908577555300359) (lf 1044956072446328892) (lf 7748434236364146507923)) (node (lf 1126003273486450858) (lf 1135024762163740726) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101305051) (lf 1130522266342981692) (lf 15101305051) (lf 15101305051)) (node (lf 2089087) (lf 8191147083631627206676) (lf 2089087) (lf 2089087))) (node (node (lf 10477894764999764770828) (lf 117653515894812) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 127008023060679) (lf 126458467762266) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076773038304280612) (lf 990873291277369356) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 6936696432321592819738) (lf 3178789) (lf 3178789))) (node (node (lf 2751782949) (lf 11677319212) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898083468) (lf 1022401787740766228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 8191201122429109239820) (lf 1958059) (lf 1958059)) (node (lf 3342681) (lf 8191183119025716002848) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 990895282852429856) (lf 548869)) (node (lf 3825541157) (lf 981883680853491756) (lf 3825541157) (lf 3825541157)) (node (lf 16040845521) (lf 846758100450377748) (lf 16040845521) (lf 16040845521)) (node (lf 1663147) (lf 120955674804236) (lf 1663147) (lf 1663147))) (node (node (lf 1384601) (lf 125351036682245) (lf 999890383050096678) (lf 1384601)) (node (lf 1080961229026295952) (lf 9371927869829187059758) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1098999269854576788) (lf 1022413883442593828) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 679987) (lf 972878680487821326) (lf 679987) (lf 679987))) (node (node (lf 10182836929063844724740) (lf 1080966174210916410) (lf 120959432949822) (lf 10182836929063844724740)) (node (lf 1548349) (lf 15033172022) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 1022439173821022268) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 990893083023835156) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966595735) (lf 139646432804892) (lf 14966595735) (lf 14966595735)) (node (lf 8486466154191170060422) (lf 139652607492186) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 6493929530858903093260) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326245) (lf 8560009910810986151962) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597575) (lf 3457383) (lf 7969930276531855818784) (lf 1597575)) (node (lf 1400875) (lf 12482723884) (lf 1400875) (lf 1400875)) (node (lf 14027432081) (lf 137998776123414) (lf 14027432081) (lf 14027432081)) (node (lf 16980484325) (lf 720657306387382286) (lf 16980484325) (lf 16980484325))) (node (node (lf 42334217805837) (lf 8925921324) (lf 1044931877553029168) (lf 42334217805837)) (node (lf 33538661720085) (lf 7527109350565335220276) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631495) (lf 124805710331942) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 120960775290894) (lf 1728691) (lf 1728691))) (node (node (lf 3825410071) (lf 14362001413) (lf 990910679236673616) (lf 3825410071)) (node (lf 138551150198964) (lf 9298140900131284402234) (lf 138551150198964) (lf 138551150198964)) (node (lf 17114603743) (lf 1044959921273897028) (lf 17114603743) (lf 17114603743)) (node (lf 3195139) (lf 990906277163565076) (lf 3195139) (lf 3195139))) (node (node (lf 1319057) (lf 117653515976732) (lf 1319057) (lf 1319057)) (node (lf 14027399365) (lf 139654083887216) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394278) (lf 6051252709085342334988) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260721) (lf 990893083426488346) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1105927) (lf 3482023) (lf 990893084097576996) (lf 1105927)) (node (lf 33538393350157) (lf 1135030259721961516) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839151123) (lf 1022420479841370138) (lf 5839151123) (lf 5839151123)) (node (lf 16040911023) (lf 720660604922314766) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957263) (lf 1026916381478387758) (lf 8191201146618365050936) (lf 5435957263)) (node (lf 9002839869819446395028) (lf 119858847760436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210438467608) (lf 1130522265537675312) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986798679) (lf 7674539170375017906196) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942553) (lf 1135030259721961479) (lf 14563942553) (lf 14563942553)) (node (lf 1597507) (lf 119860458373196) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315872) (lf 138003609256030) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326221) (lf 990879889018322966) (lf 3326221) (lf 3326221))) (node (node (lf 88255274414891845003001860) (lf 981902372551442460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663115) (lf 1022431474018287628) (lf 1663115) (lf 1663115)) (node (lf 132506789404841) (lf 7969732107153134878732) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277119) (lf 6493992592248802672672) (lf 3277119) (lf 3277119)))) (node (node (node (lf 598033) (lf 3383707) (lf 8560081975002093977638) (lf 598033)) (node (lf 1071953480082866342) (lf 981880382318624814) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14832787605) (lf 1022418281220735008) (lf 14832787605) (lf 14832787605)) (node (lf 16175177937) (lf 1044923081459761166) (lf 16175177937) (lf 16175177937))) (node (node (lf 1812111379) (lf 1144013270325116980) (lf 120958896029756) (lf 1812111379)) (node (lf 1531963) (lf 1135009369000722486) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 1044959920468590648) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756268) (lf 6493992585651732906004) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 981886983751221386) (lf 16912449541) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13758963909) (lf 126458199326806) (lf 13758963909) (lf 13758963909)) (node (lf 827491) (lf 5682263784414951669772) (lf 827491) (lf 827491)) (node (lf 3277079) (lf 972859988790198294) (lf 3277079) (lf 3277079))) (node (node (lf 88859811120682653817520134) (lf 15301640220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724033677) (lf 15234220046) (lf 114912724033677) (lf 114912724033677)) (node (lf 811051) (lf 6936804511016068513804) (lf 811051) (lf 811051)) (node (lf 3490125) (lf 7674638256163890004000) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548871) (lf 3375457) (lf 891800691847708704) (lf 548871)) (node (lf 7046897705) (lf 1135006070465789996) (lf 7046897705) (lf 7046897705)) (node (lf 130856783577290) (lf 1022425976996937748) (lf 130856783577290) (lf 130856783577290)) (node (lf 8389533805) (lf 990899679556829196) (lf 8389533805) (lf 8389533805))) (node (node (lf 1138699) (lf 126452897726492) (lf 6936804530807277813808) (lf 1138699)) (node (lf 3959873587) (lf 9371972905825460846638) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 124805576114212) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007267) (lf 120958896013326) (lf 2007267) (lf 2007267))) (node (node (lf 810731505810817156) (lf 12483354682) (lf 1044949469739221054) (lf 810731505810817156)) (node (lf 33539064438813) (lf 16107044918) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 124807857881150) (lf 1826911) (lf 1826911)) (node (lf 1148555360443678942) (lf 7674692292762348781588) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 122056529363094) (lf 1144009971319816220) (lf 122056529363094) (lf 122056529363094)) (node (lf 5973286983) (lf 131956428636256) (lf 5973286983) (lf 5973286983)) (node (lf 9003074083391570215076) (lf 7969669056758351577100) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260711) (lf 8191102050933888303130) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3260777) (lf 8560262115688654241824) (lf 1335443)) (node (lf 3959808043) (lf 13690830892) (lf 3959808043) (lf 3959808043)) (node (lf 16174948497) (lf 1022435872735952918) (lf 16174948497) (lf 16174948497)) (node (lf 7584211047) (lf 828743699054886926) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000834017453136398098436) (lf 131950321729580) (lf 7969930285327948841008) (lf 81000834017453136398098436)) (node (lf 101716973740197) (lf 102266661453876) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 1022431475763118118) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566517) (lf 1044957166320730126) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893717) (lf 1144031962157006934) (lf 999920078051590232) (lf 5972893717)) (node (lf 69823216672815) (lf 9371954898024021098554) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827035) (lf 1022439174492110918) (lf 1827035) (lf 1827035)) (node (lf 3514795) (lf 999920073488187412) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 138546787041308) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 1022398488668962828) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 6936696424625011425292) (lf 1908841) (lf 1908841)) (node (lf 3178809) (lf 7969840201240773361690) (lf 3178809) (lf 3178809)))) (node (node (node (lf 581639) (lf 3252619) (lf 7969840206738331500580) (lf 581639)) (node (lf 90673421238059478307651596) (lf 16107044908) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1794259) (lf 1022431474957811738) (lf 1794259) (lf 1794259)) (node (lf 1974385) (lf 84666556301326) (lf 1974385) (lf 1974385))) (node (node (lf 3288604689) (lf 11677319175) (lf 999900278654746680) (lf 3288604689)) (node (lf 34638441930775) (lf 9298167918430513791028) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101272279) (lf 846777891659677752) (lf 15101272279) (lf 15101272279)) (node (lf 17114783959) (lf 8559982885914686996500) (lf 17114783959) (lf 17114783959))) (node (node (lf 50029725442067) (lf 1080989263820882020) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161600707) (lf 125358016593996) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 675616911396028428) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260687) (lf 7969741119849947774998) (lf 3260687) (lf 3260687))) (node (node (lf 125906229436579) (lf 14362001436) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336231399437) (lf 138003474382860) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110461608) (lf 6789149493632830849036) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3195205) (lf 7674584212968361459744) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760605869320014184452) (lf 3506559) (lf 990893084231794726) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 1135002771930923054) (lf 1450033) (lf 1450033)) (node (lf 14832836757) (lf 124805307678752) (lf 14832836757) (lf 14832836757)) (node (lf 132506789224625) (lf 91263626166286) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013707411) (lf 131950321729590) (lf 990900782289698876) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 1008918473160097846) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066907) (lf 1022424880169648188) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020088513050675347516) (lf 747678906165018644) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15944730714125) (lf 17046741118) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 139652339056726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 6493920523659648335884) (lf 1876195) (lf 1876195)) (node (lf 3522845) (lf 990906277297782806) (lf 3522845) (lf 3522845))) (node (node (lf 127005338427555) (lf 1135039055815114780) (lf 127005338427555) (lf 127005338427555)) (node (lf 130305886822541) (lf 138002668584974) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941731) (lf 990893082486964236) (lf 1941731) (lf 1941731)) (node (lf 3342673) (lf 8560081971703559094304) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3375461) (lf 999887084515213344) (lf 286739)) (node (lf 15637749927) (lf 119852807667756) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192781) (lf 138003474448404) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315693645) (lf 7969885229540465754124) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812062219) (lf 229383) (lf 7674692308155511570480) (lf 1812062219)) (node (lf 12148170899) (lf 9371981913024715604014) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 1022435873675477028) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 118753161887758) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546404981246148614) (lf 981896877879017548) (lf 122060555403326) (lf 84023517546404981246148614)) (node (lf 68723570810925) (lf 1144052852273938486) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364451415) (lf 16846127166) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089201) (lf 8560136008302017871892) (lf 2089201) (lf 2089201))) (node (node (lf 1318945) (lf 1026919677798285340) (lf 1318945) (lf 1318945)) (node (lf 7047028805) (lf 131956697071716) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 6493947545257412608012) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457325) (lf 7231916395095520575514) (lf 3457325) (lf 3457325)))) (node (node (node (lf 106501) (lf 3391851) (lf 8560036937906308562980) (lf 106501)) (node (lf 12550791339) (lf 14362001452) (lf 12550791339) (lf 12550791339)) (node (lf 123709085556881) (lf 1044959918186889238) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449927727) (lf 693636807732150286) (lf 7449927727) (lf 7449927727))) (node (node (lf 112159649513604) (lf 139647037456428) (lf 990910677089189936) (lf 112159649513604)) (node (lf 99517816152213) (lf 112162266251316) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 1044959919260631078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549813) (lf 7969669061156398088212) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 1080983766396960858) (lf 10268893333) (lf 10268893333)) (node (lf 1548473) (lf 131953878499386) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 138003474939984) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 990876590483390486) (lf 3227913) (lf 3227913))) (node (node (lf 12013854883) (lf 12482723868) (lf 12013854883) (lf 12013854883)) (node (lf 6107521091) (lf 1022408384273760268) (lf 6107521091) (lf 6107521091)) (node (lf 62129454243913) (lf 990879888347234316) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359035) (lf 972862187813453850) (lf 3359035) (lf 3359035)))) (node (node (node (lf 57349) (lf 3375485) (lf 999889283538468900) (lf 57349)) (node (lf 26941189316623) (lf 1144052852273938476) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134467) (lf 124809334964250) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992432) (lf 747685501624123406) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456909) (lf 1144009971924451374) (lf 8560226100085774745656) (lf 11879456909)) (node (lf 1515577) (lf 131953475846196) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 1022424879901212728) (lf 15101272217) (lf 15101272217)) (node (lf 1040507) (lf 6936696429023057936404) (lf 1040507) (lf 1040507))) (node (node (lf 10404369013426299748362) (lf 15435874309) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 55530505183301) (lf 139651667968076) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709890961617) (lf 747674506507698188) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195157) (lf 7674674279463350894614) (lf 3195157) (lf 3195157))) (node (node (lf 8412526037914533249156) (lf 1080983764853276700) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124497688531386380) (lf 124805307432974) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1080992018976014504) (lf 6789194529629104635916) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3211591) (lf 6936723457217891975200) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646727) (lf 98959536390151) (lf 990895283255083046) (lf 1646727)) (node (lf 11216124826914795126800) (lf 9297996778346138517550) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16443482309) (lf 1022431475360464928) (lf 16443482309) (lf 16443482309)) (node (lf 958563) (lf 999890383049900046) (lf 958563) (lf 958563))) (node (node (lf 14161207443) (lf 139647037456438) (lf 990910677894496316) (lf 14161207443)) (node (lf 103916399648923) (lf 981902372551442486) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 1130517868296405052) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980484285) (lf 792714902438805524) (lf 16980484285) (lf 16980484285))) (node (node (lf 33537319477269) (lf 3624239132) (lf 33537319477269) (lf 33537319477269)) (node (lf 98531217821732469624815622) (lf 9371954915616207143002) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 6125039693076896153626) (lf 3277089) (lf 3277089))) (node (node (lf 1035923583082487942) (lf 95661135872044) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8707800064226900869260) (lf 16846127118) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 7674692288364302270476) (lf 1958115) (lf 1958115)) (node (lf 3227993) (lf 7674674284960909033504) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 990899680899006496) (lf 1204357)) (node (lf 12416589993) (lf 918836583665713196) (lf 12416589993) (lf 12416589993)) (node (lf 101553901350691461164236816) (lf 1022408384944848918) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7315497005) (lf 990910674673270796) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476885643) (lf 139647037456412) (lf 936845484885524528) (lf 11476885643)) (node (lf 1482805) (lf 9372080992216517935150) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 1022413883576811558) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 972886377069330446) (lf 2056403) (lf 2056403))) (node (node (lf 963853893275631750) (lf 13691297868) (lf 990910678431367236) (lf 963853893275631750)) (node (lf 12685107381) (lf 117660227125306) (lf 12685107381) (lf 12685107381)) (node (lf 15101321435) (lf 1022431477776384068) (lf 15101321435) (lf 15101321435)) (node (lf 2072801) (lf 120956211675156) (lf 2072801) (lf 2072801))) (node (node (lf 10625756950164750401552) (lf 1135006070465789980) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13490512069) (lf 131956831289446) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288167) (lf 7674539165976971395084) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457327) (lf 8191147086930162090010) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1155205) (lf 3375473) (lf 990888686051000356) (lf 1155205)) (node (lf 837765199679471754) (lf 14630469676) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8855446076609772716176) (lf 1022408385213284378) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974511) (lf 82467533013006) (lf 1974511) (lf 1974511))) (node (node (lf 1215997189231337478) (lf 837765197128482862) (lf 8560289146082511536176) (lf 1215997189231337478)) (node (lf 103915996881045) (lf 9298122882434240004148) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 1022424879364341808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 6493947549655459119124) (lf 2023543) (lf 2023543))) (node (node (lf 10805780629) (lf 1135026961925505114) (lf 10805780629) (lf 10805780629)) (node (lf 1515697) (lf 9372080998813587701818) (lf 1515697) (lf 1515697)) (node (lf 53332690018337) (lf 138003475005528) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195149) (lf 6789122477532624715798) (lf 3195149) (lf 3195149))) (node (node (lf 29140078338083) (lf 1026932871938015260) (lf 29140078338083) (lf 29140078338083)) (node (lf 14698520779) (lf 1022420478901846028) (lf 14698520779) (lf 14698520779)) (node (lf 13282128667113555558440) (lf 6789140486433576091660) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506491) (lf 990900780007997466) (lf 3506491) (lf 3506491)))) (node (node (node (lf 335877) (lf 3473789) (lf 6936768496512700645414) (lf 335877)) (node (lf 91277957943850287122169894) (lf 98967723868206) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832836819) (lf 1130493677161185312) (lf 14832836819) (lf 14832836819)) (node (lf 16175194321) (lf 891800691847462926) (lf 16175194321) (lf 16175194321))) (node (node (lf 14027202705) (lf 1026919680013271092) (lf 8560289150480558047288) (lf 14027202705)) (node (lf 1405154423310975000) (lf 9372080995515052818484) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 50033349713947) (lf 1022435875017654328) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089211) (lf 7969714097152671875092) (lf 2089211) (lf 2089211))) (node (node (lf 14698111115) (lf 16107217008) (lf 14698111115) (lf 14698111115)) (node (lf 11953940561512800755716) (lf 8412724221582542372950) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15101272273) (lf 76969974808588) (lf 15101272273) (lf 15101272273)) (node (lf 3326229) (lf 7674692293861860409366) (lf 3326229) (lf 3326229))) (node (node (lf 30239724216359) (lf 1026943867054456860) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 124806381305870) (lf 112713566560397) (lf 112713566560397)) (node (lf 892971) (lf 7674638245168773726220) (lf 892971) (lf 892971)) (node (lf 3244363) (lf 6789194540624220913696) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1646725) (lf 102263507337244) (lf 891803990382592038) (lf 1646725)) (node (lf 11879702673) (lf 9298122879135705120814) (lf 11879702673) (lf 11879702673)) (node (lf 990910679371776148) (lf 138003474546720) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 974931) (lf 120958090608654) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 1008908580172857402) (lf 8560289152679581302844) (lf 1220629)) (node (lf 1126003273486450842) (lf 1144031961552699446) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709890977997) (lf 120958896332860) (lf 123709890977997) (lf 123709890977997)) (node (lf 69826438225983) (lf 6936804515414115024916) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10478020867438799962132) (lf 123151745122332) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14430036163) (lf 9371981937213971415130) (lf 14430036163) (lf 14430036163)) (node (lf 107598678076771388835266596) (lf 8191020978444014092300) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195173) (lf 720660606935629850) (lf 3195173) (lf 3195173))) (node (node (lf 3288670247) (lf 1144009971319816236) (lf 3288670247) (lf 3288670247)) (node (lf 14027415751) (lf 1022405086275698708) (lf 14027415751) (lf 14027415751)) (node (lf 1859787) (lf 8560136003903971360780) (lf 1859787) (lf 1859787)) (node (lf 3359067) (lf 846764695037116448) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90119) (lf 3539291) (lf 8191201133424225517600) (lf 90119)) (node (lf 7046766629) (lf 1008905279020367916) (lf 7046766629) (lf 7046766629)) (node (lf 1071978771065159878) (lf 1022420479438716948) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9224444023323630321834) (lf 999876089398935564) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1646745) (lf 125351036682247) (lf 990906278371524646) (lf 1646745)) (node (lf 1466419) (lf 123156980039726) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1022418281489170468) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 120958627545102) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182836931263069331460) (lf 12482723845) (lf 972891874627551294) (lf 10182836931263069331460)) (node (lf 33539064504365) (lf 1144037459110920246) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980386013) (lf 1044938474623098940) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 8191183112428646236180) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14966546583) (lf 95661135872028) (lf 14966546583) (lf 14966546583)) (node (lf 1646665) (lf 125359358771296) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229124) (lf 6936651388628737638412) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162407) (lf 8191093043734633545754) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3178857) (lf 990906277968871456) (lf 1204363)) (node (lf 3154485291) (lf 1135009369000722476) (lf 3154485291) (lf 3154485291)) (node (lf 15101206729) (lf 1022424877619511318) (lf 15101206729) (lf 15101206729)) (node (lf 15906676941) (lf 738671705165299726) (lf 15906676941) (lf 15906676941))) (node (node (lf 80999653353768227677749252) (lf 102263641554988) (lf 7674728336952530599984) (lf 80999653353768227677749252)) (node (lf 93091568025198314593337380) (lf 8043618184630142189620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631447) (lf 137999849865254) (lf 122609976631447) (lf 122609976631447)) (node (lf 9224480056518695862450) (lf 1044953867785797646) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972893719) (lf 14362386518) (lf 8560262142076933308496) (lf 5972893719)) (node (lf 34638576148527) (lf 9371927876426256826426) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967070935) (lf 1022431477910601798) (lf 14967070935) (lf 14967070935)) (node (lf 3227907) (lf 8191291198819703324692) (lf 3227907) (lf 3227907))) (node (node (lf 1843361) (lf 119852807667740) (lf 1843361) (lf 1843361)) (node (lf 14564270277) (lf 139654889193596) (lf 14564270277) (lf 14564270277)) (node (lf 8781695141208057757862) (lf 6125039685380314759180) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309873) (lf 8191183115727181119514) (lf 3309873) (lf 3309873)))) (node (node (node (lf 122887) (lf 3539313) (lf 8560118002699601379364) (lf 122887)) (node (lf 33538124849165) (lf 1144037459110920236) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107586627) (lf 1130506870898262042) (lf 6107586627) (lf 6107586627)) (node (lf 2089199) (lf 747682203089190926) (lf 2089199) (lf 2089199))) (node (node (lf 2214731789) (lf 1080959577006932014) (lf 936849882932035640) (lf 2214731789)) (node (lf 9002857884217955877012) (lf 9298140896832749518900) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549287205854838808) (lf 124809335144496) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 7986798647) (lf 7969687075554907602964) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139161) (lf 1144037459110920199) (lf 14564139161) (lf 14564139161)) (node (lf 4765294659) (lf 8855446073854818779212) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457250336) (lf 127558584336488) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162383) (lf 8560009908611962896406) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414894044227608580) (lf 1008923970718318620) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14698504387) (lf 1022435872064864268) (lf 14698504387) (lf 14698504387)) (node (lf 132506789388489) (lf 990882087370522636) (lf 132506789388489) (lf 132506789388489)) (node (lf 3350935) (lf 6789140497428692369440) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335897) (lf 3408255) (lf 6936804525309719674918) (lf 335897)) (node (lf 130853696299178) (lf 1008901980485500974) (lf 130853696299178) (lf 130853696299178)) (node (lf 14161584277) (lf 846764697520144416) (lf 14161584277) (lf 14161584277)) (node (lf 16175177905) (lf 846766893925957646) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812127763) (lf 102263507337270) (lf 999902477678002236) (lf 1812127763)) (node (lf 34638710399019) (lf 1144016568389681206) (lf 34638710399019) (lf 34638710399019)) (node (lf 122610379350171) (lf 103360737296444) (lf 122610379350171) (lf 122610379350171)) (node (lf 14020088513050675347516) (lf 738671706910261268) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 18143888236565) (lf 16912523388) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840344261) (lf 131955757547606) (lf 125907840344261) (lf 125907840344261)) (node (lf 843875) (lf 5903624713299868942348) (lf 843875) (lf 843875)) (node (lf 3293463) (lf 120956345892886) (lf 3293463) (lf 3293463))) (node (node (lf 96218610196643) (lf 15435874332) (lf 96218610196643) (lf 96218610196643)) (node (lf 121510062301325) (lf 124807723646990) (lf 121510062301325) (lf 121510062301325)) (node (lf 614443) (lf 828739301411323916) (lf 614443) (lf 614443)) (node (lf 3539277) (lf 7969786161343779700768) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 936836688792502304) (lf 155659)) (node (lf 11342766245) (lf 1144013269854748716) (lf 11342766245) (lf 11342766245)) (node (lf 130856783577286) (lf 1022431474555158548) (lf 130856783577286) (lf 130856783577286)) (node (lf 7584194637) (lf 8191237151226128269324) (lf 7584194637) (lf 7584194637))) (node (node (lf 1006739467) (lf 131948911755271) (lf 990893084902883376) (lf 1006739467)) (node (lf 3691405347) (lf 8855473078959908634670) (lf 3691405347) (lf 3691405347)) (node (lf 52232641372183) (lf 1022424878559035428) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 999902477677985806) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 1135009369739460666) (lf 120960775290942) (lf 1237015)) (node (lf 68723570860077) (lf 1144046255204073526) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034775) (lf 138002668585022) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114833137) (lf 7969840197942238478356) (lf 17114833137) (lf 17114833137))) (node (node (lf 14899478682) (lf 837768490630152220) (lf 14899478682) (lf 14899478682)) (node (lf 7047028807) (lf 138553498501216) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 990874390789013516) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 6789194537325686030362) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3309929) (lf 999920074293493792) (lf 1597587)) (node (lf 3959775267) (lf 1135019264605519916) (lf 3959775267) (lf 3959775267)) (node (lf 123709085556937) (lf 124809334931478) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523751535) (lf 81368021368846) (lf 8523751535) (lf 8523751535))) (node (node (lf 112709673787531) (lf 1089580) (lf 990906279042613296) (lf 112709673787531)) (node (lf 101716973740181) (lf 9297996781644673400884) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068439) (lf 1022435873809694758) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564533) (lf 5903633724897170210836) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825475609) (lf 1026940570734198874) (lf 1044956074325377112) (lf 3825475609)) (node (lf 1432179320012849198) (lf 125356808634426) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 17114587355) (lf 1044959921408114758) (lf 17114587355) (lf 17114587355)) (node (lf 3383707) (lf 1044956069761974292) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 139646432886812) (lf 11476967587) (lf 11476967587)) (node (lf 15638143177) (lf 1022401787203895308) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243941) (lf 720652910354235404) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227961) (lf 990895282449776666) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1237127) (lf 3449251) (lf 990895283120865316) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 1144046255204073516) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728707) (lf 1130517866014703642) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 972862187813158926) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436088337) (lf 1135002772669693998) (lf 7674728341350577111096) (lf 5436088337)) (node (lf 31339772698647) (lf 9371954894725486215220) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 1022420481854636088) (lf 14564384969) (lf 14564384969)) (node (lf 16577781975) (lf 6125039689778361270292) (lf 16577781975) (lf 16577781975))) (node (node (lf 50029725442059) (lf 15301640197) (lf 50029725442059) (lf 50029725442059)) (node (lf 8338874188302428700867) (lf 126457528238156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 693631310173945868) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293455) (lf 990883187553255446) (lf 3293455) (lf 3293455))) (node (node (lf 125906229469349) (lf 1135024762163740700) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535388872717) (lf 1022439170599796748) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 747674508118507532) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293509) (lf 990882088712699936) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1187975) (lf 3539327) (lf 8560118003799113007142) (lf 1187975)) (node (lf 62125695688749) (lf 1144009971319881774) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443449541) (lf 137999447212064) (lf 16443449541) (lf 16443449541)) (node (lf 16174948529) (lf 891803990382395406) (lf 16174948529) (lf 16174948529))) (node (node (lf 14161191059) (lf 1089590) (lf 7969930291925018607676) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 13690830902) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245001371) (lf 891816086956720188) (lf 122610245001371) (lf 122610245001371)) (node (lf 16980549853) (lf 990883187419037716) (lf 16980549853) (lf 16980549853))) (node (node (lf 33537051025429) (lf 17046683655) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630279) (lf 9372081014206750490710) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 6789068428839538032652) (lf 1892579) (lf 1892579)) (node (lf 3178785) (lf 990910675344359446) (lf 3178785) (lf 3178785))) (node (node (lf 783718705347707014) (lf 16912449564) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306960629901) (lf 124809065988110) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056429) (lf 8191183108030599725068) (lf 2056429) (lf 2056429)) (node (lf 3424599) (lf 6936804522011184791584) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548883) (lf 3391845) (lf 1044923081460006944) (lf 548883)) (node (lf 11879653541) (lf 442412) (lf 11879653541) (lf 11879653541)) (node (lf 12396644407632368042000) (lf 1044959918052671508) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7315693613) (lf 990900779068473356) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403029131) (lf 1105948) (lf 7969840213335401267248) (lf 10403029131)) (node (lf 12550824099) (lf 131953073193006) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 124809335046180) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023635) (lf 14764457998) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044238889312262) (lf 1026932874152804428) (lf 1044957166320730174) (lf 10256777044238889312262)) (node (lf 68723570810909) (lf 112162668904506) (lf 68723570810909) (lf 68723570810909)) (node (lf 1576329145255452758) (lf 127558583386174) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 2089185) (lf 882786895388983316) (lf 2089185) (lf 2089185))) (node (node (lf 53328528777241) (lf 1035926877187244060) (lf 53328528777241) (lf 53328528777241)) (node (lf 5973352521) (lf 9372026978707803340900) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563297027211302) (lf 6789095450437302304780) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522861) (lf 7674638252865355120666) (lf 3522861) (lf 3522861)))) (node (node (node (lf 172037) (lf 3457387) (lf 6789194542823244169252) (lf 172037)) (node (lf 11745452171) (lf 1135024762163740716) (lf 11745452171) (lf 11745452171)) (node (lf 132505178579089) (lf 1022405086678351898) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523735087) (lf 720658405899026446) (lf 8523735087) (lf 8523735087))) (node (node (lf 112159850864772) (lf 95661135872005) (lf 8191327243009885143088) (lf 112159850864772)) (node (lf 103916265447573) (lf 8043744285419708792884) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 1022418282294476848) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007269) (lf 990874391325884436) (lf 2007269) (lf 2007269))) (node (node (lf 10805780631) (lf 14630469637) (lf 10805780631) (lf 10805780631)) (node (lf 1548465) (lf 9372026955618059157562) (lf 1548465) (lf 1548465)) (node (lf 2089183) (lf 1022439175163199568) (lf 2089183) (lf 2089183)) (node (lf 3260681) (lf 6051252714582900473878) (lf 3260681) (lf 3260681))) (node (node (lf 12013887651) (lf 1135009369000722460) (lf 12013887651) (lf 12013887651)) (node (lf 12175256454401242972170) (lf 1022413881831981068) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 62129454243881) (lf 8191075021639542636556) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391803) (lf 120956614328346) (lf 3391803) (lf 3391803)))) (node (node (node (lf 139271) (lf 3391869) (lf 990910676283883556) (lf 139271)) (node (lf 34637904994319) (lf 810743594062610478) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 138003474497562) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510795824) (lf 792721498568917006) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940557) (lf 98964972421172) (lf 990910677626060856) (lf 14026940557)) (node (lf 11511025036863824265240) (lf 9372026952319524274228) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1008925627905540248) (lf 1022425979412856888) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007707) (lf 720657308400746516) (lf 1007707) (lf 1007707))) (node (node (lf 12550627475) (lf 15436128358) (lf 12550627475) (lf 12550627475)) (node (lf 11953832472922519257092) (lf 8412697199984778100822) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101305049) (lf 792710503452491788) (lf 15101305049) (lf 15101305049)) (node (lf 3227925) (lf 7969822184643240591382) (lf 3227925) (lf 3227925))) (node (node (lf 1026919682161262724) (lf 14630469660) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12249124496039062568972) (lf 137999446966286) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909421) (lf 6936768482219049484300) (lf 909421) (lf 909421)) (node (lf 3260743) (lf 747685503234785312) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1187973) (lf 98965106622492) (lf 8191201136722760400934) (lf 1187973)) (node (lf 11216124826914795094032) (lf 9371783754641110941742) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14832672917) (lf 1130517866417356832) (lf 14832672917) (lf 14832672917)) (node (lf 958547) (lf 846773490995822606) (lf 958547) (lf 958547))) (node (node (lf 12013756563) (lf 918836587491065914) (lf 8191327249606954909756) (lf 12013756563)) (node (lf 103916399583387) (lf 1035945568885194806) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224362949183415074970) (lf 972880880249536572) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16980353213) (lf 7674638249566820237332) (lf 16980353213) (lf 16980353213))) (node (node (lf 33537319477261) (lf 102258474057756) (lf 33537319477261) (lf 33537319477261)) (node (lf 12027736550504451858438) (lf 125358956118106) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 57731139018789) (lf 7674512144379207122956) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293473) (lf 6493974574551758274586) (lf 3293473) (lf 3293473))) (node (node (lf 1035923583015338118) (lf 837765192095219756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132620) (lf 127558583386126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056431) (lf 7969840193544191967244) (lf 2056431) (lf 2056431)) (node (lf 3277145) (lf 7969822190140798730272) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 8560172043696106668064) (lf 1597573)) (node (lf 15637815465) (lf 981886979388424236) (lf 15637815465) (lf 15637815465)) (node (lf 14027432137) (lf 1022418280549646358) (lf 14027432137) (lf 14027432137)) (node (lf 16175177957) (lf 8560262104693537964044) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624369291) (lf 95666437472300) (lf 972874282441359408) (lf 13624369291)) (node (lf 33538930286629) (lf 837768490630168628) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415303) (lf 1022418281623388198) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056371) (lf 120959567183886) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 13690830855) (lf 8560262135479863541828) (lf 1253401)) (node (lf 16980091067) (lf 9371909862027747311674) (lf 16980091067) (lf 16980091067)) (node (lf 15101321431) (lf 1022435875822960708) (lf 15101321431) (lf 15101321431)) (node (lf 1974497) (lf 999880487445446676) (lf 1974497) (lf 1974497))) (node (node (lf 1297089471455625232) (lf 1144013269854748700) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027399367) (lf 138553901154406) (lf 14027399367) (lf 14027399367)) (node (lf 128108608413863) (lf 7969687071156861091852) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178801) (lf 8560081968405024210970) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1220741) (lf 3408241) (lf 8191147092427720228900) (lf 1220741)) (node (lf 26941055131661) (lf 1135026961187029036) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1022413882771505178) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 891795194289242126) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973581) (lf 837765197262700590) (lf 846777889176649784) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 9371909858729212428340) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 1022431476434206768) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 6789095454835348815892) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393365) (lf 1080987064931844192) (lf 12416393365) (lf 12416393365)) (node (lf 1515681) (lf 117661435084876) (lf 1515681) (lf 1515681)) (node (lf 53332689952801) (lf 1022439175700070488) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244301) (lf 720658407912374294) (lf 3244301) (lf 3244301))) (node (node (lf 55528894341157) (lf 1080976068271767580) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980235) (lf 1130506869958737932) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404901) (lf 6936714439023520940044) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522875) (lf 990906277566218266) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598021) (lf 3506557) (lf 792724798043455526) (lf 598021)) (node (lf 91277957943850287122169870) (lf 9371756733043346669614) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564352197) (lf 1022408385615937568) (lf 14564352197) (lf 14564352197)) (node (lf 16175194289) (lf 936836688792256526) (lf 16175194289) (lf 16175194289))) (node (node (lf 936845490254913676) (lf 1080962875541815348) (lf 882808885621538876) (lf 936845490254913676)) (node (lf 12416622761) (lf 981886979388424246) (lf 12416622761) (lf 12416622761)) (node (lf 12765696389844703002698) (lf 1130522266074546232) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2056411) (lf 990879888884105236) (lf 2056411) (lf 2056411))) (node (node (lf 14698373275) (lf 16107233392) (lf 14698373275) (lf 14698373275)) (node (lf 13758931139) (lf 123159664394326) (lf 13758931139) (lf 13758931139)) (node (lf 123709622460577) (lf 936825693675831308) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162391) (lf 990895282181341206) (lf 3162391) (lf 3162391))) (node (node (lf 56628540203047) (lf 15033171996) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849485) (lf 124806918242318) (lf 121509793849485) (lf 121509793849485)) (node (lf 909387) (lf 7969786150348663422988) (lf 909387) (lf 909387)) (node (lf 3375437) (lf 6936768493214165762080) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1253521) (lf 112159112134684) (lf 936839987327385638) (lf 1253521)) (node (lf 16174686383) (lf 9371909855430677545006) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269854691476) (lf 1022439171941974048) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 974899) (lf 999895880608120846) (lf 974899) (lf 974899))) (node (node (lf 29139004465171) (lf 1026922978548154426) (lf 891820483057057854) (lf 29139004465171)) (node (lf 1126003273486385306) (lf 1008926169741606966) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14832853197) (lf 124809335242812) (lf 14832853197) (lf 14832853197)) (node (lf 14093884496544902529118) (lf 828743699457835028) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10478020867438799962124) (lf 131948911886364) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15503777987) (lf 131956025983066) (lf 15503777987) (lf 15503777987)) (node (lf 130307766132933) (lf 8559955859918876213260) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227941) (lf 7674566195271317061658) (lf 3227941) (lf 3227941))) (node (node (lf 3825541159) (lf 837768490630152236) (lf 3825541159) (lf 3825541159)) (node (lf 14966989003) (lf 1022407285298987028) (lf 14966989003) (lf 14966989003)) (node (lf 1859755) (lf 882782497342472204) (lf 1859755) (lf 1859755)) (node (lf 3391835) (lf 7231970441589584003104) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p32683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211440d40b9808e21443a380b8a4f7011c05c52798c66164a39ac84d0e6a01b23bcc7ed033a1f1c3bc5247a48e01b293bc6ab0c26159416282c303760c142bd86e724eb2064427885aa4e704e40455271893212840c8526f833e496e92d84c88ebf21443af5259833a49643b1475590a61d52936ca0f061628a2935c73d0e6549a63b981a0a4cf1e9c405874ea4cb038c08952638f5e1e8a21dc43b011529d61968a74a4a32b949288b14a4c31abc425c84f10961a1a3fac84d0fe9497e3b7925d90a21d1a92dc7f524b321343b95257864e2c5239ec8530e7949560a280d90115494e1949251865629b25abc0db011524c62888b56925f24c4497808aa49f132c39bc06d0e6e1fda926c06d083a491e9238734a4970e5c098854109961074924c7f5248f21343f5477f909a1dfa922c1470115490e14182810115490631f8266890b080c0e0447d88fa1a3c242523f869a0d2423d523d85320a5c8ef523b8f7e1f2440352398db20ca440847ef909e1fba898c44d226146f606e808aa2bb1b640a8915c90c71f243df4825908a2092380c6d9065246f233fc8630f6a1b54380867f05d548de8b98854a46b110428784dea467216440752318d7e18cc37f522f8786181a8edc6e523b548b6348829708f60d7c019522b8c96181a914c4230815489e1dc83f0a44b0ea40455223877a113427f84f6a4431dd490fc73700d91ebe42687aea43b086c2e9521b8ff21ece40587b2892311042485209899a482290cc59f0ba11cbe3978790a42f1ffc37f52158c5e1bfa41bc8370bd1484e31f8262a3c31b8435282970532478427c472b8e56215a8dfc0a51c411ffe36b886310ce1cbc39588550ffe46fc2ed86eaa39f1b5c1d98619239d4846370823505fd483e11a860686071b8411a86490e1a1a64181520d8dca217c40291daa4170dac1f847fd8dae1b943fe91daa413112c25b51b58d221a9423f47fd8ffa1bfc39786732369481e43287fca3b71b5c27184e10bbe476a382c6d50e094596370916490231b0c38146e58da6218c433872f0e5621543ff86e48e5b1cb440851a780da469c16e46e589c613842ed86770dc9481631786c30dfd480e0ef9084a4030cdc83151ff8df61c828fec6b308fd47a630d91e90dfd47ee2278451006547e63708302a3ef1b8438644bb8dc2057c8eb44b589761a5c25a51f58c6e1b54361832d0e0147ce0ef9082a3e30f141e08032a3df1b5435f86330e0147b610f85d08b2f159c2cb51eb8ade190c1c186cf0b5547a68e286ea906b0854107858883e315bc2b981f090671cbc41985e88f3317a412e883510b21e628f3c5e910aa219441948058e5a20128f2c8590ffd478e1e491e1878e00ca8efc3bf077600ca8b6d16d0ffd47762d785949047208c43451db8cfa1bfa8ecc5710ae600ca8ebc4530a5213e23f1c8450fc5475632a91d390ae216441f51d1a26e20f28e7c8670e561ffc431872f10aa1b9433b84dea39b18bc8e5c6d50e0147260da81f6a38f08d413351c5a35e218a3cdc79b1047213c41151c3844e09bc12e513da27a17a28e0c5e91006211441b51bf8dae137c33b86e8a37b0a3417551bb845a0a3417951b98c1a46de36986e48dff1b5437f51b590aa1b928d9c4df07aa1ff443287dea3631ff48d7c86510a91e76422879ca35b07bc32281f2a35701440f7864522f546a616d806d234f1ec439bc83b0e6d0b26020820f035a075215fc2bf0d220b228d2c45309e5468e063819a81df03bc07686a6a3430a4417d40b18c7e02dc0588623013608dc303519f8d321a9425944938926126c353502da33e40b41cc9024a33f0e6c1cb9028a33b00fc09f808a8957167c1d184aaa33706b40e951978d760b0a80fd197203e0e4481451998c4e188c2e7519787320e5480c44ab80a212aa8cac0510426022a8c9c0eb0219464610482d6a31f13bc303518d81d604fc086518b877a181a8bec2030022000412081c122fa09ca255c1f300620e12252c4ab094a1a9a8c4c6690879461e02983a3011546162b786dd0d961a9a8c1c0eb057204328c0c3ad0cd2174a8bfc03d016145f63d0877d90a61df28bdc20f00a206b40f947d390a21f4a217c42f011545e639786ed90aa1bb28aec2f10d0a13923dcc3ad011517662ec86ed10aa1cbc3da884905d6179434345d98bb2177434382eb1096213c3dc451b889a13ec36f851b22b945de3258410a2eb05640ae8032a2e721943da51718daa0a3436182f322a61c028b7d1630a8545b63958866a2b31b7c296844d22b145ae36f852d09e944ce89984f8a2d30df401950dfa1be37c41e790e08f6f1b543db87bd0e561cb443388050dfe177c271514f8c3a453a8a5c5650d5e185c8a5516785220b1a2c3c56d0b0d459617e82ff0d2217cc37c5163a26e20328b0c3610065457e36f84530a4e45761e184f0a2b71b7c229852722b30f0c27c51578ada0dac2c651558d5a186c18a86e6a2a7219c8a8c8590f6d453e052824ea29b0a2c175514b837e15f28a4c3a90ba5451e36a87fd0ffe1cbc395885510ce1b942eb86fea28b1d1c42887e8a2871b5438188670e561ffc1d9861d22821a0426f51418daa18dc1138701227f17a4433913d90b220d289dc28d05e144e614b81f2a26f219443151358d661be2899c45908b600ca898c50109e11736116822b13f5172e2e580890b99) (ReplayFast.packedGroup 6 0x4c4e35686e8a6231a1c42a5221a442066a987c7350e954c3614682eca617034c1fa5309842607d2983c1df20e14c16041836ca6070f0c898530188fe11f435b836ca5ff112c23f52fd86be11ea97dc07f08794be614882c2a5ef08ac14582f0a5eb08ac17752f385221a9a978c22b05e14bbe9238418a5db184c35591b6a5d708e411d91faa5d302648bf44fd877a13f2973c31d23414b7e8a384df0bb6177c96f52e5a26e137c2ef86fea5c700a414d52e1900a138296fc6ff25bb219c39591b6a5b7113423d52d9a38a1b9a96bc6450b454b56225847aa5a708dc13352d1842a07ba967d1e509bd4b3618b86e6a5970d5c3e3806c86cf189c1b38586a59308d413552af8c4a4aba963c14709ad4b1611085d2a587099c134823303e54b063d38732a57f04fc08652bd846a0bea95dc0ef02194ae606692b78e664ad63d38276a5671c943a452b18ebe1ca2957c6b10b0d4ab6282836b0896133435b847aa41710841dc86270a0a482a955c62724154a1621083b9080d49f613e827b011549e61d98830a4ef13fc932c44d09e1492e30c91b6a46b189c35b836b0b0d46c68d886e8a38708b48e1522d8c3246cc8f4d1b1236d470e18886e7246e0bba8ddc49909ad46ce22091af8766137a27ec4fd09e1460e10f85cea2e31ccc3d38278a2bb087c2e944098bf2102289dc349070944ce14c922c9d9f00d493e48658da649da42cc6d72365214e36991e88bb31b4c2ec485187664572058c03d0161213e36f9132909b033c9254849865245c22cac5670b2921160ba928490871b64767483b8092499241cc56724f120de36a91ae90631b5c91a448580721212417c631238520b619391ba90231b54408482b827e460a177c6d905dd15e62b28578820300dc08045938ace164a0e1c0390385071601c81c4838300e40e0435980760d621abc03b06ad0d6e01d835a815700d405540a7806a029a054c035015102b601a80ac822b012408a41138092044a08bc049022d04460248110820b00dc08240bb808e02ea05ec0470179078e02581e283cb012c0f241e180960782083c037020d0d7601d835c838f00e40e34103806e040a40fc6d922750dce026837286eb01341ba4371809a0dc21bbc04d06ed1c0e36a87028f2721643c947e190b21f8240bc859102d1a1e43286869033219440f4019907600623c6c83b0f191e0641d87808e8320ec3a04813907620b23d2c83b0f491d3641d874c8faf20ec3eb4727909a1c9a3e4c84d10551e2e426878a8ec721343b14757909a1d5a3d5c7c90f551e5e3e487968edb1f243b647e590261f923b5c8130ed5202e42288368ff7211442147a9909e1ea23e8c84f10311f1e3e387d08fdb1f1c41847dd8f8e1fea3edc7c70fd91f363e387da8f87202c41747c190161f023d3c80b0f4d1e3e405878e8f07202c3c1472590a61c923c3c8530f991da642987688e472144391473b90a21f0a39cc8510f0d1a1e42486868bd320e42f443b78fba0eda036c73b00d91cce39c806c8e631ccc03647298e6201b200cc72900311c9e39380188e4b1c9400c47bf8f7e1f244378706a3bb18b42b391dc85d71b6417542f38db20bca176c6d905d90bc636c82f08dd71b4c37547078daa1c1a271c6d709c5137e36b84de89c31b5c27044e58dae13922bdc5650af515f62b2857ca51f15c4947528b88464a2a8e4c051239146ae10791aaa35b01448d652a981aa45fa89ac6db226920d62b68834a54f192c8e351d78dbe475a8d2c6df2349468637091a0a337083c8cd518d807e4632255c2150955464e01f9192a30308848c052a5812e45fa0f7c05103dd07ce02881f283ef01440fb438580a60e12386c6dd0e1907d602881f483a701040e9513980a244e227ac6df09e913ce36f84f289f31b7c27c44f18dbe13c227bc6df09ed44c636f9130816b00f405a41b98ae606e21a7c571069d043601f810c8b5715bc2d5411d809e0472059c03d016502de01e80b68b1315b42c4458b8ada162a2d4c56f0b51169e2b785a68b4b15bc2d245a38ade168a0e8c04103a1076602081d883ab01040ea41d78082075a1b6c04306d90bee37082fa85fb1b8417e42ff8dc20bfa180c6e10601455636991548b1b15b42c646f98db61be2592c6d31649488e36f922283e301440f847238e4600621a6c3850ae20d3435352a38d4e03ec94f52a18bfe08ec11c86a708af115422b8032a53f17fc2fe80a123b116563198594a53b01441324b258dae1b64592529b8c2e06fc124529980a612d294bd01d0aee3f3a94ac44b09014a4e7028f1d02e6404a948c3c501414a3e1d083a7069d4a360b381731b414a2e31e8e4587721032712ce451aa205b471251798da645e2944c5670c6a1b1c94452878d5608b4919c32b250d215e9198856a513077c2ca52878c6e19fe369867e8f6b04ac8d4472f8e5e1ed23cdc79b04b91bb636986eca29b1aac30986e78da61b9a3cac8450f293dd67bb8ed102da36a2374c6d30dd13b3e116914c9b4f3dd46d3816d1d9d46be220851509c119fe37391af0cfd3c8628a86fe9e2f3c847048173202d37fe01f803d00863c5c80581731bfd3dee9428dad02da3dea942c16702e636628bcd1790f694a0e24a86a6a5031b64116832705d51eee3ce87baa4ff07ec65a526ba4d601b293ec06d24d602b240dc03f0086120425f85428e8f)) (q (ReplayFast.packedGroup 6 0x4034807821f0cda461c01e938308060ff42aa83f90be646642cf826b05094e0e9bd900b072a405c00f8fe10722403c33685c120220e1c02fc55d0879007e2e09011003e017a636c0f7012e0bd40b2401f8b82404400f9396892b1ce40f1401f803e36bc2e0901108660e1c6368c6f270e0f941f493830802100c945842109ae127c386872109ae44d43598323092a4aec2415387803e36bc9c2c0d7016d4e0606b83e5016d396e3ab874a9bff403c1c8939a895703dc353401f8b82404400f938e88bb038c081401f8b82404400f846b2025007e2e09011003e017e80683892719007e02f85c1202210cc1c3801f0d2e166c24f913b09ae155c241401f803e3f2c10d84330082461c2e09011070e31b463784ab26f6402c1c8900f1cb611749c086a71bfe094412a81ef1fad4e0624a842b09ad37fe14e805f1dae007c7e5806905623ff40bc9387020e1d5c3d144ab803e3f2c10d81d108bb007c7e585c1202231b463781b10d4e11748094355856a04321a9c58303a903fe10781ee815b16142ea401f803e3b5c02fc5c12716404200fc5c12022404c00f84692015007e72d84ab273e02b4809801f1fae06ac121806500be016c035808f04aa4e7424281c301fe0d4c1aa87270e7e02aa00fc5c1202210cc1c38051042a022c00f8dff071240342cf8385090e128479f93851cb51d0e034806500d607043c1875b0e864d36080800f014d02b61218741015a40341c4939a8e8301a40328011002a4d32056c4ab273e10cc0298243274648948058069015a1d649c040ad80ca01ac3a08781015a0d540e153a380d201ac10a82211fae3fc40d582a3020e4e640e053a189420472255c4ab273f405c1ca939ba6f6402a255c081048606ec2e09011070e4dec8058389072240348078e5b09564e7c9ce82551fae404c2cf846b2736163433185d2a73f402c1c8900f0712403404081bb00d60e1c0e181ab1fae167c9cd85d30aeb1adc331858c89574dec8058391201e396c1c4900d04860e1c2ba83552736163c2cf8fd7035612aa9cec0650ef649749c4539b810210b42e7538b88da404a9c0c107053a0a8c1718ff0a6f717049c09010a69b029c9a681028b8317041c6900d072e403c20081908b83396c1c9900b072e403c80983e10b820234047937b1b5d17062e0874b00ca49ea2e0c39b202e0e4c805838d201a0d241c38397201e404c1f0836d0b0a3f2c2ba804300a610cc03587570efe4e2c2cf85c11fae022c0d580d701ba070c6d782431fc14e2e809839320160e1c1c6900d06920e5c80783e108ee3b5c1cd901706da15fc23a84630086014c0348c6d18de44ec1fe84b10806181c35380f3036e00cc04c809d1b5e3df4072816d020512ae032806b04aa023c0f180ab0e7a1e22219c4ab20220e4c8058397201e0e1c03f839b202e0e34806834908664e2c25590110726402c1c38397201e0e6c80b80852736108c1b585cea73712ac8088397201e0e1c219839b202e01fc8c4538ba71610f42df836c8b03025c0594433895640441c9900b0866118c8094433895640441cb900f071a40341c3839b202e0e4c805939b010a10cc23f84ab20220e5c2ac900e88670d242c0836d086617529cdc4ab20220e4c805847720254e663c1875a895712ac9cbd00f07224e329cac2cf035607929c9c08f24f602a49c8c73d0e9112ae255938fa02e0e549c6d381201512ae26a84d102823b5c0a38ff102763cfc03f807100f202141c38c6d18de19a421e85d30baa0ee4321862706d61adc2c68607201606bc1c48e5b201a15542558483011a47ea9c5c3e120254e2604780baa70f0194035824504e54e16034806510761d943a6927b011a023c6d780b327070f9c1f5900f0722402a2aac3870aaa0f9c1f08daf20160e248068e5b011e4e0c042813b028e050479f8ff11dae12ac1c185d2a707396c1c3938309ad12ae034806501c649ec3a5876302220b3c2558fd6a707023c0348065090e128479f927b0e961d8c41d846d1dad4e062349012a6ff472c9bed15305d54dee06b80b2a6cb0f0c29684f8a2d3115c9b284b3023645a29bcd1d5236d4d4e8f89352a6ef08640e952258086489287bd21f00da1d943e68115002e0dc2877d0f721de14fc80153758d7647ec2404b718a2614545b85373818603047f25371812a49ea9b7c0cf018a395a9b6c76302214dae1cb8d38a6d33fa49b3d0b50a8242ba9b2c457096d208e35f91ef104620e289dc39d22754d8e0d581c096bb305c1528c9a92632d8c4988b5ca6c3161c1b3913aa6bf1c148b1d1630a8d4d7618c935b8c361baa9acd1c50dd54d5e06980b6a6ab1d543b053538c86181a9a8c6370e0d4d3e103921ea69b1d043ac43d787660f5a263d21f0fee131a950d2a105f54d2e30c86eaa69319f42ef84dea68f21b442f87050e06175c33991b6a68b06ec1a8858ca6871aec35353418c861b3c1c185a2a67f0ebc2ea533d837e1abc2bd4a2b8c3228aa99dc2912542468299cc2f50d4d4cde8f88606a66b1b3c35353338d72161a998c5e309bd4cbe323870ca65b1924386532b8c3646da547c637151d4b3635692cca6531b0c5d253278c360c6412451478d5a451c8ed532585220c02515c61b14554c8e4119288a6431b3c2d2531f8ace1b1c425531d85220bf298dc23b05fd4c662d685a4a62f08d49735315862e) (ReplayFast.packedGroup 6 0xd2e1a5836ca9c301341a392caa3130eb42ac9188a9bf0ab40ea54dd84421742a6dc6430b491dee094877aa9b303e42268164a9af0adc8c654d58132026c30354d3806e06843b887730eaa1cd40048102a437132c90d82dca9a316141b654cf84b602eaa0fc20f283d526e01b949aa99b023c1e780aaa997112c25e54c9807a034c045405f8756017a1abc389068e0dc41ab94c78f0e1f52a62c52d09e1530e2468112a98303941518100a97f090c05554a183fe5282056c3a90159496e92d819ca97b160c16454bb8e661ecc16b534f8072049c024839b269d52e610282cd05ad52de11082190b1152d69aa8102800b1f5c90f800506e1359606694248f7303743dc4c4580760e4c90f4baf812a02ea422c8451aca05ac6b84821988a05dc0b58bae902f123461a457b8af6205c41054b3978a15045e354b1a95a05aca4554af9a8214f46a454ad98a215046264c07980e321c66782a5180552ae0608beaa953194463a54a7854204ac08054a58242528e0718110a9430b2c16b54858b5e2d3aa40d4811a4a0e4469c527fa90a49fc64d5363854a4d8aa4fc66b0b95527609881291821526e90f94998eb2040aa4bc7710335311662281691779524e0bb8bd117822f1c5d5839b041a524aa4acccf02ee2ee2a49c03b008e03048d340918122029aa48c0d101862faaa47c50906d92b4e2b6856f15a552361678c26980f5234603829f17fd523615082a31915522e679854119f152262b7856d0e36172aa43c3e70165521610382011905520e01d8039191d52061cc83951a392feea40817502d62feaa40cc0702ce3112a3fc0c7019e2f129a6c7350e621cfc3aa934ca8e751cc5de8173180d51ce0ba9472a8fb065ca2c547ba8923162a3cc5f50bfa101aa3bc2b91a5951d669c85411a8151ce0bb8bac9a7f34fc66581fd196934fe1058201193921de1d0887698ff34dc63c8c7f0a7631d269bcd3f1a6214f469b4d3f8a8214fc69f547198221504607546f98e2059c624546d98ea059c626546b8ca2331aa34c123025230b4a168c10a8cf1dac3de4ad395a62b442d78ad4a8cb02fc90f54638fee132aa16c1352859518692e80ba9a5b15b42b98d2ca8bf15dc638545d8246044aa2dc04d009230a2a2cc0cd22e1515e34a86a10972100425b54558ade15cc0f954539a66150469d54518ada15cc10d81d4a89f143c22084e090ef15bc2b88499070921ce4398877011551361f0944b874a0db2a1ac03f286951262b6856f288f27944f585af13cd511603687c706b926562b6856f1332265c2d78994a8870e9406b83e5087951062b6856f00ea01cc2e7543f979605cc609543d98f62f2c0b981691826504462a54258e6a5092a1dc39f082150e60ae815923b150de2fa85fd00a61042696c21903a930ce6968d3f091a30caa1ac0eb012e4762176c80710c60bb2590c6b10df12c6e28a851116352c6658c8513164148661d192188e6f1cdc26254338e661ecc8c854318bd617cc133542f8fae1fda14dc1b505354e8609d93a0a85b03a4086445188a2047290cc215243150ae2bb8952a8530f0c2065427895212c435354258ee6067aa11c21303e5508607481350239507e0d681d0a83b096c82e541b83aa0b2410d85a4a8330a5c11c82faa82f04f408654158b564b442d154138b1a086c2c354118282464aa07cdfb20a2090c84d530b81b64c2aa06c66f0685502e0278192a813057c8f09406a7eb11349fa540782be501c8fc51e18d4a4782a03c605047208ec42754058d86472aa01c21903b15006367933aa7ff15bc3679342a7fb12041f5847ea687112c9a153fb8d82110496f53f9a5b21bfa9fbc6470a6e47da9fac3c327e9478627c83c923c14fd60af84f8a7e70e0c36784b29e431b0479052698e6a49a29f8c4130b5a194a25dc4bb02be18148fc53ef812e0bfa9f6c15f05f94fae2809134a7d3114c9f153e790c621bc8e553e5877a475a8abc6b722ad469628c91a4a7c7057c9b244fd8a3213f29f0c73f014d4f7e39e87a0a7bb142489a53dba396178417553d9843607629ebc3a906d94f56402885f0dd54f4e317860f082a194a9e8c22b05d54f3e1af834ea79b1a6416053cb8c1a1baa9e4c51909654f1e30686eb063227ea9e2c44b09ad4f0e89b91ca908f1e5c42353c186221baa9dfd1d10dfd4ef630686ad236d4eee1b58482a6771b8499d53b984b607829dbc11d01e703d407986a6a76b005c007927b27670dc49d8c7cd0ea14ebe3228262a75b038c08243fb8bd617e41fa43f387f617c41f953ab87de0f7c30353a9819e1de420b53a7852e08e418053a58fd6105a9d1c13904260b8a9cfc75f02214e7601a80cb0e5115fe2bf83e306d94e6e06380350092038c39886638eaa4e5a32dc3ad087a198c32d8606a72f05cc081477b81ca059c081440f875e17442c685d30c3e1742204c409081d1906320870c892b12543bd538f810a135a9c6c0dd08794e2e03f84d6a70f044400a81e0a4ef0ef493b4e458c8e39129c1c6890d2e11fa9bdc5eb0bf20fda9bcc7c70eb946660a284d6a02f1d7c41d500d812a02e2805c60d26f137fe1c787348b830b7c1a145558d6a1be21edc3db07d2181a237c12d01c6123408a445f88be11bc35344339cb649ea00fc01f1fc210cc06e8dfe8867007c7f085c1202210cc1c3937b20160e541c48391202e))) (q (q (ReplayFast.packedGroup 6 0x36460bc8d90abef566ca0a55f588261022af9c6250b1957c629b8640abdf14d438655ed808601042c64fff9b5a40041e78ffe877b0ef41fb55eb8fc60f42af4c69d0d4254aaaf3d4d5016957960528e04abc737e4121904eabc317f435355df87361cdaaeec4210ac556e6adc82f089e70a4c27955d78a46575aaedd52f0d4d445e328911682a703940a943598aee0d62aecc16d1b69575e21095a4abab1e343ba55d380a2014c2d547778eee0712ae8c3b307a9573e0ef882eab9b189c2c355cbab2a1952adec5672b7957261e1957cab8f00c41b0957ea45f192c91755c5812e0592785cfff02e63c2a423c8470cad570e0679258ab8312ac0b255bfa40e1392adec6c510954c663ce87fb04ba19540ed9318ab770ee41fb55b98d06202aadbc5f10ce1462e311918aab6b029430e824cab67035405946b9857e0b0c10b86b903a556c677a8f9302da3762ad7cf111bf205cc80255ad82f240128b0c6b922c156ae8fc85fb0c0a1c3434b84f887db3be47cd816d1bc10f761ee83ed0c0d56a60ba81771afd569e1d984e4ab4b0ee4abe55a381aa02daad0c5eb0bf20fc2acfc6310ca94586313858722c216227c8cf911fbd56767bb81711b513e466eb81691f21566e0298381006556662fc84f8a3834704272559781ae4a92acac8191079564e3258262ab23013c0c8558f87465622ac6d531283e16742c4558b8ba61622ac4d4130ba6161aac3d57f01120ea40e88588ab0b1844126558387e60fdc02191dea29316248a4858cab03148c0c75161839a4582abfc58d28260742abec64b081955ee11a91f88bd30ecc2f4880b10c6200c42852cf9e42110428a92cf10cd55e604b80b4a79b1a249e651e3846a4682279c6a5052a478c27c445b89e613d422d83c9006555de22c83c709e110be21a842e8f37077c3cd9574a7df089c94d44fd88a613f296cc0a5062636fa04cc0b501324fba2bdc60b0b5e15ecaba4797862a089c137915525361e5c430443ba5b2472a21cc439087555d62d79288a7a30a2c18393d0a9a704a4a69521b8266486a9a9c56f26a545a62999168a5431b8495051338d4a44ca89fc6d5227d4b7630692dc800b0e3400246638252198aa70c38929c10d36029834c90b30ecc42c53e78d864f9aaa0c13305b552e61cd9540a4b3039c92c4b1b824652e258ccb1b16314e6e091939a881f088420753618c4e4d82ab2c28d2ac950163179404a1ef0e3487b44cb8736132aa9ec12b2a792d5e0278b56a98304aca605573818a4dc2a5fc0c9297d55c6062927aa987049ca6154cd818a53329b1c1fb26c551a60989468a72f04a49cb5393817e4e4aaacc6cb2ab1554e09d9552aa0f086ca8355438436550a2bfc3ad0afd1ad619086b486a7086c1a954e7828a539a00ec1090039537e10c94de815b086c056556f84425412a68c3a929a1540e10a9502a98b0f0ca62556d817e4e22ab5c21703a54dce0629372a6df03449b74a2b8c1a28aa2cac6bf0b2920ee090883a90731afc41c482d8db220b2415c03f105555a6061827728c351843cf46418d9619029eec62927b946ae0d691aaa33701048cd55678c9609aa9f3c32927ce1c02ab2c22b06520baa89fc567227e47ba96ed2dd280954be14a952eaac705cc77e556190c62184374555f8b8e0d9aaaec15109c5556e91d82f08e0f45b438345dd8bae17749bf55598a6a1902922c21d2489555e10b81d0aaab0eb4336821f0ba9554e251811c8aeb0eb4962857529b9554640987f6aa0f0ea4a83446788ce11e4353542fa85e131287bc48906e10016026848d21ee001400187650229553e044808703de5536016811caa9701240938734a667074499981d2838708042bb81ab0385552629984b4aa8f17c420655458c96102aaa1c58503a9550610681330e69132e09984caaa7f03549525145a28a105a3a1c5fb0c0a10423a0c7410e8554f61518106aa77035c1f385808eef1e0c3bb5539804a0db23dcc21f0f7154de04f809d0c0d54d635b9516aa67036c21e550d81ae5432a98c83503e554be1498032aa5b00c40e940ff835a03faa95c63d0772188c3035529909e05860b0803296af04dc5ab52f38dc24bca8e9d1d30cad4b3696682892621549e23e847b0d76464a9c5d25d0ebe49ec007811084d3020c9c5426184d217ec130425f8c62097aa92c5670c5a20ca590c62516411ad68d086b50be61be2a91c3390585548618789b2aa3f21743a3857caa3b034c952551b845a2122a8cc4f7030613c2a51c0e329451176090845c89931fdc26455178c3e1622255c0f9095554560479514a2af189c8ab5515817e02a2a89c03b0722487aa88c3a10115538e09194e2aa1f1f34036550d87ca02ca80bc4c5202e1fc2a43c0d7290d542e987927aaa130ebca84537580fe0b8a00ec027004600740169374aa130514a6455078b0a1742a82c14705c5531e1ba94c706b5540e2cf81f2aa030e8c1c254ff81a653f61f580b2a9f7034c05954bd8d7652f2a7cc0d322fd525e0808755292d14c63668531265d53de1c58370a4b3048c92c8112a9eb088404554b58f661d9aa51c121296a528aa79c08f29e302fc93d54ef81e20472a76c21b230d53ae074811ca9d3113427954e78756157c26b4dff809a37faa72c01d0046022a00dc01b0042022a15dc2bb055a1a9a9e2c07f01064f12a71c0492441) (ReplayFast.packedGroup 6 0x186c98f867d08822d7caac8b91065a2a1c11a85332c66559c9538b8b03b609b413f86330b2e57d45c65559888214c45af531f851236fc5c78a4313be455442d86ad0da64c7c5c597030d861b245c8955916bd5c0e3698a4322aa216c3568289263e2e2c42a92070c364cc4966850d0bc619042728b9102960cb4abd8a869b7f1c4c5c88dbf150e0cb45824dbf863e506452189431282478c95e921115961a4414c815b13be00cc18993dd169202640528dbf0c4a0d8cabf4dbf9596290c5c381d7037e36fab80c7151721441e04b80328d8b1b0c58246878d0a19dc2f085d72c8d10fe3628567051a1a1c21f844116e6441c5c883292c8d441e1e1852b09f2052c376d1070dcd1a1e14686d30d0e1bb2b7fc6bb008200fc1625401884a103291bc6bb0522584ca005107a46e0bc23abc53f220d01663ab872700b20402b4cc3b92d315666acc870cadfb18e4a0a56a5835e08f22bcc6132d4a15e2b7dc60507e13c2e3218383082137ce7858df2a73f4e7c3d6919095d3575c57456f9a26e47d2b7bc32d087547ce19691f2adeb18f420356f3849e032412456f1adde151c06680c704995bbe06880cb04994b9690392e4addb0ecc96753c986fa101a50cc68f0d124f22224c30d1431111e22384490e4d5bae0a8851123b55ba605195fcadcf08ac40f5649861e5922b72c31113bd5b8e8fa8b04adc329ac1948a72adbf262c8fa89aaadbb148c20447818f021ec28bcc311065245e2b6dc32d16015b661948b00adaf0ca458256d5a3ea2be2b69c6c316015b46317870484bf09bc12f479b84de1e6aa4bc0e50252525ab67c37f28295b363619648a7db0c749f656cb878613e241bc31d05f91c1e28a8707106d5b262d78b98ad8f191c20356c587420e128f4c6190cfa19cc8f491aea68f473c9a38703100a19f4b3356c3901e20348f291372cce19f438154f5875a53d2b60c74b27115afe1e1917690b318740528858ad7b144c3609214ad77113427d84f0ad731b0496f522d8a2a48b2b5bc6b70b1148be119922ead6b051404583a107561022b59c37908115ac6014802d02c95abe29983c322ea0df48bb53878ec61e2c9c354e989f653a42b196ad827a464ab55c3b908460fc2b54c0b52af208ec18056a7804e01fc086523d8cbe5352907c6232af61a8c91e920ea45708d491556a5a4ea4bb2b51c44d29895a860a883b32ba2138c29f817ead3f0ecc405449583f61252b0cc6a32c31483e370920e86b30e541ac55ad82e656b2ae3c6272b8d462e36f918aaa830834aa053fb8a224feaaffc61f2bfd4cd636f9334ac3f1afcb0f55fd8c4657f2a6fc52d2b914cf630b933c836306c4a6f5493825e524a966c6ad25995a7604085d4ad3716fc91a5179a2f24c32400c309061a283a2f2c801100e212c43185e505e15a662118406ad2f0c1c52a5695836607dab49c56f0c7219c4b48d4d525515a3e3148554abdb1894af6455586461552b46d23725015a2e3168652ad130c9c52f568786a216b49575281851a4a02aeec51f2bb9597e367965ea26344c4b42c5f122695a0e1a4836cad0318f4205567f8d0246bab3ec4150c1e195ab37c44d2cdd59ee3178652945f183c51753dfa7be09cab1cc5292c7159e629c8720a45f1b7c91755ff8c7257fab3bc43101154cde31e9336acd71aec23d847f06ca59aab32c4cd0a425992a5bd4b705c559d629993f2ace74d148a75671a02605dc702566f82964d92b36c3a7090559ae085808a94130d44241497facd62824184897eacd70c1c1868998acd3069cac056678a2246ba24ac1ab092a0712b32c44b27e5598e22685012989598634084e4ab4f0544ad3565f870612f2b2ec63d0c46108c19b8670ac9708acb2e5649851a0ca42ee86e72c92592ab2ec62f27cd4dd60409374acb717eca0a56598d9e0dec25956578c72169aa8dc6372a3557d61b795f50cad0a3e2b5828f0d0d595636784b6aca705dc70e563988a61b7c36793352c7212cab28c3132c9f089c13795b4ac9b08b418680a504de0bac3979584ac97177421d564990aa17848b98700a66b15bc99a42f3851a0bcab23d17905d55916acd85aaac8708748ce564185be074ab1fc07f05091ae619e86b8a623159498892ecac7b0df41a7563b809e0622b1cc29309e60e048ba533588a64cd2b1bc22b27cd58ce2999632ac6b0204961533190b621544259207266158ce3259341070645dc3a184090772099c1d6827f27191efe3df82f2ac63098410a92c2ac5f0c5421d562d8272047296ec62f25b9478610a81f48977057c29491e1097558ae2979408a2db20dc8b68f20ac5354dc0b255b9861a08ac30895b88a07140c8af5627812e53ea9bfc32b0c6e08b49bf56258c9655f43028266ac4709fc13056218c3e161ab0fc6330b2d48ce187822b0c3648cab0ec28b2c3708b41785433841250caab0c30b2ac1562e0e895872b155866346856d23360b02b0bc6cd0d4d585615886a6ac27010401f82c6ac2314ac997560f87061b3c3219414ac1b18cc89f47998ace18d40ef8798ac17057cabd5609882655f2b03c63d084619c2b02d25d0179580e317860d08754f0e9e18854aac35584421520f8c7e483ab00c623008600f4afe55ab8a5e057cad555ff8b7e19c28fbc6cd0a6a47daaddc623084656eaafec4232bf70ee41fa55f98a6e4cbaae0d5372b81)) (q (ReplayFast.packedGroup 6 0x2e8c3d487b51746196c5d286870a22277c433872b171a0aa454b8b0d149a4ca48a187008f6b196c5d286870a2227ac5c786af8632293232dcba50cb62a5c1968b0c8cb72e944af895d046a0aa435792bd28320bfc34c86a30532056c0198ba50d5e2c34994931715aa1a1c28891471746196c43391e50f53138c1d98701a7ba2d4232dc2350dc21a1c5d285110a72257c4ae92310dfe2e7431592a723e20dfc9a9827d0816168c314865a8d5f1a1c288831f171a48345d142a9a62e2b5434385110a72052c9088305063e2e8c3ff86ad24624fec5ce963316cd0a9e433915110d21ea443587950e8e185c115828b060e1abc0df933d0e02092415396f3055215f41ca820b0f692e5636b85370c822e742988b67161a2e4614484412b792e3e5d289df238a290a5c6c305063e0c745d18ad5149a186c35686e684bb18d412e468785d61a1c4f54b8b861e08ac1958b498c6e19e2594c6330456187489f468796921a1c52646fd86522c32343c51b16fe2ca459a81510e3a2e8c30d868716a2575c54b832b23861aac9058b948d0f1b2c402830d02a20ecc5c595a709c61bf43434b8b84560c3436b95a70c3a1a042f44b29965208d44af895d1716484495e941902ae056c01983c1254e148c3259567082209ec1bf913897171e6c594cb4916522a5c586832d0c6e1b0c28d8b7f17161aac3568b9515aa0a444af895d063a4b9c41b94190c0a08ec975814b02ae1c1c0198b6706fa0d8c1a74b8b952e2c348fa88670e564cac5264b498e2e2e92594c71d1745290e52186ea960b05cc6f84a438c3629324efc8111619211e27084410cff14c45b344bb8c1e18c413788472b690bae25d8b8d05d62e3a25dca430cfe2e4431789df09762ca4115830d169119fe1758b8a887f0e7c1c242eb89762ca433f8b05051a290c30d822b13be0c44375885522e610fc17543c98d761b7c2fe83c92bb54c1e36f95e109f12e3e38d8b8ea3cf15bc36783830c86597c35385ab01e60a6a8e5c3c508212e2e3898b8e970f159430991e722991b1642a86ea8bb308ac362881e87b31a0433a867b0d0617621e9c3d90bb60f4a5afc56f0ada17425a4d3e7160919fe33f861b148519fe25d8b292dca19fa565d6f910a919fe5c884bb16525b5c5c884bb165219fc2f08b050e021b1643188610dd519fe5c88acb10aa44dc36291ca8cf319fc5a4867926f92d268e586730cfd2b2e4ef84bb27822ca2543c30f2ac9250e19494049283183437347998d864f6a365c30f0c3608ac3de885f02a21b9c33c82f0887f14c45af864709762ca429b95f90c822c1434487130e2a2e2c1938b8f171a2a1c3068a4304560c3c365843f04da1aac13092c3286220d45c346cb97161e643658aca8f3318442988b5f09762ca43258b8b160a14dc3898b8f087e1aac5c3879922ae2d243dd95b513bd1eee3ca885d0dd51e660dd81cf04924b0c3c8834122e6063c0a5881e84bb0c9c94081df0f760972365c713171e183425d8b29160a14c45af830b0d5a10fc1158a4289771b2c3cc931d12822b2c365879924222a1c5828b8b03be4e9c0fb84bb1486250c83851db8d7603fc0f782130581461610d81d2928325045c386cb0f324e9c25d8a4305fa0bfc34c82910bf6506c56581bf2092250e18989de92831b2c3cc92111286250417e829120bb4e9c17e82ff0d221a6414c85f30bf608ecabf9415069200ca5b9c297047247e23ccc31d15960c7c5c78a4322aa215489b885d0f2a277c18286cb09761e6c543833706721e645c687152dc62e423ccc22704de56143cc8f928f370cdc953479982d23f82365c6cb02be2dca365c6cb1722290c3708713171e186c3cc8b4913be1e6c17a831d159641749fb86890d2e1b5c35391850d7a1b345c58b5f160a159c22092cc8f371c4c5c78a4313be0c6425d8943128250643cd91db05224c5c9738b05150e4bac8c28b8b03ee4c1a8edc79b2832476c313836b2afd1e6e35d86b723b51e663658b910e2613641e584bb1486277cabc850b2bc91b2e36b84bb1486250c4a086cb0a1a14545af815713be4f0c3cd8b492af2187405283b3160a0c7c38d8b8d1be2506418991f115963c2c8f192e717162a1c112826f0f311e6e1dc89411286055c0ad84bb14860c7c38d9419171a00cc22b862f06fa3c2c1a7917717162c141b08a87170e089c3cd53c38d9614545af850d0df613649e1940725161c82a03c9df0976290c5a495792bc94f0e5c784bb0a160ee47858b8b0c661afc9e189df26ba290a993c3630905476e5c394190976290c56581d7062a06fc824505d959612ec52185730ada075c5c381bf19191b2e25d86cb10ce47940a591db09c62e3c1d98b491b7f0c7c9ee46cb90222c1225dc4bb15964c5c5439407171a290c13792e70472089418e82910d7636fc5c7861b13be2c1418c832d17224fdc3658b8b03ee077c375905d10ba0cf43ca82c103764c9aa03c4bb15964c5c5438b05065a5c0225dc4bb0d32501c9fb8b90a80f12ec5828dbf171e1ab452183150c36250c4a086c3065a2a1c11a9567254e084413f9139171a58cc31793f916be143428a940916e54c7e1e3834e897736fc5c786ad14860c5430d894312824c7c5b9962b2c16501c25d8b91150e14345af86370d824fe298fd31f1609556622085152d714c7e6df8b8f1486455442e87fb104a) (q (ReplayFast.packedGroup 6 0x297c9738b130ae607dcaf2937c928f15bc97b857303ee57944a38c9f12b61a8cb7f868d058a297c58982d1183e03a48ec808d058217fc97395e1176a16b468b81fb0ada172c3268337196e55a45ef4947abca297c5898bb50b5a345c01c868d0d460b04162856f0ae64bdc0fb82cb040a251c657846d1961251e2b7856d0b962c4c52f82cb0266527c19c871f0cd2327462f8cad0a820e5c4a38d64976b57942ff8a5f25ce15bc2b992f703ee2c4c91c960b176a56aab05d5e514be2c4c2b7857303ee4df664f95e115352ed634695e50d460b04162856f0ae64bdc0fb96ff1626297c2fa85ed059a0b2c60e8c83009e04d419b82230ce24df45da938501ae59da9becc9d0486294a97bc5f50bfe099caf283370bea17fc351868d2c320b04914826299d32c4c52f95e50ada15bc674871b0646172cad59619247333941658cb49a2f321c64d82cb2c22320a674c5730ada075c5898a5f2bca15bc38d85cb2b5633941658cb5194a4df437b8d4699a315bc2b685ca94bf2c4c674833714bd32962b78573042207ca56bcad7191b01442fa85ff04d5308e04a956895af1a8c97b4a5f94be17d453bc5ff04cd297e611960b0ada29dc52f8c09191929deb0589fd15ae2a742b68a8d0c261aac674830514ed308eb0589fd15ae2a742b68a8d0c261aac67483050ae6075c53bc31d14ee0a34115964695af33a41918ad698132a340df89fc95af2b5caf28cd095af2b6c2b9856d03ae3234af28c09285a308c1678ca52c221c6c68b923915ad58462b78573042a07ca674d61119d158ae3b7819aac2358acb0586a32c225a5a4f9c9f3062e0c2459e49f393e60c2c4dc56bb8d465a5e93692bd13fa262c1898a5ea4db49b459e969715b958aeb0595e50d461a34160962b2d1315bc34695e50d460b048bd92292d125aec186963313f95aeeaf286a32dfe17fcb5d8a77172e0c02b5dc68d2bca1a8c16092290ade45ecb1956b9983a30d42c88c28ad131a34af286a3058248a42b7917b131a58ce2fa85ff04c958ae2b6857300e6074aa4acccf18ca05d4a4a94351805584ea1a806f254958462b7856d0e3656ac2e58d168173025405c876eac1715bc2b9825103ee329412895daabcb551c589960b2c220c9caf28ca4ac2317d419e85ff2a8e098c54d560b8d460cd42ff82fb1675578619395e0abcb17d419e85ff2a8e098caedc56f2bb5578659981df14ed576e5d08b1303be2a6aad5d23905514dae9b5839b073234c29b5d36b1a8156661c7838d1a8151362b685712899547e30986ab2a3e4bb2ac2c3950736347aaa3c56f0ae6508a97bcb972af5256e47a895b03be23528d2d2f719012e5e0ab815b23b12b5e5cb91a515ad5446b448ab0a9d353a452a898529db0c4451454e9a9d22cf418c89b8a9d30c3c18689f2a953035400d917ea9170ebca35c21f16bd517e630824118d149b69368315061e2ac2a04c56d0ade0884a04541ba7fa0db2679cbbd19da0f3c679540987521742a03cbb118c2090c62d53ed98b6319414f8c68a7b70ebc5af537da6fa332a9e1c08301022d7a9d3ccc7192e090c5e55397840a08246424c09991a33441518c08a6fb1a3435182c119ca326c684829f0482283a99dc3e506d94ca62b7857109420e12981c50506d94bdea2f8c5aa5eb522c63452b3a8d6351a0f8c21503e148e62b7923896f3143c5bc5239a47216bc5d052398ada2e6a914c56d0ae655aa8fecc81295231828d2c1bf149d450e64b85771a4144fe00793969e17324469785771a352e965fb8d1704b632d25cac2a10546413a5c7c3ad16bd2e3635d961326752dfe063812902e6066a5b3c52109692d467e78fe9048636d259ac5eb2a8d2c3618a831910e52b5622591fc952f191c1dc8410949b01d403884d6948718f402983b9245128661d083ab080d27aeabe843f22ed277e31e83c30a5a101a22dd57722ea116a4afc3171281257602094ec908f0a449f644fdad7617f430285f1099a13ec22984fc8f53013c02984bc89fb1ea423f847d0d6e13f241bd2b324f51ea626686df285a53a43d484b489fb13348d284fd08a60d2c043839d2326286423f47b78a76403a3dac15f2b561a6435295988f53100c1fe86068e0314cc0c646fd855e4ffa357c2cf03c91a1e02995108cff0ee41f28349081517661dc835f2c790c0e148883685530c0c59a82a916fe257c4ae85d9281114ae8728e0502f23c72181c9eb0a560aa45bf915b0cfe052c43391510d0e0c0c37e8ba48d0f196c526467f85522dfc295852906062e941e18f0b173a1bf48f7452b8a561766154852d16fd14ae1818ba50d0e2d9c289852b174627ac18886fd171d14ae154930316fd0c0e181814b05522dfc29583c309f21a5cb08452b855214ac5bf430393d60aa45bf8b0d2cc62e8c52683110c361762154c2a90e262e8c181880510be27ac3578a4286070aa434383030a1e19fa181c2a90e022cd44f587a902962dcc526853706320c0c3208a97161a2e740fb81df20ee0c745c68ad510b61ab45ca47a9908e0aa2380c2a90d0e27ac0a88531289e2d9a154c9eb0d0e2e941548b350f6a5bac5d189eb05522cd40a88687174a14443d484e10e0219f43db47b585522cd43438ba50a222014436923916191c061828323149a4bdc56a465b861a4bd2154c65b0d0e2e9428889df10ce47943958b8d0f6a) (ReplayFast.packedGroup 6 0x1d4c3ac875f243e0e1ca40838b1a360e142438115059e58446544015866234740488cd5025603f401b804f06661d6c3d88759132e2f9c02387310efa21d464782a32982040462480e1002a07044c48bc1048632f416d82d8931315cc2b8803d220d21d61988d1d17ce17d42ff856d0bda15cc9148cbd230a466c692867119520994328825513111d6e1988a5f006e0cc468e833301223354095921f009632a40488cd50ada1d6c1648c8f054621d23adc0fd0d4615bc346917b05890cce1c3839707162a5468f433186623124072809119aa04ac199829d02021d6c3d980fd0d461a34162856f22f632a4a508d0a866702441988c4901ca33540958ad702021d6c3d9833305b92b5e0488cd50ada15cc1a6c2a303ae323a198c09119aa0cc4638834d05421eb619c8cec88df091c4b9434d866231c41a68bc108de024466a812b17ce342c47287ac88df032419dc34119790cc619880cd018e0cec65e433181223354095833103350cce2b6856f03f208341048d25197a19b41d685ce8663024466a8331191e11bc14e833288df15b42b981d68667024466a87710eaa04ac08343318ee21d54a9e40918ade0cc41998cbd067e31c4094809115ae1dcc23791811a492b5e066819a88df0ccc65e820b067e31c40668129194600dc3b1873515ae2e3a199c33308de0246048833102e62f041a6d53b1a410cce0488333067754fc5e04333869a1cf41998be7011e029c9148c8f048e3022199c0c708dd02465988c71069a1cf46248333178205b4048833b197902460648c9d01210cce62483331959328e0258cce86670cec65e8333194603941a6875502de040414e82a51a5a323a199c1430662035c01e834d0efa04b40908d1f184e0eac8ca8b5719520864647833319da09049b14ccfaa8e32a2656cc71166331241a683778eaa1dea198c0371a3a0ddcaa38ca914be0cc465e833f18e204a468581fd0096094c59892b699470ccc6764c9d8ada15cc1219377191d0cc6198846e98bf552c3a5433197ce0cc45e0808f2a8e32a452f804b06ee00dc0949229191e07eca854331866215cc2b6956b191e0d343aa8ced054a4aa404b8c4901ca05bc080812908dd30261988cec980315b42b981d294bf34744cbc0c517cd0dde1c38c00869b551c3b080371952012c52f8c270242265c5c78731069a302468e434d9952297c6138761171e0d343ea83ab073e0eb468f8d1b1a4a12342c88376981303440678cbd08df0cec638434d9952297c61387610d2a1a8c34d856f0d1a317c68f9457069a346c604846e98bf32a452f8c270ec2051c62f848712b6348c2a784d698bf038c090811518130b446854b8f984e15bc2b8838718022e3c692838f1a360e14243883a971f08845c74a77870e1a54351869b0ade1a3468f838d28ae29da600c56d0ade300252fca5f1a153006a6e948094bf32a452f8253067a32f252fcca90f420cf465e81fd14be34740688277166315b42b7864d0ca2172c6924a5f99520cf465e81fd009600dc2b791811a4a2b5c5988731019a297a598c12914bf0cfc638499783fa080465e8a8d1a49256e243856f0ae2122c2478d1f2d8a346a45bc04b04021cc23d6cbe712b64e2472d810085b7302c6528ca90d4615bc34682d505b648a40ef8c8f058a0a8c4cb42db85b604bc4a342db8f5a0b6c61347ad8f5a297c59888b717ce03044a3c34118e122de027803f01d2476404681ff1a16076c02585f50bfe2f9c1358947116e4c3a598c1ff1662309c1678b31184e01a40328be7176b02f49c3874a8f5b48a452f87ac966315b42b7838715ae47b46924ad7870e56141c78a95a652346a3d6cc0b025607fc64781ab0546078439c87ad05ad2a362b6856f293d297e1658d0a85b7297c16781ff05b5297e16787ad0ebe1ce452f8015022129de1a68d1a94bf07fc16781e092b717d42ff895b04d63294133495b97ce342c472808f017e251c3a5878b002a15bc2b981f71952256c61380e701c60b446248c0b03c207fc0fd8cd51056323a4adcbe71a16239404780bf128e49743b7874b0f160384051804f12b6312494f80e5007e302a4adc04f1a161a542fa81870302348c3868c710b62256c01f8b7f1815256e2b7857303ee32a400a943912b60b2c4c58cd502ee0cd4676495b83c229940338511033d23962b7857304a2096c47249478ade15cc05d94cf04a223960fb8ca891a7339464d829f1a1123462d782a890cb059c91045b18ade15cc43288d311ca16c446881f300f62b5c59d45b190ca09442d88ce9060a5aea472c8650bea17fc0ed826a91a721942d88ce91626297caf285f50bfe0b9493688d303b60b2c1318337199d234e2d88ce905ca49b44688ca50bea29dc43248d190ca17d42ff88d104c521962b985b10ada075c5898a5f0ade07dcaed8c8310ca0b941938c092a2121962b7857303ee16c42b681d71626297caf285ff0d46327c64182cd183a013c43291f9285a2e5c60082a311c92196a888865037e28a2468c337194521965988327151916c62b7857325ee07dcaf28ce91626297c2b6894712b60b2c9148c9d176a2a544688a8d11a62a742d892f70ade15cc0fb8a5f1626256c16582cd183a251c0279229176a5a2465145b184121a8c34682bd067230044328c5f025616c42d792b8976b327452f825717b5256e97b856f0bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x3344326877908392f8e01c926897bf03340638bb697a75664694839b1a5d2f06026804b19552e960988b8f825e3372598c039006a2eca05cc0fb0172067254ac0cf295529a601b803917fd205e62c8d39186a570c161cd41102e34ba0f8d2b3055103ee0f88a9501f600545348bf3289a2f4c5fb85f50d4617b4346833906820cfc5f182c30ce22f7c1508ad295af0b34a5141f181f600540f88a6988ee2fca0f8c01501f62b5c1d4946b17ba50245ef856d0ae216b42fa86a10bfe1a3423f948f17ca099c0f88bdb04a60b2c536857914d12b5e2348bf28df315b42b786f8952b03ec5ea49978bea17b48fe8671055124ce110919c925f0af4a28490d8ada15c41d4930292030e7498146178c2e0c3c94348fd811e55a207dc0fb002a23f42b68571074a0db42b78423079623949c985cb28922f4247ec0150bea17f420585f50bfa15bc598466d874a19b41b648f98f1e1d3a2a9c56d0ade154a336c3cb2725154e336918286631a842b685710d1a0db41d3847e81f70054198855301f631ec2b6857107d60db404180b681f717d42fe80fb18f5154e19880150bea17f44cb855301f75134205944d008617d42fe86a10d4615bc029913b253e103423b84ad01f5154e2fa85fd0ada15c45c7840b074a036c1b68553028a2b5a2a9cc550bfa17d45c7840b074a036c2b6857106da56ec2088553030a243429b85b10bfe1a8c8fc85330d4213dc021809511f2022c0fc8d2b179634ec6178035017e53c41c68c5e91f315b42b8836d0bda01cc54a8555125e054447c88fd121e240435593fa925f3234a20805100e615b42b7892e921b17fc35191f90d4217f427b80430d2a1a6c2b6856f0d1a11c4951807300a25104646890d18aa0544497c935118224bc49985af17492e3e2ff85fd0142010c34a86a10d461a6c2b785730d1a014c89d929f023645a423892a2932f00542fa85fd0ade23944cb8b31a27614cc20647e9a01a1fa256bc0430d420214038966b152b1a84346836508fe04f4a72810c932f17f400a88e50bea102a472c56d0ae20e9499d4331802a17d42fe833111ca265c54a80972a1a103254ac0150bea17f42b78a950302104489d848718262f2c617883b011e02fc3b2874d24f52a5600a85f50bfa513420645798d5615e2247cc33091e12242458c28891f34a42478c2c932f239400a85f50bfa265c2064a778ada15c404b83eb260a53f24c4c04f01e226224cbd44d18f5239600a8997289a239252fc5f50bfa102a4cbc0150bea17f42b7840b12f714cc89d495b8d4215b42b8868d0752506a4a3c54b0dee142a198c01508ee0cc447284771a8523960c18c7a8663005423b84710d2a17d42fe86a10ade143463d8411030212dc89d409187424ca200acd21002a0cc400a80910ab23472048c0150a72152c0488d2281471a54350804f00a612e200ac0a30a5a005243ac66f27191ece9a794628eb7095cab44733828210fe1d584d682ab1da40aa4015814617d42ff8d0b002a31c41a08185067e309c66a8be704ce239419dc2cd14d50056690843f1a160cec00a8c0b0ada15bc3d9850b08da0f9c68f8bc1006a031c38a85cb1a4a51240bb8ced066a0cdc5f38cd5197a011c12b94b92d810cee3ad8d1f0e6634742b6856f05d60aa42e585411a4a31c4328833a8f671c4c21f47ad81d2476221fc43f0e671c6c1758015181617f42f68d2108da142c68f84231a3a0e5c2a087ad18e219ac09e833f261632f466a81330e651eb62fa85ed082615044a38670887f15b42b785cb1a4a512421f87208eb70054605846d1a411cce5f38d1d01a208242fa85fd008e1ccca41895d08151cce00a8c0b0e6646a43d982dd2c220a74654942d29191be633485ca887f348437c8c710eb62f040518183189205c421f46f9802a302c3d68bc12c261be462447ad82ee10fa3adc50926ad1be60b5843f8dee33b2199c68d06721be2051cd211a460054605811505d6028c075846d2a76347c5e08be70a7a00d402380bf18e20cfca0b834119aa060414e8d0b197a04cc6138a7705b70b34a1940a3822a028c5e081c181ae0f9c05b40a3802a302c23680a318920bac08a8d23002a302c34a86a11a3e14f416d8c71038212dc19c834119da32f40b8824512f50b6e24384891a360b662b78571087d070601f804f01d24a7a08ac5f50bfa1032048c0cf002a302c2b6846d1a3e04c41cb819f0ee61ebc3fa8115053a024466a8ca328ee323ca418735098a07ec10384891952349490c8d1a822b0054605942d184e256c2624091826215bc2b982dd03f207fc0f98ca8802b024466a812b05b2005416d8cbd0eb62f0401e81c1066631c4a3780cd012e3484a9d8d1d022a348c29f8d0b033e50dc3b991d90f5e03c416b82cd184d045616c8015066651bc3ad8bc118e23484a9d82db197a03340488cd5038204ac0c38c2701c60454082433385b617d42ff856f0ae60ccc16d8cbd0122335468581c101fa1a8c3468ca92c66094c165952314ad1d6e16c801502e631c40bc87ac869b17d42ff856f0ae60cce13381f68663156c63842db85b2005416d8bc102e6251a16dc34105b20054a9f946e85b3024466a8209040a32f49148c8e802b0cc40488cd50256005461380e30382040452f81148383024466a856d0ae60a741a6411581c6012468e809119aa04ac01b856f0ae2) (ReplayFast.packedGroup 6 0x335c02687370e6212343aa8c1f0ef6262462041e1802a028ca26847703c2041c05c80fb174a4dac1bb80470b662fbc2a08bea86ef028c00a8477289a03ec3bc8d3118222f1c0678a770aa61cc41bb94ac8ef3028c00a8477289a03ec0ca87790a8251c45e28a7728da52b454a87ad81ca526a3bcc0a3002a11dca2680fb152a154a0f0c5f50ada17b42b78a69245219c40f045b38ada15bc175895312b21c7c4684553814603ec00a873100da1d543ee84cb18222f1c3bd8a7718a1041e2b6857303f2041c106820703a6321a083c1f90ade15cc67281ff03e632d205cc0b901f62e9400a80a3289a4dac083855308ee30422a9c0fb018e00d400a856d0ae20bac4808477249e01346064107817203ec0638035174a0054051944d26d605cc44a9268817303ec5d28015014651349b5856f1a6e51d405c94710aa6337410681071a5244ec256939b1859041e10680fb02e6031c01a856d0ae601343988755020e54f414e81d71929154e07d801501465134a3a80b928e234dc9b5854119b2083452f819981f600542b7913b095a4e6c61540b9802a11dc051c0fb0d421a3405c847f01462f2c0b4817718aa33fca6b8553014603ec2d98199006a34ec6a38ce117e6011c04794b90e9653c22d9c0a30d421a3423f80fb0b6600d4063816902ee34ec62a8cff0262535c5f98ce1008e154c6a3839b041a493a2a9c0fb01461a8434680150ef20e9423f816918aa2fcc047817719fe535c67080c70ada15c41b683cb0aa658444978cc719624e5c64b825504864f7ca5f45b381722f2a0f0c95511a2253a051c7790df21de405c856f0ae6028c04080dd03e616ca051c0fb109a04c42b68571002a1de41d2836d079602e42b7857301462f7c44081f303f22f2c66381e128ae44ec5e9945b17b1078607d80b90ef215b42b88015074a0db4426868d11022f2c2b7917b166215cc0f981f901462f7c09883cb0d4211fc02187ad011a02a444581e09103028c05c85b3979634fc07d80b917be2134098856d0ae200543bc83a506da0f2c350868d08fe15bc01a88b68147213405c856d0ade32945f1804f00a6028c446888911025ae4161848d0b662f945e14be3994a00543bc83a50ada15c41b680b900862f8c5e58be5994a03ec42681310ada15c400a8779074a0db41e586a10d1a11fc2b78035018e22de45b945722762f4c5e087310e7a54545f948b781f6031c01a8131002a010c3d6808d01521cf46a38cb1073622da0f0c1e124d52f8e350856d0ae607e493f966b03a9222e2b68571074a0db42b78047110e222c5fb85af0846223a0f0c39b03c22fda5ecc0350ada1cd4767873f048654548cd8bd88cdb082c1018209193651dc67241e18ada15c43368014802300440f04bdb84424892426c77901722f1c2b68571002a0e941b683cb27262fba3bccd3b01f634cc06780150ada15c42f680b90bfa0fdc1b6839d070e0cc4a2981310ef213143fb87f50ee621345ed8bcb1a5600d40b48177009a315467f921f29ae08346704bdb819e0682426c0150ada15c42f685fd07ee0db41d48d468ef303ec69980150ada15c42f680b90bfa0fdc1b6839d07520e1c04480870662351c3bc820d19c215bc2b9947703e649fa40bcbb328ee2ee23bcc487102e514c2b685730ef200d4598947703aa2ee414e921a902f53aca2d47798262033ca29924e817303ec00a88e5017207c60678d328173005405c88e51a6607c419883cb01f652743bc936b28a64ea20f8c01501721de447280fb03e21ece62a8167182507c669985f50bda54fc33881f08173005447285f50bfa02e4a1a8053081502e63d9801511ca1de407d9453109a51dc05c942d021a302440b80fb28d24daca2980151a8e2f8c19a8bda97c715bc6288c3b183200e410380490e6e121c246913b189502e642680fb056e02e462a8bdb82d633fa05cc5ed109a51dc00a88e50ef24dac07d94530bea2f8c3388be7017204c469d40b98bea17b400a88e50ce251dc07d80b9181649fc5ec8be517b5302e10e945497cf08742b7857318b2314461d8131040e2f940f98c3c97cb00e45f24be38ef22f8ca3d4be5809649a25f1c01511ca1de407d945328922f8a3d6c04f0f592f8e07d8d4102622f9a426c01511ca1de407d9453174a21345f1944917ce31625f1c0fb174a005447285f50bda193433895a307962f8c5f28be6909b1de400a88e501f617d42f68c0b0c9a19c4ad183cb1a66213469d4c0b81f60054472877918aa05ac6998cff066e07c240bc81728f530264728c08902f512440b4c09804e17d42f692a90ce1205e07d80150ade30d440b9259090e44ea3d9c01511ca1de49b580fb28a6010c350856d0ae615c43468087010a01c403f811f06da59ac23f942d03aa1eca5f3c0b917ed2f9607d94490c9a2f8c05c8beb109a2fba5f1cc51109a31323d9cd471a76325c3d98c2e8ef315b42b8801507520db41e580fb11ca514c2b78d3b02621de489d84871a66256e1cb8417249213123bccd2b1a7600541d4895b01f62394a29877916be0e34026813100e607e410d821f286a30fc61d80391ac91de669d838d009a03ec09880150752256c47294530ef205ac67f892f192e00e45af81f928491de61c6804d01f604c400a83a911ca1de45af81f904362f8c6494779871a03ec098856d0ae200541d4836d0796)) (q (ReplayFast.packedGroup 6 0x140424147599dba36cc0b68f808ea71a5c36684d709011cfe35284828e631a9424045cf9f9a40a42bb901885db0bb427045b39dbe57647c14579a52e40c22a9cd711daa05a47604473825e3c0a1acc9130a2a2452135d21f0f89070e01f8043099a11f2055c6b12bd9016602886050bf209aa02bc0c90486070c3c2877f0f8e1cfc1ac8013015501560238e42801b08541d1859f0b9d002e1ce968280130154006800b0012001c02b82a502f201649f0437782ae0a64abd4333806a011ca3242d584aa09ca0eac46108e61a9a0ccc5ed066503ee07d81d5270a0f9c0cc82d4866300541a886a10d1a11ea16accc701862fca0eac1d503330d040cc41f18ce20786386872083ab52445ee80c5197d0666051819901f60624051953b18f5066663a80c517a9041e00a83510d421a3424040fb820e03ec06480bf17b9041e1a080fb017e028c5ea40fb81462ec45d580c306822eda051c0c701822eac0518a948173019403187c30b79028e06081c117e5005600a80fb05aa028c0f88bde814703ec1bb8129002a028c23484710aa602e4a1f819a820b07e41058207020d02e600a80a311ca04144c485b301720cc43a484691a6655cc5f94105802a23940cc80fb06ee04a401b82d5014611a408287591a66331c617853f0092350c43b8d2b0716487c10582091a8e50246704105833203ec1bb8129006e0b5400a80a308d215b46998cc7185e14fc02480e308ba350c08281e110ee0a74695838b03aa487c3b294a5066a338415182cf192e0b2465841d58ada15cc0fc820303aa325a2a9c19901f60ddc094803705aa0054051846908e215b42b987710eea1d54198943f017223944c48d33185e14fc02480e31a86041443b829d1a560e2c90f81f903aa325c1018cc686630054051837701f61d543bd846908e20cc41e5855308ba15e42d98989185d16ce00a80a308d231522bcc015014611a45e5419983320054051846908e20cc421082ea8aa71cf43aa85b2833315e4398875305aa154c0cc820d041632da2a9c3990aa506663bc819906ee534c07d47798af206642f68015014611a423883310bfa0fdc07d8377025200dc16a83cb017234cc4c48399198e4acc617820b083a0124923475385aa15e40cc8015014611a4238833101f60ddc0948037079615bc2a987530e620e6417584cd22764acc161924c8ea70b542b7857303f207cc69f4731802a028c2348d468af3005405183a70ada15bc2e88085002a028c2fe83a70bea15e420385510a66135a2bcc0a30bfa17d443b840c85ab005405184690af22f2c238833105aa0f2c9c98bf28af30054051846908e2304ca9f8015014611a407d857917e631543bd875324ba55ca2a9c0150aa6028a2bcc015014623942a9c4691a65105e1c7921e83e32394051846903e203ea1bbc015014611c42348c1285ab0054051846908e203eca1f953f0171078600a80a308d203ec0ba8cfe81730054051846908e21ecc07d40a3802a02e41d4856f0ada47b400a80b92812078407d8015014651342b6857101720ea41b683eb28fe0f2c23b948f121a16b42b782d51a6230445e38cdd195e330c01b81730412012c1bb8d370e620e2c4bd8d2886ef27742bc89e085ab005405180b9075203ec2b6857106da0fac23b948f008617fc351868d05aa51cc5af821b058a0c948fc8073172d0b5600a80a3289a02e448685ad01f615b416a857913ba0ddc20b42d58ae215b400a80a301720ea4a47890d289a03ec4f082d5082f150465f437781f60054051944d0ada15c405c83a906da0faca3f83cb121a221c4ee88851a6e150466c8bc504121cc4260853313910b5607d8015014651342b6857101720ea41b683eb28fe0f2ca47890d113622644f08d370a8233645e282090e62130429989ce83c3584405c41078ada15cc0e98c848173041c0fc80b90ada15cc0e9954724fd041e00a80a308ee041c60880fb293a02e416a82c3002a028ca268d31019e4dac0f08c5106ee29dc5e34377820e03ec00a80a3289a52746088d31019e0b5401b8d411a5237fc3b987790aa50b563bc80fb002a028ca2681071a62033c05c82d526d615b42b8839d06da11dc28283cb07d652746088417178e0ddc0b987eb11061cd23bcc107002a028ca26936b01f615bc69b8779178e1eb489d84ad08ee30b49cd94708f5b02e43bc8107178e0054051944d26d60b0c3d64731802a028ca2680fb08ee5274a38873102e61cf4054800f29351eb607d80150146513469b8d31019e11dca4e947127360784616818729591de607d8015014651340838d31019e02e49b5856d0ae211dc1f5949d28e20db4041839d058607842c094ac8b6744fc054410781460054a26936b020e297a2a9c17303410dde01b8039006a205c5d642c3aa8e2f020f0c1670f59066654a80fa820f0054051944d01f615b42b78571073a44ec1b6848708ee0f2c1f58505033251fc0834199814600542b68571073a0db41f58477289a03ec69b854128e206645e24107826213144ad87dd178a303c01a8173110601b205cc015014651349b580fb0ada15c45d28107017207846a08d3917a251d4067847707d6305c1b68037073a34bc02687370e620b0c3aa89890ef631620f0c0150146041c05c80fb174a51349b5856d0ae211dc0f08cdd19b22ee46018541019e0fac01b836d073a) (ReplayFast.packedGroup 6 0xf48fd484f807a213a565c03d23292a5601e9186806700f4019408b807a022a383c6370e0d2a1e122917094ef09141208d5294d309141208dc294135b84196832b15c527763508a090029273e36e9616939304640c8499fa36213824c4c26900bd25ee01e83ab2379044609281108d730cdc35c4873872e21ca46cc2d111b10b5606182d48a330a445c644fd8a3213f24b6c5112d851c1e360870692cf14449a349178d56245a0b0c09d02c122be29988ae92bf1b84915495b8d5a257a4acc3b928010406090810091bb039446e4881878a220243fc6bb10fd1ff61d087fc8013091c00449578a5a5afa4a8c0c1175d253622a963c8bb311542ec49398d764be2493c6bb25e50b0635d82c0858f1aec1634055809201521a9c6bb06a5247636c95b892331b4c96649178da64c4248ac6d72661244e344958c92131ab4ab04005824e0012481c03b29c1240628892de91ff00f41d7821f24a90406071810090e714ec43948f786320c544cf48ef9596492a475c5eb0be2102a473c1fd25820b52471cdb5204e0f3c80e48df87520dac2e84161807a08e40b048dd82de529a46cc25303fa4e1a162c6bb058921960b394c08faf00dc06688648e9b1d3470c838d1c251d361c583971c290dc601e94f480271d343eb927b00260dc246bc34707120d6a465c035017e1ca2463d50d290e11f2462c6e105224ffa45ec0830102174a45cc64b259122be01e864b0d9e0e0c2d59177239607b48f88457023612f2456c6bf16f521d61d58874915700dc01a8d66915352d408b48a584ae095484148a19cfa39cc1298e9684931844113826f0491227e015802f02c9224e06180c91ac52226093812521ad1cbe0b4872e910b1aec14a82c68227049c0894881846e028243fc32122cd1ef63de8863100a218427285db0dd521f611a826290e704b4245901690e300f40279272901f031405e47fd89424e8401783848ef30b34a524753a21238141e791048e5f00d406394e28d5300ec1e78391259519e672b825b1fa1185e7158eeb04b63bd22f4c227061a56d439792808a0f3a04852825b20c90f3630283f484bb09bc9f7403d8ea600f2055c2a31f8901ee0b981671b2901de116825c807b00f44b640438dae17a2020c28d2c9900f645788a9079a00f401fc26f055100f630b88e3115e0f3402180ab00ee141c03d8285008206fc01e8889207100f6020803d1b7600fc7728339112605cc7e240ab8156254230bc957115218dc45788ef12122204b1b40438086259a2c6c6bb22cd0f36021871b12cd0d66145937e838713ac0b24079865622f2021c04300f2193437191fe808700fc01e8043038611f444283cd1239070e0e18779101e0f3403c860d0c5e141443f891512260d643fe86c1242e054418b88f712ae23620e1c3cd0386141448e41c38a361aec0e1858d11c64554457458d90aa44dc03c862f124e3c8449c43cd80f20f342c686a92371163603c862f0ef21634b7689388b1b203c49343cd91de215489b850723ea232a03ec6c112b101e6154858d0a0e232c33c807911562284438914d10aa44dc8fa88a480f319e403c88dd22aa215489b91f511d501e603c807700f601f458682270c6e185c36a807900ee01ec03e914d170e21743a3887d014a0f348a5887290fb453442a913723ea21743ca8617044e186412781bf11ad19e6283858d12ae19e445c889e8cf3185c2c689570c3218dc43e88ab11fe089c187867890fb255c45786ab246622b418c887c915b1aac919914d10aa44dc8fa88e69153141c46546178c2e22b4b0088a8915b185c45648bd845a2d2230bc5070082237c30b88c71232455c4a686ab2466255c4814679865619e230bc58d0a0e255c30b88b9918a22f445c86ab1201185e2c6803d008657f430b48ed861e19e230bc9170c2e23da46fc61b0a0e23b4361895b118e237c19686370d5a58ba476c8ed12b7580448e48dd8b1a23724acc5130dfd255e01f80410d760c748b348178512205a4a9cee11e4e1504795492f823a0642486c86b0ff659ea480c6c32c911956317865491cb455493a914a916f09b49534899889a4f8a438c31710e12226189889291030c34449480f807e010c22584cd09011de601f8043089a13ec24145079112203c44086d5007e010c3bc84fb0a0e24e44b383b30c322264493844b099a599428f848112ae1a2435485670c6612cc925836f10ba2094405961f044a076cab348998d82110428a96ed25be18bc35582a90b1a25423bcc889101e220401f80430386249c3bc89510d6e163424182a9089a22da3bcc80f0386249c44488811132259c38c8779055222de49c889b8c5e5bb244cc889101e070c49388810d56146c91689389113203c01f803d0086222448e488b89021134285484d84fe4a9a40dc41329bd203e44086fb1116203c39088af12ce4bb442a917304fe23bc54392a71211203e426891d11020bac3598779127214441d9871b055218bc20a92cf124e112c40d880f101a479489b9667111b19f490a488b91021bec4a880ab0b1a1c82426c8810df600f4021884d2bfa1c82444c50508fa22162ae83f28b1b010402186b70c3e16323bcc44d007e010c359877891031d4c4b6484d807a010c284862907720fe240bc56524c11ece0df92d88f5b091481f47538e2e57e403c803f008601f434487528ef3))) (q (q (ReplayFast.packedGroup 6 0x16148cd4c4b81fe08546254d3b810a58fa69bc6c9135d34b632592c293ef3b0c7be81731b3527d64fa89f6836b06d40f94d25aaf2037a691c327135d34867d38ecb05463e1a4e9c6fb1462274a68fc089087929068298e0104864272519c087021a31424e9ca331475271e4e3851513a528c652085110a2628c2520ca410a1e28e257bc6c30d7e1b0457b4d1d882a2162514c32706562bca4fbc9f71451346e13780769a2f05b40b48ed6923b068c0a448a38456228a403c3b90c86102a327c803100e1f8c3ca886307aa56d4327891c9a17014410a808a99ab1f8c8f2872d189132b62558acf8d4e4b8c0b242f384560bca534ca6919a92ae60bc81771dc128ce28a8a32884f10ac213808a956f2ae42888513156d2ae6560851515712b265678ac90a1e2afa561d40f0f5b1eb412082471bc51eb63d68dc880832a9c5028ab31542296c0208ac28bd309bc2f44b05960a36bc7fe81791dad2c165828175195933b6196898a99d337ec7898173200d26c64ed89b10652269a66ec247153f15dc5244a5994b22a7a66cc08301120a1266ad04b048637d2661c2431bed29de53b8e670486356a4fec30d198527de4fb832d142127d64fa89fc951300ec01c80351b81299e5338b2d160e0c9c5444a6794ce29c41968ae094cf0cac1948a6699a305448b64ccf900a1dac667499f82a2267a00dc01b29ca0592667c0a50c3a5a82661c22b0c3a010a4feca1b064e27f24fac32b065227d2619d15123ca0544aae84e10bce30ca33bc5db0cee137a65fc63d285132f620a9162995f1ab418596cc86b30c241ac4ca3a09242fc1518f08960b2c147844c498766183c20a8c4909c5252614981d287930f1c1e448578a8e215c37545998d4e11ec1a8801489ef0c4c51444bb8e3a25241e584f70e2612ec98b871b0606052c5298b850b320aa465f8a9a897712ec3898ada92930c7c38993dd16a923d6ae59288916b0a640ab82fc913b105464a459985d60aa420a8b5489770c7c651829d09760cf431293dd28321ac438d871d0e26561c9c6859900a2227445a88f5129232ba2ccc31f2832328c31286b1053a561c25d871b2aae16248ae957f06c62c8423187130b621b6c2cc86a7053200cc11d8bc48b330c7ca0c8ca30c4a1ac414e958709761c6caab858922ba1c749ee938d0d3216642cd82fb1247181420548d59e260a8c82844bb9946189418f93dd28321ac438d871d053a1c4c6678235047655fcac38363197a330c17e82990066227449188b512c6252446a83130975330e668815719853346a0c894902ae00ca667cca30c4a0c7c9ee94190d621c6c38e829d0e260bec17f82992afe561c1b18cbd198632ac4a4c92312c610544a44cc3a8321894358829d02b600cc0288071113a22d447a94b7195f0c4c6574cbf8766325265ecc93087a52dc06d8342995f430487082cb20e532b676b81771ae532ae0ad803299531c6c1544ca38e262e6c651829d0e260c7c0df93dd16aa27c4a0c809903ae4b62651c71314a5327636b91c0992b184436b82270c6209bc32b883f23ca598489e44bb844e12ea41ac83503dd13de18f844d0a024fac2f8815f09ed324e04392fa8b7f466c2df917a991f086c11082c4991b183c20a968a98e318649ea927898bf4b9442a45bf8b7e5882628d66d08fd2a3e319862f151d16ae05695070cb216aa626c24118992966a888329065a2962626c0c30406095c139917d28c1312e160829303dd31262a381692ba131062f885f907be5354a7d499f92ca144497046738ce619f44cf47058a2225943818705100a4d2261fc803100e218c48e4bb583fa2ed261ec2cd022d30ee1959350986b085c16049658a2221b4b6882a90e361444436885f0e061c1440886730bae46dc588494f9302266c9e889b4924b04cca5d4907834a0642470c59d22f51eee30c83190f76453a464c0a50fc61e54b3983d2914749e40a8955a90f306940d1808a908309bcacf48398dae5a7a419c363021200ca40ec3bb069d2066086802d03a11f7e01887d1961a0d3a30ac8790632228a309c60d26b25af22cace171ba61644711457da8ce0bc2173c57d12aa253c2ca871712d6249438e89650ace18cc956891b0c3220643ef87e3226e21748f787d1240e186436983b3249620cc37586770d5a0b9c27288e1120e052c18145958afa253c38e89652416146c48d89370c320ecc22086130fbe481c26f85150e2e25aa2bec5950c2a1c744b2857d103a1f9440cc6130fa3146c49b4613806a00ec1eb459592aa1c744b2891b0c2615f440a87d1226e2064420871f0e2e2344154896b0caa47bc2ca88392462094c1b7850d1192192c9424c338d0a0bc22bec03900761aac2be4b97824a0b349cf495184ae254201ec03d172d309e01e905c879300f41e44687807a1a1a22dc03d08b5306601e96ae982700f49074c11807a5ad2607c03d2cd5302e01e9336981300f4afb4bef807a59125f5c03d2c712f9e01e917497cb00f4acd4be3807a4582217c03d085d13ce01e84f2887300f421c4b57807a2d5a5efc03d2a5d2f7601e952897b300f492247b9807a1ee25eac03d28712f4e01e92ea978b00f49a94bc3807a45a25e0c03d2541115e01e8456977300f493e4bad807a4a8a5d5c03d253d2e9601e9254971b00f49214b87807a44ca5a4c03d23e12cc601e91de961b) (ReplayFast.packedGroup 6 0x2e7a757cff505463f324a0c6ad128139be026804b008e39ba6eec3af243935d601b803b006a35d26b4cddd1ad138fe0268e3e9c17453475781251da507d60fc81f5184d376e7058dda9e73012c0248f389bbb03346ee4d699bba03440648db08b6f16dc2da8734997700dc01c80351ad1321620483a1234d2ede8d2940714912e4e00a8bb71976332c66e8c848b730e848dd45b58b7216d45c95059a0b2436a4eec68d13b941ae83590c71ec60b3c83f506ba0d63d541658f4aa0d70b34168906aa0db0b34168906c9fa70b341688fd28e7f1a4439f51b18be65bea8d7c09520a138e60248e38a353174c2e5821b2be5469e323840d232b10241e08384a30700ec06791829cf7033473d46498c821924961513d85963ce2708ce111cf53ac60948eb0a153080c1048fc69c23034489e4e0b9c22194470550a7a152429a8c3c38b204542a61c8839921514106102820d2081460e1c89268a2fb09045245175807215dc1ca94449197232c92e956c9c73012c0238e38a1b7411410390daa0b3081410690589c6f012471b516980a208440455167a266073c00550b78a7e150485b4a5b94b612e271bc0471c6d458610680a688e73854239514f811e55c28a6c12b0252048479e514187220d6a2dbc5bb0b6e2e4a853d0b3072a429a89fc48318a254e40454ddda27e031c0678ddca27f36a40658fe4a1572d248bb4e5fa27e395c05f8da89abf357c72f80cb018a354272fcdb1017e397a6afc0c7019e03046af4417a166105c8554eb1825e048c7584e7ba6e64dbc73d513f818e03046ab48f3919e23cca8d8970a0870ebc26b4f0185260a545ef8be5069d3ace78090431d6544f60618e5e87cb0f94a68513380a60e74045512f804e0472895c1b522f60b1a4e7c9cf0bea1c32883c6cf22f54416094819aa11f44ac2a0912ea0b7014482d506f8b5e292a71fc0471c7d2a7e1218a9ea0cb030c0648d50a0bb58143b7505b97be00cc0d682c6a0a349ec92e962a9d6b048c0988eb4a097060c3a14417809a105a821cec5172e3c62053c39b234d001e39e8007014d38a612982571c5140fe06b843c972f039c5cb503d8c465aaa4edc5130a1e276a564c09702ca03c40c84ab7956e2b22814c83b26aa117280ec3a10942405e09d84d6a01b2b0c4fa4f818c0217dc2064f7b8bda17f41fa4f2b81961ca492e94f29e4f1aec15a86a69acf012c0238e549893312484782032089312610282092079309e6138c49041607f48374c49984e416c1009090984f07fc106820920c92d0e7ed81ff1ff12bfe15082a520852b060cd925f01752ace9bc88d6954303acb144a818d0e0ebc96b4a5b830e12ca51dc21103dd248609082cd0ef252d416b4845a63600ca358c6b10c4a563c95743d18aa605dc4224371863e1ac438d862528320dc411a89212b1654c4613437199520dc41e8831f27ba2c84280871d0976296c5608b4315fe2a048fa886b0f2a594451d4a5b897632a43178371063e4f74590850118922a845598a5b23ea183c20a886b0ff6195c1378a04989312ec654837107a20c7c9ee8b210a022c045a28a8323ea21ac3ca96511479309e13d959292bf190c37082fb178a1a64ae94921846a0c7ca0c86250ada1b8495e86450d320a6430395d3169120d605283d686e30c7c9ee871b0e3a12ec17582a90a2218bc41a8aef076610541b8880310d622348d7483589760c7c9ee871d05d614441e886b10e360aa4902886d0e5a21ac3f1886723ca31246b383b10c4a15b44af8a79065a1e74a0c88351242052c3838f27167d248625d831f27ba29e419689210e360aa46138a2d2b9e2d3a793ca792c1e14cc9018b4e9acf1b0c26f84e30d02052c9088a79065a28b4308914087a30c7c9ee8b210a021c6c38e84bb13ae26ac17582a91382144420a862f07660f449024be3a832257c45a8b48976b4a9c95e88af117209ec89c494382de05c46b345539ef6154a3a2c25517690bce121874485771c6c15489ab1e4e3df44a1886722a221ac3fd87e30c5e0a4c4c086112aca1c741758f810c4a073c15d89c1082a4f4c32b85ad048a3cac99942bb85623e0459086251e4e3df44a1886b13023b5c433915105e6052c30888970ff61e7438d869f0d321a8c35282bb05260a545988be30b5a02b4b3d86551082104c136898b07ea192ca6a94f906852f8e0e7898126662f8c1f59291110217ec4c580ff0b4a573c4f34f819efa250c435871d05d61c6c1498699230a466c4f28f811ffb27047c3c5092d1d3e063fd93d311a2536c4f349439efa3c9c4a189aa938b14444e24f7d8e2627c2795c35107a53c9e14889b49e430d7c0194ef58232247276bc291136a3b5c34c95f89dd70e9421e4ee1a7ba1c8276bc9ab065227c2767c11d03113b2e0b2931f00653b0e157918c87a321ac1b8c60f0ff61f8c1e896870ca5050e0a180db06e123b611588ec8f3345cc89b828d06521e62760c62f1ce53a0635d96149717186c5c54e7384560c3c9f34e67a64647d272dc44b099e120236bc6d7082a0ecc32b883f23ca59fc89e4e43874a4e32715c1af03a1386634886a508f53856096813102663b4a709d57327620dca6e4c09d04cd370e01b934c9b831614a9694d09b7701249c5927b00021ca26adc3eb0b011f36098925a836316140d8844b0d4d1d161c48347299a0dcc3e687449aa7)) (q (ReplayFast.packedGroup 6 0x3f2c7f046778dd619dc37452f78c7a56dc20352f3a6f619c2975c6232c0d4b8e1be91e691fb095c47e4c3ba2a630ea970d515272255b296fc37d00654756166938a9d5718348ea93ca9c473aac9c98e22a3a718348e993caa1ff0e541c790fe9c270e2c7094f019e024cd24e7c5ef0c020fd2164c64d0592273a96ccbe529954b5e1a3838906e94b360db8032a52f1f4c1ba5037a54a064a164c6f7252d081e103820d184e0b2481b4b7f8ee22dfa964c0e728b94b061dc96c694df29942888a6ea57303040ce4c199832456a927d309249d11ce09484728387027c0e14c3d824630f2420c61110810b560fe82d483f707ec9ca52b382424eb2820c20920813ad60948eb49b83086c6e04c418c0231028f3c63d2d3121d62ae88748f6b14bc3da494d878225328c3c6312631239e02588e68d5314cc8f340cb81961aa2604c6cf18112fbe3678bee97d71aec5f54c158732461a4e3cc15138e31f27e3cfc7048636aa957d4d522fd4ab69ba92a4a5570644ac880f100654a8e02680471d3d4a5e94b92a18c8e1c8294fc5f70c02104294bc7210d9a57ba946c1b3035e088a943c00b080d273e4e7833924894a1629984090942064a933c34f20cd49160c4849d031d39f612b8273818602f49338272959f397c6f08e7d114a3fa24e7c3390c9a2b3c0a091930d760acc225814124ea491429a89ce959f457c567527fa4e249f62998408a4eb126c2518190959f193422589dd0a6614c40c892470e4203c425192750db60c8c56752758dc24ce2939c6e105ea00f43534fcb9b5e090c7e5526d8ede44127a7c2cd05963d3a935c2551b9d372e6ec825b1b95498673193931b69474606080cd1cf9274e4e98a31148d469e35b93baa22f090c4fa50a9a1523f141028fdc971328245c48b3b064e2c4a5c4ca0915352de658b8a2d16aa58dc5774b71a2fe02040e9493192622dc45bc8b889e2347348e8865493c7442c88b90a293b717ac2f98262938f059c62b49c5938a278c4ed89d0938b271c4ed89c49d933c448d38edf02d63b228d3cf1102ea469a788cf11200a059c7d750fda13643f432890f2a4b304bc0918f5885770afc15d91969b4b09041228da4a4ab34040b58c56a49f03fc0fb829305814936075941105220592924d53f1dc53ba67888f05053e3ba2923c6f10e4149163908323232650b40c4506797be0c945b99066a487036c02f5239a77e195a919c60b0c222922915c8b506060432901c94903b138ce7198d6302da39428ffc02922fd47f697482fea38352145a6506f81d605927f6c3af2b12172a7f1cda91f8a3f8c7ef8cdd1fd941962859039889a13e27bfcb2b06122b3277ccef9206139ee8378a489cbf39ec72f4edba3fa05a40b38d6e9d8b3b6c762922b1efd3b6e76d922b02d235da76dd1c11db5376e6ed9038a01f2f7c1634f75a0b24882768ced1201d3bc60d981ee80f701ec7ba4ddb9bb63bc414f8ee49cf703348324d9d82f23672708ce7b1c2142be1518920a10f42bc84380c31d4141e60ff9078a10f421c857506182d2386a58dc3ab0879229604790508b672c6c2d948a1914a228483090a09e330ee495544518a6e11448a68f1929ce064278cc5370c823212779c26f13153b4670081731e31286684c92031fd10f3650c83cd1ada05dc7794a199fbe36a40bc8ed088a314dc32391ff031a1c5c389870d027650848ac84d70d12286422883b90a1518a61dc862907ed47fe29b864129ce32128efc0ff0589421e7b690d3210e3a843a2c1250e890f360b981751bad0efe2f983cc81430efc05050fb85225aa2797c33505893c5687d8f151bf205a47d74f1582d6477a0dad17b036a0b1277ccf2f02e6388a766cef91fd136e638493b69b473c546dc4d7f9afe368c766407ba3fe01ec0b48d6c9b4705cc6d1522d933a263c1878972a457059c0b98d9ca37746ec7194ef99bc205cc77c521d8bda17f41f84f218bda17f41fc49499292465a598cb311e421f42422d419116a21124a4c949057d483e81390f102ee386a901c1771bc1418612d9060a3db139c28551a782de3e0a75ccbdf232d38fe8bd81b505812a9655284151551376e81c82a5054240da6d8d41900651d1616787449b23012471f4d7b85260b12686c03b006a376a614c08f234d2c6e9468ec902d235ea4a1c0fb28b6005490f890323da1ec46868c9119ae30a41518b1a8aa73b6c0bc8db087a30f442a989431b223ae28ffc07b1d7947f66cb81731d7d3c56ad48dfd02e63c528fdc17502ee35da8f8c089271d47b600a8c0d180604bc4814d7f82ce05a46bf51df82ee368287dd0051b6a05c47c14eb79b1e05cc75b49b39326278418589b2914b22944504ef784a6095c72a43559dee05bc7cb40ef828203bc1aa81d4a11b40c4711817721f54026586908c9dc740247718edea01356bc0bb81751af53b8ead68db49b73402477181791b713ac632694469c173ac470551d98dba12ac29796289f0b3b8c6dc816d1f0947060b68db088a304ec26b845118a10b6e09282daa37b025ca6c51bb82e6358a8dcd4ef032146de130826700a2181411982370fa1423635b9327006540e681c908d05463bca833c29900653d4e7a990bf05a2419a3e8c7d10065469e05d825504ae41fa8a6c13b29dd3abe7578edaa1b704aca4d40ab9da202ac7ee4a2f8c1a18445174fcdad92) (q (ReplayFast.packedGroup 6 0x4a8c20284330e362c841a18e5112ce065c4638a191dc6423c0758ec3231a4f7489a86b326de1884b58816524b227d48ed808d08f62a2453b88a10d2e49eca0a874b0e9e46043d3908d206a16dc13b4967ad4610cc1a18e5123a2386c3b7925d118e259c0988981159e434c53b825729e63812463d6a3012e2b5c4634eb582722c8410c954d03a53a9606b83da9ca32c8410c940303a61ad4b5848d9a6d23844750910f04ae02f43a5925d0ede386c21bd02b1e8a049c46c8fdb23363f3c21b820304e5386e8ea819a998704bc0918f5692cf38747b78ea5011e4cd246ecdc5209a330c84b473d84ae094c73844339ca21cf44b38eb5067a508475091291d92386c7c190271ff23b7c04a80c50866237270dc0c11c364cc404a8fc09e573b5c8cb4eb5a722259a70dc0c120a24cc409790d692cf394439e94211d92259c894910f26d238447508257017a1d3c3a8925d0f4e1f6c3b787210c9a386c13b83cb00ce01ac20c819b204d386e69a93690c9a18f413b82750416386c6ef86612bcd259e39e8e512d460d0ca108ec926f61c8409c8429085a2b2c08e8261116a259a750cea11d49394639e81889a6b31f47288d3487b74e1497483da8eab47543aa4ea9a4aa31f2728c5411a7938de7b782d12111358e14f8af68eab47440cd876f24ba1d7c3aa905126e2003c7e08fbd29863cd23aace511d4a390474f80e729851cf6b51873d030e4494acb818726ee1d54a108ee28eab2714817912d1d5204c406388a48e7b1d5439e8eb522491cf63aa96a315ae4d34b51875515ae1cf488791290296358c19e88e3241e1c8419e8d5f0cd64ca46ef85411d4236d471b8ff929e600d4a5c874a91c722247b690271b6a49848158e631c6e3fe41cb803511c63cac106905c9ac7443c894814b26d20d0c70d882b231a0a744c090cd265215047508c4d1f9d1cf675a875481534984555819b0ee21cf482880a91ac53ad675a940d0e413ad68c6872105be2e1e214842d23392b5e07580972af20594a0c937f170e2cc41af82fb080246c23aad6a315ae3ad47719377138a3dc48178f2d0246468c3b8875508b93ad656b912526fa40ea56bcad71d6a4d36add87209d6b5a8c9c38ad7aaf23b8c9a69129221e357c56b833d26d2386c9c78eb495af3db456b534daaf23b8c1ff934d272319bc390534dad461c841a1939104a24d344c0539192ce1b844c5931b26a222829c7cea104ae02f43a787a704ea4e2632687209d433a842a08e62a70f11f41b5835f012e54fc9528343010201fc9bf96b102ca074c44282e2a6ff506445a8032a6fb4dec892516ba83e38acab34d8d9ac236348b580c1271658aa9bdc4230e4142d685d90b50a7a3fa29bbce211c3a14f46da505d840a2d0c6ef8d531f9d3ad68158ea51d6a066c12b905ca6e7192c133534da69a36d47f4824520094d3686991d58262048c7b750d39cbe2b3c0cd876f24ba4d3405e82451ac53db64448d5f03361dbc92e93730a823db475091d521a54dce70e94f31d4945ae6f58e03059a3632555c0c70182358a511c69708f526de005930a933b5a148b54983936e2674183898292ff25fc511831315554d9e4bb832912e9269636086c31349423eb3890e493e727cc558831115b9243648696d0a077035c2c0503181065a7270dd3692062091470d8db4a063387412293671fcd377e84790309b8b37146ef82472075371612282411b89458601a859512a92bde09991608e072bdc381536fa8624dae89a87209a3f324c9ba8d1f05c5336666c938c9eeb04c47ba5329a65205dc815523da47a4aa20dbd6a5047a06dc1605363874a0e7c1a753538c0e5354b52426583da09929a8c2131de127fe18c89fea69f0c3c4c0498f861e0c544c7534d9bf255b4746510fa21e44242a09012a2cb4f5ca2586708c4345940ad8157226a188435993dd0d6a50640198b0d247e11fc47593499926464a9a3d1350c424f742f885eb287640fa99dcf4520421234815516d8c5e45b292cc00b113e512c475424384863f22444d25911123d1299cd17b035e098411e5337a1ea401429e90f8a25343d4802854121e1449699b91290a7a14fc8925337a05640bc29d9026886f3fa41208fce886310dc218808a9c37150470d5129a252150489651af818246ba99ac12320a14cc609885411f7e46bc75053299c3a55e47e050cda41e55e47df50559e3e43341519054a637197498d532795320cac59c4f018d76114c78051758a7e4452648c01522ea240c64852578bfe1a8c01e91f8967b2a7492b8b3c9f733ee478f816d1c0d4c8e05a9385013610321fdc9cf07f657028ddc43701bd3bee28584692bf9378e77d81731bc53ade75b8f449ddf46ec731496793de27044f889d71712259a6e9cdd31dde05cc7ed4f1d9e3a3edc0b68e0496972d2c0528a46a4d71b3cb7e4e479c8e355281ac20b040607f481a4d55a4d6094c12b8d54a4d749ac6ae4e479c5205b4717ce2f04a6095c7234e2f9c9a09547c54e299c523bb412a8e2ea63f0a8c1218a0087ef0fdc32e8606a637199430353198c364c3a988c3af075619c2987c22b0dd92b5e7fc8edf15ae3d12985c63d08214c169828fe9019236d2982c0cd018e3782981c2610c7e07b40f392c29a5f00541ca83891a5d4bee2fe8bd523ad4be6029840896530ecc5944c0b85260a5411e8c0a9f97) (ReplayFast.packedGroup 6 0x55f413d8427026a0cdc2ac8ee285df146c5b58ba715322e0c99381510e0d010e17587170cf60bac4288043166e2c3c5b483110a362e040a884410f7a0a34178822b149d010e42882eb00862cea116c139276d010e0d3860d0a46146c1778afd125a2d6c0218a7f2bae59a40c88b41147203c4b5883b3014a1b2c5a487e514c5010e28d8b5b02a20c44306822d0c620c9c8e183d90d56010c34142ef8a36069c29182ef2bae192cb3481912b22052c07896b102ca2d246e4957d04da104c50d8311170a11043de91d30bc2207a50dcb0315e6286c2208d632b4d0bbe5c4851b170a2a6c11682ee90a321441544a3181e20592428c2eb10a228c458e4a63ac120f52518c51b146255645914a318a3618bc3558b2f1646482c509d6ed162d214628d8a310c1a0c4403c8dff10aa481c8b9879914c62bd457488510456284a518c3110a3618bc3608cd116020ca4518468396c6482c5a042ef862211040a887bd05dd19ee38f82ea89cb1a0433d86830bca1392087c10f03251b1619486c30d8928c651891cc8d8b0a3418885dd8f321774362484395b22a641848842954f0c5c1888aa6993b11041d98c9c9cbb122c2448f6a97a757f489d91e69097189c72e46e7a5ce2f4c49344e18dce2154903815109c613842f386850dd9110e2b4844310952466aca86528bc71ab418b86e7123221542f195be982708d431f827f253a304a74dc44f25f93a1631b96ec9cbb0dac35b957e9ca303148a293709c471ab4aac48c98d5a5bda36cc6251191179636c85e49c371104ad345998d2a166270cd66f0dd938360ed82609bff0c449e5492fa4ee45644ab94df02b2324c1cf9533125d33665f396ca87bb3b6c66c409b816e45fc75293ab07ba188c04d83f09bbf18e43684dbb827618f46dd4767a56a1d9a6e2c1411b774c4426b4db78f4a1f126dac6d11d0136be0a085b89b1b409c8308fbe9b0714b42854c3b97f631a2421c32b1876210a6bec5b30dee0f426b8c699276d07ae0f593ae9ac720143654d178bae1baa674c86310c24f2a46ac8d5218927de4fb8d171b5e059c6b94bd58d421a545ea4cd99da636ac0b68f7895732ae46744cc388b6499430281b895732ae46db81751af931168dc818e8b0338a40b98d54816749dc2c080b3013640e25eac6a317aa4c1a5bace8f218a3d8484d90770e8b030c3a24b4384ae096c8314b2ba35a4b4a56bc50122612b3e0f38260959b05740ac845b08d23b2a555cfa91e1205b46f84aa996921f42543c8c72d012676280899c948b379477e816d1f41081e8208207208e080c8484a318c1a4d62510cb7502a22cb24f0c3ef255d26de8fc8324840f082c10349b3802a0d447bd496792ce424a4bec037006a35c22ccc68d0d461a842cc49679be242fc86f8f09263e41224a2c21903a123ee3378eea91d7086c90148e384122a1a2e4c5c90b8e022a46dc1af2ad5236604a875a9197232c06180bf1b29232e72480c91a9d231e2f885f90ce1230e31192f2914b443482990e11c02337488047a78752342a3b4c0c9018635723aac3e71f024eaa314c94511b623ec48488c28c4317cc2fd867087b756cc0149556866301340238e5c82230b3408840038662000a009cb0d25fa00ca006c00d07b6004a1a5c34b136d13ce27991968b6f497c0cf4437812e41ba219c6ad261d000e00182ea880b05447d743db801a0c5c18c8a06817b02f41ed8319062228821edca45061a2caa0a9c9b31efe26cc1888317155102f64f0952112f902a63338342807f0cf4160401393260c544be400d948a27841898acc800b0a2c37640038006449499b84330e365a8c0029377002644d49ee85f1001a28c2009d337205e05dc892871b27ba44d44c085f1001b091485a938d19b20e7c8bb4005800644949a38432800700142198b21000606249ee913511d6002ca10847c80070014009910f067a44a4219871b1642052c0c38ea11112011c01f8d5f0c52238c907913511d64ca42a083971e8a3fe41668003168608340068dde807f54fc0094005802610cc38d8b2101ba02f400283db0311001636d8b210e36101406e80bd02a610049519555030e0cf44449059000a1b6c0a992a31642555438d803f01523b8c9ee8c931c86464c70c82c081532c84aaa905911121b6c0a98aab0e36386c3ba8c45086e0f2c0548e2300020e6c7ba4437a71a390c66c83871c1a3a6c12888ca807f43d4b29803e800b40ac8028e6320263fe46da80bf00090f6e38d833d27ba390c23e8e19058250b20a9c0dd07b502f610b956b23360a140d79566800b02f4166800500060e6c81140bd9b063d1c79b80351ac5000e9c58dbb0e521d2c001936c807f330c6c680c71986363401a819b017a1dcc7538e9d007e3a1205ec8a51b1900fe1068dfe8027004c8949369007e061c7088ea1221e508412b8ec9017a1d2492e87690ede10dc7c18edf05d202540a94437a20a4cc4794403f831210cc0098ea1164244a446c8e1126d2443c12b80bd0e9610dcb518013225205d40bb803f0a82483c56b8f24807f3ca456b8e1c802710cc38d84050026061c1a194211d6a3b242db862113022d440988acf007e434a310d0f51b8a26022dbc6db1d49004e20085b720563d147318fe926764084061838d00261d949da81128b6f101420084330db616dc3aa8ea51e2916deb5191d10802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcdc113883904b2378212ecabf16de1ab451c861b0ffa14b49fa8b1f051608ac70c4005800a0974153871b09ca598c1da8359158a0ed638d8313060a28f49ee8a2d11360aa2153c25d0e360a9c272800504ba598c56283598882144c50582a91a3a18bc55a8dbf15b90bc650f835913f10a9e272800504ba598c1788ca90d821b5431796bd10d621a43fd83b5054e11049678cd10bb6142455e8b2f102e2b8a153c86b0ff618bc49d8937147a2c8c15386110a122af45bb43b5ad7a21ac3178a1319a224ec49b8a3d168a0a9c11586b3082a1b645bb42f1acc60dc418f941903ae32a4289862f2d7a48cc435886d0f2a1cb49ee8851076a0bc42a2916d2dda4b3c0b48a2d169a179c0df824e876b130c26096bd10da1cb443587950e8e48cc317851310a20bc4b7692cf123628b448f8b4d0bce0ed499e914b0b765bc496542f1947a2ddc3d98b4484bb097417885e195b20c6450542f184ba001417884e50a261b0456c8ac506c32abc2208c5e84bb001417884e50a721864189825d064a210c1b083b90bc20aa413f924108464bac13082332a8a212c90c45e18a265af43098867170630cc59c43618c96142c3908d0119fe09fc84c943104c2579ca0f95e284bb186418986e104ba0aa431e884d06c20ee452184230c46495c3038239044a0d8428986c10c32178422092e5102a1e4442a931510962e6499e929b0b5a09b43104619947a388c52843618a261b041b085e108824b9442a8a0d15323a145a945e19706214c5414361947a28b46388a5084bb18bcb5e886b10ce1e543958941170629448b696ed259e052c5a985e716e6212c5cc825d253622dc54c42f185e20d82219c31113fd0d8629693f515b22ab4505861b061a1bac42a879915450bc629693f509ca14e43908a270a5a0c94289824d1bf61b045748a2722b2052c17880a516a610cc58b42f1945a2894528861905161ab437685e127f100161b08adb097613dc00284e5170a2cec1788a5286c32b6c27280050f7a20042d886e1158e290ca958af5047608e445a80330b6254ac112862311ee2e9c52988a3262a16b442e92eb0f2a09b491e929b2bfa0d845cd4af58dc216c4a95965d047216b4451cba714a6455442e8747267a212c5cd4801800a139440084bb11451796220828b02a21792451cb5515b62e1459d8a5309ee228a400c00509ca23dc5aa8b8518e22e9a002cae92cc6001227bc80109ed001656d88f70a5a4fd48ac814b1676294c11580049087144c36088430d5a4fec591835915051ef656d89f316760a2c5c28ba70f7a110428781510dd219cc48a4ae98a5a49da002cb55174e1ef459d861900092b765568cd11589284e5098b229087210c59c4ac7acf21392429c63710a52af691a93f11e312abe68b921690a355e49ab88509407095413947fd94061ff2341ca270d062aba513c31306120c5c51344338c360a2c2194a6390d6219c66a886c91470a2c45149fd866e4282178c28b04560544178923b289d23de4fe88f7062e283a52ac2571d9928fe0a886ec8bcb1794a27496b98d6311c67d81690a822efc1f38cf492b742643a290749173014c98548ad950a2df40ef8b02901702d4b5380b68e4f00a442546c99fd23e6c0b48de08c6b3c147fc81731bd9178eace816b02ee3652272c2eb0e3a0eda222cd951f2a0f3c7cb44439bca558c7f7443b831a50b46be43b785d61c5c0a6c2eb0086053429181a72b220c7445a92e7047608e401986050bfe17ec1db86d10dcd0ede1bf8410849b18f49459322829f159c31a8838829b010c175814d0e3e053c5d38523034e147454c82a9170629445b58515049a0cdc69d88b5031e0434a9f8ab8849b09bc28a90a3065a2c420a7c14f051d024e113862d0ace217442d87951016110cade8249049a593c04983b7088a06f439343778d8213920a6c04305d6053438f828f06ee2a3c21d85e314aa2aea2f1c6ad262a556442a91372daa29ea21dc2eb0e3e010c14783770a3a2b1454186ad062e22b41548b01065a580a147d2a711720cdc13d828e86ef0bac021851d170a2b6c5b68441262a216c35686d306ee56f45d0437785122c4a147d13925790536175814d03db1c7c154414d85d6010c0a7814d16da29ec55d895b10aa44dcb6a414f8a46069cac88377117256040f6815b25560dfc855414d85d6010c30686d30876110451f863114aa2b6c4b5896f0f7a2c4c529831712b61b24144822704de474c42e885b10aa0a3c2f1844320161e540a7814d07325944b77872727492956aac96ed0d5a1aac55a920b15a128fe54d8e2314b910ee28e860d170a2a0c562862f062e1ab4b6d843a94632cfc91a8b60943748d43834a03862e0c64501451d8a3a4fd2506d35b269628b221dc6c1087527f656e831314a924b64968a3f06262b1a496c319062e2812428c0b5016e213e013807f1d9d1ff655e8313146d1b9637286fe8f7b2b6c3568ba68ceb148c0c88a312b01193e308822b02a2386c1d980a50c9d0bbe1d989fd061a0bba126c61104de089c126404385d61c7402144e58d862be2177c67509c9010e0218b3905d61c5c1774265846609920c5c3850ffa227c0c542ef85d6010c17747079f9a2e8a365d25316791a0e184830d14190f665f3884e85df0bbc32595d70a36148c0d3966903224c8cac896b1113e03c49558b491b92) (ReplayFast.packedGroup 6 0x1060b696ad0c32156c39086ef06720694002804100bf112c9ee805f1dd61202020c7ff00820d04b12404182da18642ad87210dde1bcc19c8341067e06940d187ff000a0a84234830905d65ac4abf81d72d5a1b6c22593dd099e0bc4020801b04461af47f6856f19590c260b696b10c32156c39086f30dde0a84234957f03ae0ce41a0833f2d5a186439093dd1712259a178d6b1069a07dc3678cac854300143ff833f02da060425a96b12d5a18642ad87210dde1bcc36d83390682112c9ee8481020e32b400586bd12261b644bf885b05d601046e089e306122c5c59d87111645010642d897f05e20104189830905410c4e3d6910b082a2802178c4f70626415428882f08db31bb45ba8b891e12438c4398f5a85431444558416d800a18642ad872106724f740b69243250905b619c86190ab61c849ee80050896214ca1686ef0ffe12040b6837105fa002c8cf416d8ab6069419c86190e424f74429942d0dde001422584811dd60d043ff96250ab6069419c86190e424f74429942d0dde001422584811dd61ffc1a0833f02da25fc42d8fb92b62228c18486d9154a14ec1508a7082db05b45338aaa91473c6c0b78fb490b727d4186831314b1214e3ff81928db33ecc0b88e0086130c2418686d886ab299c4fa816d15862374189853b06a91c462888710909b21347fb48519cae1944732484d825604bc76e43b79ac20edc730484387220e6488f482d8e6e577c1c9911a902f03fc8d591c690030e4c1cd911a8e5b1cb480142a795720a9c29f853b1b6605e476e46d9941e281c2888a04876f05cc71842a7854e1504877416d8db20edc29d8fad1bee05b4787412d90023b540969002902b012c0238e6a900304c40948f0e8fff14cc00247fda55a0d0a3ded13d1e790d561aa8eb302de36723d9c8a514d227d2144c2890aa747ec2a94799904231a2376d0c11eba42543768e8a848736b41218fde85430a8407f8e2f02de38a2150c2a104ae1e5e57f8ee7053e3bfa150c79705420a7c71347979c9605bc71647919d123d6c3a290708ea7095c73546d99f563c340b68df485133c3436c82888e8f086c0e8472d9e1e05cc6fb471194c61c12376c74520e51b660b98df48dab3a344ad8f5e8c3314c400246139dc64a4c777833714a9179683a90e504b63a322f0cffb02e637ba2edd42d08da12da2ddcff71e0605cc6f544e1872e1cda261c53d0a764002260d4192d61110606188e687af507473b43b79f623c4c0b68dfa86b303544f042ed826e4eda153c2890826449437b90070a76400a144d0270dee400212ec39f2a6505560aa876084b3144c65e96bc849f3ca481581731c39062e8798541200d024e13791d2800b001438980931576024c0028ad90e2a093c12c818b0a6e14e42f08451125e0d62127d5f10a6e1c5412c93f5051e0aa42f08a5d14162b14318826f18e2474c55a84131c89062e1548aa314ba093c5564093800a024c5b5871501261ff40c5825d0d5a0aa457c8b1d146a2d643068289045628fa12ec537265e1a5c3fe82590a724d940a5892f054d062e38a95f1262a2174049828f104a1e541548af914f62d9451a92892aea59442d68a30812714dc99786bd2be21c5412c85390126289c176825d06b247c45268269182232144c483ab03162a5a176c2ed0a6e57c412c8539125e289c1dacb3914a20aa454c8b111a362e7a176ca270a6e4cbc35e95f104b214e4176825d06b247c45268269182206448a6818e86b30c9429b932f0d2e1a24af882590a720d6428583b91c8a27ac1f0802f113e1204a0b818e86b311ec23f90f921ea44eca168e5c85db096429b932f0d2e14e49b2814b125e4c5442a9173144e0aa457482ed15c6587453542ed90aa45cc14482ed14e64bc44fd42ed90aa45cc42e8795105a2894b288b1681270bb418b809285db14dcaf8828f27ea1c5412c8a5117060aa454c8b11173e1844220850f0c6209bc68e8b5311ea09262d68a1a812714dcaf8828f27ea4cbc35e871504b20bb498a885d0ff61e5415480930512285c53587970492210458481bb0b5a189cb5b40938552183498a86ad0da6024c220850f1229024e1548a8316f624ec49b809314790bb629b93f504b214e428584510a6e4cbc34b86892be21c5429c847b08fe44eca1689071dd61022153d31510aa45cc58e828b2c3629ea12eca27054e0a2c12e8b8315322c44220850f02a20c9c17642a7964a2ccc59c86ad262a216c5918b9115c5097635693150bca21548b98a8325022c0212cc2eb0e220eda127c31119d24a02002c005049e1c6c55d8b6d04b228d41898dbf05522c74b258af884b3598c5b684e5146a09645ac82a9163a2cfc28881510c5e0ecc61f84e284b328d41b8831f10a250640eb8b3f0f662d82127c00515762b1c272800504b2093c3fe8a3516d62d6412e8511109a1ffc53d8705065a2be212ecb6b16b22c74356861b0a22138212cc005049e2aec51a9159029614b49fa8b6b163a1ab430d917915f1093e3fe84e50a722dbc55f931510ba217c12e8ac704b22d6c55f931510ba1e543a386ad1472186c2d882a709c22c7c370952b044a08e44258b6311ca06fc1a896e9049d0a9e286824d17a657f4b4d8351229624c212ccb5b0fc613945b78a390c3614e42858b41014a0f5c66795d106a22c7c209884d10a21d4c53f8df91792)) (q (ReplayFast.packedGroup 6 0x32c764872105134f74405426b9e52435c82b90af1edd07ce1cb838b2245076605586190e42032c0ec41cba31a0d0a065c0ab0c321c84002831f039502ae02080050a4213342b1405f893e4a0a02dce631fb63d147fc87451fd1010630c80050ffe010402d85590e421bdc37780ab0876032c06e93dd2692017a065c05b0ab2186439086f700824f7468f834281570f9c81f94872886324c013810d1cb5016e02087ff0c32001402d86f7015607ccac880cb08da2c1413584d1099e2ee45c4426b80b6010405587ff01961bdc21d9591000a506445a815b054200ca065c05b008202ac3ff86f7040e1c7406541f38156016c02087ff087609ac055805b0e3a1bdc02087ff0c3207cc8c68289054e0f34ab78da30ca20aa2153cb05054e5894533426b8156016c38e86f700821ffc0029419116a56441a1843b257e056c019826b054311a44a6426b8dee032e14482a705d502ae02d86f700821ffc00280ab0196564406a9419116a47f404b8d5b061107ce020805b0dee0d0a0ecd3dd2af102ae002804100b61bdc05581cb8ffe032a08fc53b1fcd032e0c8818f02365712055c7fd06864dd48fe405b80821ffc30c80ab00b502b627b8801224e0e5488c40ab8e420bc40c7405b83e602ac02d8337042e076202dc0ab03e60b9430c87210aae14e402087ff000a121c6b480cb283e02b4a169209031a1b3c8c98477010e021408f85d3184e0b9c02d8f39205a1ca439b873b1fee3f6480886ed1fcd016e613819f0ede1dd43af873b0396016c853906b022e3d547a586ed1ec502b602087ff015a0642065c33501950766a0c81d08397067c3b98735009601249378f4c80b7016ca89839721a23da461e9102815b02ac0f98041015a0d0c065d419128902b60f980050156010430c87210a72155c135881702b635a43ff959124ae1b84243833505ea0b8c0e58e6f015a309c0ec88ab019507666138e6f05c635a40cf876f0ee61dd492e81d90e6a20b43a684171852110a0ecc037006a00046a595711aed02b600282a1015a4f6410d85d30b06396a0e5c2e301be001408c8d692b22121c258895d284e309c5e184751aea072c6b380cba05a01b439480cb0fba497426283b72022409439e880e839711d46ba80df12ba309c1718d69000a067c3b7877324ba1ce41988d69033e1dcc06f8005090e076404581cb0d06429c2c085b483b3022435b81d8866306a406f895d184e0b8c6b484870b1e11d46ba868300b6429c27b85810886078cab68dd084d735a41728b7300f627dc4a2941f03a21d1c17183dd03f21c44455902d1b4e012c13586ec815707cc30c87210ffe00140558337116a0cc4a169209021a1a64042807f257a0a12198c6190e425b7402080ab066e0f4400281f3116a50643ff959102b64b7a055c0410ffe02ac103d42d032107a61be84b4815707cc42680410ffe1864390855701560cd40f482fb0bf6181420641e98c321ffc02087210aae07cc42680ab066a00140ad959128321a645e140ab82b6055cac892570dc20d0c17b82f503220b8c65d8d690a720014243811901be07a485480ab040e1e9c81680cb08ea1e94a13874b06621cdc1db9011204a095c1a240cb9cae3f9c0238736815742a41718cbb1ad214e400284870b9e032c22584810f4a11cc34486b70e961e8c3f58a5b243216ec1a2841d0156486c7f3441d90a2107413c8fcb014a095c6a8485190a2194412b8f16868b0aa440788508197173c29c84870372359c955806d068a1f74262901b1b66032c81241e9800a07a423a94272db9110e1db844329723a8a416c399072e0edc8a78e1e840f06e495583492db907a629c82e31ad2067c3b980df000a046465d9591090e112c24086890d6e296c4299219040e1e941c3805b214e13dc0458ed110b607a42da8257105a0eda42dd219090e2f940fb82510b691e963fa885b0e6916d60cf87750f4a1dcc3fa827710e613dc2da911b0726449a439cd6510b7131402383b690a756440dc8bc2909b0104421c7ff031d1eb63d68d7902d23b1a3d6c17302ce367a388c19f0db21dbc39d86ed84a60b2c19746d98db235ac0b48eba8db305cc0b38d928d071fd439a84c50096011c73845cf8b9e40941c990188b9f0e5c1c8901a8b77173c7578ad089ef0e5c42144e1971231ba239c2e30b76110c023873709c20e4c86744439ab238b40b98e5885c711cc70a884c85431b3c22584b283e701043ff80050542046c0f995c5031d07ce0208325054250b430c87210aae0c4c00281190236013c29c83d12d6205945828d5f011a0b8c1a1955708862ee41e88487089607cc367837b14b5110e0208325054250b4219c61917122c121a6c44b0d6e32b2171d42d160a0cf49d1894505c60f3413081f9044227d46d18a7714d219443ad43138d06289c21941f399761cb4221812d17122ee413d838703e6131440a87f50e6e1dcc10281ff033e3f0a178c5052af10a863ff81910083010430c855b0e420ce40b6d3dd26ad010630c855b0e421bbc19c81a5000a05b4b56805f0c32156c390804106e205b40c083390ffe00149ee82a108d2002c25a42a1800a1ffc0b6818106720104a0c815702b60bc430c855b0e420d0437786f3067e0a82184c94d00650bc636792d885435ab40028e5b28320dc40eb91a9054201441a68be303ed0a8611192f910f1) (ReplayFast.packedGroup 6 0x3a346fc8475841223f2239d42d2d5a0642221c5811ca910ce5a8857914910fb647e8e8687d34da475085411ede42243a290d682a700143ff88430672072c065884306720cfc02b803d0c9a10ec0a9942d1e3a0fb4719820911b21d6c0478da082a7015c421833f0672032c21d87ff007a1c7c3268619000a121c0a98251062642647af8df921ca0824166812501921d9c08b41538866054c1f48df921ca03fc88b904e8877430c7d281711bd90fa6219815321f23d7c8729075059a094c5378a6682a727cc0a98b8907d2144488a44358b9248d2219cb89214110be4e3952a88571974752441da5d2490220bc1fd11b10fa65538b82876f4bec9178c18837b1b0c0de43558bc23c1a153c04f094e12bc256881d259a1a9a131d69503ee15cc98d4057800a00f438f871b00ae142c153805104c649040d98c1880af00f402b81a3034a032c1538623084657ec3d392ea854f0984131c263007a1c7c38d82a70a160014294803d0cb219a4a1442a7807a015c153818525150a9e01e8057054e060c94542a780ae0cfc01e83390196098c33480050cc206940d1871f0e3618649f285331486479c97195fb1df62574422847706aa0c4c555426380ae0cfc01e871f0e3600141318183054e142c36f845309d618f445c930b06fa32fc97d8cd9073e1994303928d10f10e2e1298752869b42fc3c89092868b0b2c7a8429ba0e2424c12a8e888197001401e85330499015e002805701960a6a0c5d0ef0986062a198c54102d6314a17acc630a8205ac7cc429b8536015c8ad8004853700f402b80050e3e1c6c285829b0a66479c2508700853700f438f871b0a160a6c334805705ea01ec1e88d69066a0f74192820913ee19341728b7318264b4402082530dda36dc13b42f580ae00148ad803d0536196438f871b000a142c225810727fa1a2c35b93ab000a112c9748083010259d42e842f18e363bea14dc05704c700148ad803d0e3e1c6c114d2eb0a15015e00282290a524fd402b918d007a1c6c192834280af00f402b86690e360bd411480050a524fd419282632ade0d0a131c0050a5200f438d93f5064a2ae4189871f0e5a130c175412d80a60d245f34057807a0bc417a822909d6001429493f508a61b7c096805704c6564497d931b046649c45664263807a08a4002871b05ea14a49fa83250865015e01e86650cba001429493f502ba1b7c083931b00ae08ccac88c1880af00f438d8313064a1cb46d18ab9079a1c7c326823d2d4a00c40d996b722ca37cc175853d1b5a015c72f80a5066104b617a803d0e360014114852927ea0c941e68da304162ae4189864d090e35a4310829b04a218fc131827706861e8c10987f52a0a1cb4096839b0986131214dc2290dbe001429493f502b200f438d82f5064a0c4c6d183cd041635a41a2846b08d258841a68ab90716014414d92fb00be4bda1c5c03d0e360c946d183131be60f3430c834328061ecc29f8fff00ad0d3633d803c868b25f4002852915724fd401e871f0e361864243872d025a0e6c2618a670c521cda198c20b1aea37cc0968815072a45c217bc037007200047728ee70eb6389a17ad53b045200f40028529197d0bc611480050a5249da153d2eb0079015e7ea8fc900ae36b2150ce0f02e63c8a114c7ff045109ce12b92b6849f00dc01a80011ae6352c3ad8d6c845300f438f871b03b34a2c285403d807a00148af81d9007a1864280872083b3001427e803c80831b646d3403d808200f400296ad285a14cc0c941d1899e0de425a41cba816211417f837d0e8501063ff81d1008200f430c81cb06721c8459080050896133c9ee91350d6654cc2f585f1250e120a0e8c0050082072c30c82a08397069c01e41bd8d7e2c2a0d4d0a11d2e432c7b38745210500f601e884281570e241c6911c807b02ac30c803d0352464c0de8ee1192506f60d48005285a06e62908190835302ac01e80411dc618640d4903b07d24daa0d4c421207500f6002803d285a14cc0c8403d807a00141788619007a1c84378800500824bfa01ec0050a42081c0028041015615740e59597066e3b3419a863504123bd417192930a42564438e832505ca1b8417a815b007a074472f81d9075a06e47778613035249cc36785d3042a09846e982cb049e09cc5368a5714c208a40de87ba8353010477780ab075a0b949498ecd000a1484ac884570352093c6e9842b1a15093e10482cb27721bb43c687c483730eb40ad82f505ee055c21a842f1a16086c0dc803308ae571c93986cf0b9507660028539090e3be412792a30736577c93788aa83a3001429094270321072e00280ab0d1e15743448a5b073e0104aee837d260102ae020800503a202ac76480cba85a1c02055c1d1008202aca0881d91dc502ae06581d10156010430c800503b23b8ca1691930e42021c2258b2127ba1acc69d847b06da002c44f84b90d324af2065c0410196074477181cb1e29074606580ab0082186400282a703a2491ca088141287a1c8408686db01da124c21d41699f6e404c0b48e0483a30a9ca1680cb0156010430c80050e421b6c37886f5063e074438043099f8238740b4902a83a3112c23d8599232603ac44f96b1010e021403881d12b060db41a686cf22910a9e0558005054e0bc616482a8854f02ac0208619000a0a8656a8720819702ac020861903b2))) (q (q (ReplayFast.packedGroup 6 0x95c1f6400f8a6e0cdc0028323001e1c82009c50b016a14a4897400f8026003c00286bb008201741f5807b0293491494a407b8082003c0c4800d002601741f780050d7636ecaf493fc80bb003c00283230a1602dc05a8529109d010600780130382001418e83230d7647b495291bd27fa49fc134401380820cdc0094041800a0c8c3904013801a003c009842f001e0cd40098005063a4a9404080412b8a31b4b5880f9058a469c0e94041800a00340078013066a4a94acb86230c9a1b7c277852909da462c1f886391b6a0172009d579016e02d4013807f031214cc08e400f8a6e00141918721066a0cdc0028323001e14b4285801307ba27dc006807b248254ac34f82c501fe010472382cb14d5004e007800d000a0c8c19b84e7030e47b400280130bee180434f82c52376108c77d92eb0292102a009d52b23d9003e00680050b66061c0078335066e18d477792931d9a095c385826706763ada006c005063a1aec30181f30566003423282e30d4e13dc0c4400d800a07cc15982b7049e4ba403f85fb0c0617ccaf38ea52d2218141f88467001a062407484af023900362f985fb0c063a9430295e707e211c4974806f29aa001435d818701d6004c00682ea83e7093c974807f00de17ec30185f32bce535400283230d7607cc1f5826b054e06243a6929504e60cd43ac8720854f17ec30185f32bce0fac974807f2d22535418e86bb066a062422f8295054e09ca22fc5fb0c0617ccaf383eb0d761d1c16242738d7635c2135c005063a1aec27395c518da0074249826883e7093c974807f0c06001419186bb04d607cc39081890a6a36e20f9c6030be617ec127969104d63a9430295e707e24ba4a6a80050646188419a845f236a07cc162426b8be617ec301824f1d4a579c974969129aa001418e83230e6e1c842f9860507e21934310833500ba07ce0d7858516e101760c38e0b1c220014162805d052631b4294812d05d609a46c893691d42443c624827304d607cc1c69120849f0cdc12744f7895e5082127c6f10c06001419186bb049e0acc23286a70e121c8425cc52d0c250b8e2fd86030be6139c550424f8a6e14cc19a800506460c7437885cf0e420a741278293056232ec03d83dd04120bac32689f70bf617cc72f81890d1e13dc17184b904a21d92127c005058a06bc03d83dd04120bac390864d13ee58ec2fd85f3053a397c0c4824f0d1e13dc25c8251046e09dc3a987a30f5e1c0225cc2090c9a08f4046875b1c4a1504762866909722bdc48588cd065625ba2e7c5fb0c0617cc00286bb09ce47b4a9b95c10dde5ac439b823d04c21dbc1628721041e466c21195ff0b9d1dbe17094230b42201c20f842515951bc629b86f08e6f17ec2f986bb0e6d1bc63b780050de20acc30187a5031212bc9a147a5a842062235fc60309261afa3c8c4930e651dbe00286f1063a1dba3c6c1410b72410c2d3476f8c0617cc2fd876781d614b4b14400d8366003235fc5fb0be637121f6ce5f07da1afc104876584ee1e8c3d782dc8ec7363cab68e4087db432c62483ed1bd91bc600285b3030e003e19b83230e42193400783350c69003e77792931d9a095c3788209001e1d6a3acc7090ea7180c35d82c50d4e06bc586474da5d201fc03780830bf617cc30194d50c0a001435d84d7278a16e493384928e8f18142fd86030be64d4c2df826088bf01bc22f835f20cd1cf6b528d7b04791cde38491d88e5b082413b926305ad1afe09786be8e231274347470180f60f7410485fb0be6001414e84af0d1e0b8c16e46f591524642378cecd04124a4c72f82770f461d8c0888eb68ddf1a7c07b96288ddb1b7c8c746d989325a022f1c5e31f21187e30f957e8d7f04940998f428d1f4c4480b468ba8e62ec4634817917f91a0e4818c7285e742648278df91d1a43ac87882f321d919ee3ad8ea087ff0ffc98d46299fe20b3c7eb42f787a2139c771405d80ba0bda22fc351002a117c134449b87120e4c69443bd8c460ef2055c89304ee4adc3cf925d0156385cab68e9e88bf126c22f4619a382185620a82ea85930b2422846138b76142a2f0cb0d0a55176e6588c2f17e61d1467045d1893e439202dc05b1489173e97588df2bf916eeafe84772b7516d64108bb687af32ac422438b87160f5a2c1c44b29961a1c25b444384ae094c22145819e3e05cc80a44ab895657120a4c14912b9015e02b8f531eb60b3c83845799e1a37d40b990008a570dac35b848089fb11dc07581c307e913de3d68758898728f41378a82897335fc7c244a79eca3a5486490810e8a427a239cd4d11b23602103c20d20f100f622585da800b1ffc0028341066e11cc01e8207249107666d88164807b001419b803d068211cca9f84a7160a1ffc13f871f0e3618640ec93f51711129e00287ff0682081a239c0050682210a0a9d67107d23d3c0a9921f0c2a23c21f4cff902ee37b20a9c7650f623d3caa081171edd016e02d817102f23afa02dcd6f02de365a02bcf53059a0b2c7a44005807a1c6c002400da10e0fa402d4005800a015c8af800c819741b47a78f58801b1ffc0a98057007a193430c871f08e6032c25384b9067214ac24f88f7001a130c288892c89873cb40bc8e208973015c01e81530ffe11cc06584a70c9a18d47668209260a3bbc30982772c0a1e7a253c335067e3b8a24fd0c32132) (ReplayFast.packedGroup 6 0xb0217acc5b18d22ec466e8c8085e71bdc8f64149829231e213bc1890a665082116d2510d9629d20eac339232d05ae099813118c905a69cb8cb682c717f42b9857102c62f720a9c04b009230720a4cbc702ee33e207ccc3b17f630dc0b78bfc81df20843cc8bb102e230da053c5390a42010a02ec07500de10f2009c005001a004c387863b0dba01740c380ef0a5e14d4a10804f0d763b24053850b0c464eaca6a868f27fa1a9458681af058d03be1e885352841004e02e8187009e0034002815300261b6c34f86df1d52142c07c833d01dd03e600681870db61b7c754850b07ce1a742f78005053a0d0c07c846d05720bac4b5814905ea0cc45eb8c6f189a31720a4cc4f02d631da07cc3eb030e001435d93fd029236ea009c1530026568c311923c80270174009800d000a05a425780f9268505a602e94210027054c02e8187001a0014764801307d60f9c31186bb0686052409c822d04e6047436882c7005a57fc8c296928027054c006805d030e3b2438d83430272004a0a9c05d030e003413b40f9855e0d0a02ec71500b903be06a82c1232e042c9548435005255aa02ec05d031102ae15c8342814f03541ac80b6813300aca80405d814e0034002809700ba0a440ab82fb013217cc2fd92e92b2e54fc338806f001a506400282910dc21aec5868b31124e12942cd86d080bb029c04b800d000a01742738437113e57140118eb901f254ec35d871b05c247b49fe83df0b725a0202ec05d0a5a10da02ec00d24920034002809729b21aec241950d08fe0d0c0a3805d0b7217bc2fb86030d261a7c36f867104ce0b1cb5892d10b55017604b94d9000a1aec23f8c5100ba051c34c84d70a5212aa02ec47f18a2051c02e40a78e2a003413b80ab05020bdc00680050e360bcc05391ed09ce11dc1df810b23420752053c0ab067a003400286bb0e3602ac13f83dd05e6483c6af82f701d602a432f866b065e4234160839901fe029c077858705d605a48948889090e38e41f4820d02a505a600180532cae1b4423340a7aad6236ca0c80a681df001435d80ef092605a2197d53705260a4411e80a685e719bc055427784ee0bda055c2f7001a02ac13bcf150e3612e2055c2f70e3602ac2dd91ec83ab188c075816509fa008421840ab801a0bdc1a18005027e17040ea91a10c0a02ac31080df152a5a02055c005001a0d0c2e081d523424c5c7788e3905ee0abc35d86bf0bf617cc37082e5143220ac38a871b0c9a19a4a8b903501562314252908d1cbe2864450916104ee1e8c3cf925d0e761d8c847832f1c6e0e6caa540ab943240d4326814d0006009402992eb22ca10cc45081970155075600682f7068620ac38a8005055e1aec38d864d07ba0fb41de86212a2e230c9208533001a0f7450c814d03aa000c887912900ea0094022805100a627d4122836d0b2a0bca0eac00d03aa36bc23886d11b22163c179ca89241e42341cc8a19041610cc179817728fa09046e343bd81d6003400286bb0cb21984b1480a709da14a41de86bf0d4e000c36892db004a57fc8b243ed8cba19943b343dd98fa34040bb8bcc85ef0034002871b07a23b8c17b91ed0c4613041ee833d0cbe1ae449c86ee87bb00341e882f71dc6130400286bb0e3647b431183430b820b848dd83ed246a074c2c682c708461a641ee43ed8c4619641f6858d0dde0b1a1f6c66907da468411c83bf06d6074a1f6d6b10036171c0e943dd80360d941fd433b8bea17b4388430980ea01cc5af42e3859a4642153c2a718ca049460d42a7824604bc60f400d801a001419180418a6e1c82006c533001a17d42fe82a70082508408342a7866e003429683350bea17b42b78571054e19c415bd50114bd0a9e2fa85ff0ade15cc2118267128e07dc2ed8cc684d718fc961400d86720032127c0ff1af607ba0f9c59b0b9502ae54480aa82d31e3436840a78dda58a2020c13b203a10fc205400fa6aa4aca006c0050646003c15b82bd0082029c00686dd02d211b419b87210c9a07cc0e082eb049e318c6378c3917ae42a446c424f849e09ac2a08cdb04123302135ccc50412337a127c24f0a8233046878c4f11b22fb2127ccc518a6344446c8bf083e71b7439086df0c2505a636e86010bde0014191872108460fc42388d3505d500360538041000a003c00683232a561c8429a87a4814f0104002800f057a0adc1918337014e1b7436f87210a16193462b8cc91892345446c8bf4814f00141918d830a6e0cdc0208005001e0af415982b7001a0c8c35d87210c9a31240b4842b016a029c04682eb26d219ec88741699892001435d8169014e1b2417583ff1b1a3a84184854116a239f2053c791248a36bcb4085f90be2371202ec49309ad010629b8187001e03ac002831d057a0acc15b800d06460a7402083370e424904326862303e61b7c21b81651cbe0084046805d08da042c23b84fd08622a2433481f909c20bac0cb8b89184a334c6888d190092029a0f9c7210c4603ac0f984e7038611dc21b931b07e907ce390862301d607cc21b8165013e0fda0f9c721000a1aec29484ed2316377c353407b850210c2020c00506461c84002832323da003c075831d057a0adc006864d066e010436f8165011a01766248d1517ea1d6c6644041a3da55e40c380eb0a5a059404f931b0c9a001414e82eb2d0236bc9b48ea1221e)) (q (ReplayFast.packedGroup 6 0x19c495680f92892342460b8c5916ba525a0b1c0170d1a2f5425780170dee010411481078d2a17d40f0403f81ae00fa020c0410df215bc2b685cb0d4615cc0a9868b1366461416381bf0e361a8c2b9856d230a0b1c3458017095e00541a885fd0d4215bc346850b020e13e42078163180e48b20a9c56f0ada172c00b824c80831bdc37c8017095e17f4350856d0ade01044d9850b09f2041c0b183af16be537410d842e80831bdc9e186a300824a9419a82c507dd01062b68573230900fe00b84af07ce02cc2854017802e0d040b48153002e1a8c020803f24520704337833d058251246848c9b11a611bc5e84041867605a40a98017002a0d443519481007e010491483bd08da0b040b5828905ea329424184ed0e360fdca249474808300fc19d816902a6005c257856d0ae60cc41de846d2ad605ac2ff86a3060200541a894810582329424184ed06ba0bd402083ea86bb50b407d8015007601b43e383512b460f2c1ae922123490ef619e8016807f00140b480170d4600fa13bc0dd04ed0cee00b816924520cec1b6c6a3058e0a9e19e82a686771a8c2b68573000a55ac163427787562f620b4c337002d054e546801680830fc41ee40178082005c28684af0bea17fc2b78169032a054c209846d030a1c4c38d945704ce16c41bb82eb151e458c37f4153808212bc0a986f702d205b42f685f50ada15cc338833f136609dc00281d708be51244694277802e010437b816902da060c0848baa82ef10fc16141698082005c0a981690e36070437b83430ada51dc1798b9307d210fc1618bd102ee26020b4c4af002e01040a986f708da17b42fa8671002a0d442b6856f0e260cec4cb827702d20014a4a9435053a524c4d98cf31a124bd48e08b46867717d400a83510bfe1a8c2b6947705e60bec13b8169286a2e4c0a482670f660ade2a082ea84ef17b42fa8671002a51246658d391a8251d433681311106460a0a9d4890083005c28684af0bea17fc351856f02a6065413b82b7082611b40c282fb28ae099c1758547101a44dc02087150b622e243814041895e010215bc4af0bda17d415b867100810b0e2b6856f1492234452542b78df20ada13bc33902a7005c23682770686054c13b8017095e15b4a3b82f3067610040e082c3172619b41f4843f130215b45c983e905e6028c00a83510b6a05240bb91ed02622f441e58c908677005c25785f50bfe1a8c2f6867105f60cc40b494491a1251d405e4331895e50d419d42f3802a0d442b683ec82d352c4175415384ee005c00a803b0d4615b42b986f906620ef4179816b06da46141608169285a58444cd815324424fb21b6c56d0d4615cc002918505810cee4d991ec85e715b42b794dd07461be452f4277802e11b42578017067600342fa85ed04ee19c4200833503820db42dd82f286db03240b5836d002a00ec1a885ff0d4615b44db82bd086605a49108bb684ef005c37c8277095e00541a885fd0bda0bcca1a83f48677003400a83510ada15bc2e5944919963204336833519ca04bc19d9481080234ba19dc0a3002a00ec910804717ed005e00b833b0e360efa19dc6f7002f041c00b84af0bea17b419d93110a66466219dc33b077f15b42b785cb05920fea19dc339002d0b26351856d0ae613840eb4017802e0d0c2578107002e0b2443b8d2f0586010419d95471a7e0efc07d85ed0bea19c400a803b0d460b1c00281c105ea10d491043fb8d460b1c00294491996342464d8b5d048225ca164c017020e1a8c2b6856f075e2d7ca6e8c8f04360014153cc071335005e083887707f634bc257800d002a00ec2b7833505920bcc0c383cb01f60a9ca2d843722f634fc9658903002e335c86d8c0c886f516c15380fb1a5e005401d81691922250c64042c9895e041c1fd833510ee34bc00686950bea1a84351869b0bda1a3421b82c90ce20cec0e08bac85931c84a248c010592305c6658c8119ca31640fc888f02561f5a21bc5ff0d460b144db43fb895e041c1d78b5f0ada15bca6e85cb06760a9c07d821b0d46323c0fc8877002a1be421b83ef05e60fec1e58682885f1a8c21744af8ab212ba276c0150ada012c65a942b190513861df919687ef005401d83f6807f48a401f44b98d1a2f52257c54b022912962528d04895700541a8921d26ad0ade2b785710a660ada183cab713a60c1c58c44a5802a15b46a48bcf19ba326224dc56d274e2922249ccc7196209545f94483890608341008c9e890733940ff8cb488ff00541a8856d19fe331c6a38c97228645f222fc9911332264c4ca84151a7110fe1208245176510de00a83890722349a21ac12902462fe2219c01506a215b40268f0b110d10be162832488570af40eb43fb87f6005401d82f3030e0f2c4a143fb82520fea1ffc0e102390fee0978c0287ef028c93443f1866252b4397942d1856150461643ef8bfe1a8c4db43ed98b64694a2f8a4885eb00542b682f487d700541a885fd0bda0fd44dd80bd19e50fa600a856d177a322c54f8d0887bf33e429e8d048193028c63080c917610f76a598bb0877f00541a885ed0ae6086499943bd814631d40688c6086db126c00a41bf802a0d442fe85ed07ea15b46798c8b137a26440df897882d305a49cb8203190d05ae0b58b8f18f10d66026804717d10cc600a8391072634c2197cd431a6614fc63d42f78436) (q (ReplayFast.packedGroup 6 0x5ae0ec8a0c822b0c740ab858d127206fc26082190461028e38b801d09f6118c11480a309f614e40a6871f0229058e0a882ee822b045415440a38a7205341a881630e3e028c1548a3d160205dcb258b2281471c7c15481770c5e28345bc885502d6028a0b1c71f1456058c375885d0fc6294c5aa8835170908a6002801d08ee08a418e820102ae50642c682df037e08c61b181d2802f14e400b422f90261322114c31d21f60f42100c31d127107c618c8311143907867418e6d059e38f20a9c15313ad07664c083151335075e4e089d7236627320e0c98f12ee0c2c4b941bfa8320f5a00ec71f0039066659c830d14a1058e18c94ec803b0aa438b801d13de007427d8539029a04560028b8316a62e9c58883b30c1e18bc08a8b3902a221241158a50822b231498b92e7173e2a641128198803b1c5c08a84fb13ae045427d81630a42112c4e089f1135625349f9801d13361ab447792dd13160a3c0a4401d8c5e26ac00e8169136a39cc4c04163822a27c40b181538a2a273208ac71702a613ec29c814d0896001400e811517090666196960c822b148408a800482a71c5c27d8539029a14842258005003a054c5aa8115929a4fcc0b48199238a04520b4c303063a056c0ec4153800a112c00e815302d2066442a816b8a42121c9f9816a83334f2c0bbc319062228920b5c2e7076618343698539240e44dc08a896f0a2e2e8459d88092a4a569c1178231088d045608a8a090cea59a404f957c82d30c0c973831d02b61304302803306fa1f420a9c0050146054c0a5815106062cea0b1c9c1014627c20a9c3b309c6201442f93cb0632294a0a4c9b5065226aa05ac0b72b46020405a412fa38a4ef208ad1ef280a2c2a083d2c522ba0d0a05ac0b504c200a459541058b02381a07dc30d0c9d03e6945834a804b00ac01240ef81ba23ea00ac0870029032632282648147473c8f492148123183c36b4045a556063a020c0c1158100fea0c895e804b00943ef403da4923b2200ac0891501002630d88ec800f001c01f803d0012277452684870612014c697804f01f60144022801500760d442b6856f185e32c46958d4704020d1c2c8894b06ea450c3e994770e520494670403f807e00240a2803d000e17d42f680411a8e0d0404893110ce2036c19c808b0e2a495c23f820f0b62344cb198a08812300fc1a080a3000e331c0489448814700fc0038198812300541ca803f000e00ec34a85f50ada15bc3908707067e0ce46708d130e1a33fc43b8185062e03ec617945b05b501060038009007e1a8c2b6856f29160ebc9ed94dd0436066492b86f9067212ac67f82c1274e0c4c4c0403f800e31ec01f803d0d36001c2cc8a4d090e0c240298d2f009e03ec0288045000e005401d8c2f196234ac6a3812304020d1c2c892970e5100fe004803d000e005401d835118f6028c4ee8141007e351c1ca80410796487479083ab0e66035ca1a8487011631540fc8091185e012409192b1259102462438007002a02441ab8d2a808300240208875270a001c5e58041002a00244ee8141007e351c1ca8c7b014600f401d856d0ae6331c064947719c204bc6008081041e2c6c658864d0096238c2158cfe8193001c00a83512286126a020c009000e00f4175832f10ee297a01fc00718f6028c2b6856f2916172c9e183af27b6331c32694dd1a1607e46708cb1025e00fc0038015071234ac0488bf30e8a30ba01fc0071962012c66380150076124c95b403d80121574004856f0ae21544a3c84cd2d89005e28f814c80131a6c2cc80078012001c1848073002a0d4435185ed0ae6005c19f8339000a4ccc1604009800e12bc01e806f004245fc0048896807b014c02786950d421ea4526848f1251005e44b8006801312bc003807100de01cc03a85ff0d46003407782fb09ce006a003c0090682010401f80c90012001c00b86950d4648a407c833d038205ac16084a5007a0b6465283591a5e120c91482f50146005401d87350ee648840cf853d0291010619b8008807f2a34004c4af002a0d442f685730012041402081150e3600fc99980890a1254ca01fc009007e041425780070e2616c492b833f02da010428080170d2a1a8c2b68b93094a0b0408383e8822b005c08a4107807a0c1a082c0090e36002437b80f9038203240208017095e00541a885ed0ae60bac082933301120204284843c820b00541a8856d176e2e4c1ef8177295d03e60648017095e31fc17540c988da001a020d489001100fe37b8009800e12bc00b8107007e12e43094007800e0d04003856d0012010406480f905922e4c1f4843f0d460b241638005130103e6a448040819317b42fa86a30ada15cc0e0951d067e465c0eb8c07291219c45698ccb1a12326c60b8c59048205bc4c04041801215b401f804105922e4c1f4843f0d460b2416385ff13020bec1894041807e1be44d98017095e1a345ea850a807f005c25786950bea17b401f815303e1002619c8007800e0104004868b24520db2020c0070ada15ccab580090d460b1ca9f80f9054d002619b8007802a00ec2b6804102c605a434580c905920bcc5c983e9087e29240048395020a0b0c2bb864d17662ffc13c81290f42001ca2c4009887e326c60b8bd116ba080c00481290e82370a0b4c1630686058c02082c902c601042fa86a30bda0bcc16381c10146) (ReplayFast.packedGroup 6 0x16b4468841315de2c241dad36125810c9e38a95f102d6053c1da830d13dd05de0b586110a6214dcafc86bd0d2e57c438a814f153229cc53d8a6b152217341fa830f10ba215441287fb22e605dc40f85ad07ee052c91a96cb064e29e20b5c16b13f505de3168593191a194c1b7817714f10fd630693c113150c9e6388a8282d705ac50b43138c1a4f044d542d3904a1fec2c98c8d0ca60dbc577817788264b02087c28d064e1eac08782d282d72604528814f0c1a05dc0b54249a27612020bbc3050dd65a34512416b800a14dcafc86992be214c40a7924f02ee50840b5833f032105de0029197067e0b84622416b82ee015a0a7c5370c8e1ed49fb91f72be21a2434c86970d7a1c5c38a828f04920bac0a783b912b20aa4228816b000a4b9c18e85f32d2a4ba41fc849307ea10442408413083e014ca10810b2b12064404585cb06820cfc11181bb062627ec50b8a490d5615ec52543138632125c02b8a6a82d718344c589d7139a26ac4f389810c62143c0ef826f02d6052ca278803104a1fecafa859682d72dcc17e81f72401053e32391f727ee1a6429b871705d61ed412495f1051e1c54285816b25ce0c7418182250296053c1898a2b0552129420a84ab092e126c52544ab950627ec18c8c70894b28b45a283190a1e43e224dc62d0ace105424b8c9d1479125e18c809286272cfc1548b5914f628d41d9889c829f28ac4c584971006275c4e0814f13cd05ae002816b10aa481c18982fd0296125e4eb944f13990c4e18289d7139a31c44e042498e2a0aa432391f70a6e1c5c17595f1051e27bc00283130c8e14dc4ac83b923ee11449fb95f1051e1c5434b868925ce17ccb4a92e907f20924249848107ea508420f95890b9606441a08a990a0e09bc5284493a2760f8496043f987720fe489d84108627142c5a98303029610545c183b3062629f464a8a368627143c189448fad360aa21f4c54d07d1120e288880310d6223426f447f800a266a161c2c3110111ce8f593412062342a237c52915ad119e431886126b50b6e35b803306c6187a15ac2b505b5118e3448a2282072acc081445fa7664dc2223c0051315111614e8004887f0eb4685443baaa6125c11443cf9fe636ac1e78ff4886f089c1379186886b05444cf89650cfa1a14402955d0bce177c3df442b86522bba189cb5313de0c7487d91bf14a1004692e8739002202ea020c2570081070618981c087db13542698b8c85c716bc597400f801e20ea16ec04f253109e622983c923ad09d68b5941f042e09820f8c01d0ac506a6006805a833310d421b81711f263ccc72687451f150556028819900ae22ea02dc42b06820014207842b00b61c6c0c1931d0a5a05520ccc38b067e0d320aac05104c2142c45088c1117e0fb4467405b88560cfc0d4842b000a060c0c2840f034a016c22f411182ee066202dd3570c9a1aec14e834100b6044401a817102f2232c0aa8209048a09e43d187af03e23ed409982dc83e311d47278e3502660b8a0aac8cb0e364c7414e8ebd1f2639247988f991f36011c1668af708ee3e7c8c4844503e22bc2088c29d0d761c6c02d82751b2a37646c28d571bc20ba404a80e70a16044426c815484eb0a7435d805b0c9a082413a84371b36380c6c48d5d0ed205bc04a80492ad235cc702825108ee03fc6258a8915ee382213ac20908e62e5c09282cd1196111c6a7405b8c9a016c21a843f04ea365c6ea88d9189a10ec0fe8dbd08ee16fc6e6427582e202fc0478f8f048a095ca30827488bf10ac38d9357081e19341a0852d0a161742223c2570e5910fe72581711ab110de6ec8d891aba1d146e744359bce05c47d1442f82e238220d4c42b028a4d5c0028183263a0614207871b034a0cfc21783af2086342c47f85350a520984285843b114206a436a8a9908670c644fa442f881e10bc29991f0885f103c21581450b7221e41d58341150d10ae009840f8a4a1c6400b440591f255b21fdc9a51a6e27421f8c5390e2e1c744c5814d0a0a0fc21fbca8b11a22a421f8c4cd034e57721f7d5f10a620e121f6c31108090fae77b8678838307044c143e98a9200721efc63d08190f762ab801c87af0f5c4c68d2313710f5e67689a10656261a1dfc6e3062607021decb49279200ca1b6d56b05810d76a109196812718c404943598c1e1874527401d8e3a0072139c64b10f900762ac801c800f001c1394013800e004a02fc00700bd0bb600382ec86af001c95d409b800e026a1a5c0070dcd0cee00387548663001c793432f800e48ba18bc00724790c2e0038ea48613001c98d4307800e302a180c007276d0bd60038e8085e7001cb1441b1800e06c2177c00718810b9e003953685b7001c23342d9800e54aa164c007124d0b0e00394d4854f001ca134289800e4d0a079c00701e502c600380b084cb001c3034229800e1a9a0ebc11902160b8448e415385be0b84213411599da26aa00ec5050039028e1a38374803b1c5c051801d08c604540a9854b13e213ec4eb89b513824fcc4f38149165226020a9c4fb0146054a08ac4fb014604542a5815313de0634181811b0451054e4f881530e3e269415481d710ce485208ac01d0146152c0ab847709f604544f7822993e227044d5899b0d5a08a4477898a825f04bc90a4229846a4a9cabe828f066e17c401f41d98d8626aa0ebd1e503ad))))) (q (q (q (ReplayFast.packedGroup 6 0x8c1ab803f0db61acc011844b0d9e08a414c8297063e092c38d81bf070207ac52d84cf09a24cfc05381ef0b5107ae908965b05fd00fe18f824b004607ac36d86b308961b3c1148297007e4844b07403f85320be401f43578112021423941eb8db61acc22586cf04520a6414b88c5063e4f7438d85eb0be61bcc5198371010a0d5c39f800b03d650521b8c6cf0baa4c842d181ef17ca37249084023863e506445a81bf0046484417e86990a0d008e3898371000a0fec38e84fd02960c7c9ee871b0e3a12ec17580050046275a1b8c6b50606092c18f941907a603ac973860504760dc21e9c291063e465cb20887e86e300cc23b837f0949092e18f93dd0e3612ec1b8824b07a6144428b834b0d7a14640a580238046201443692150551146618f931d06e10f4e38e82ea84971c74175871b055228f41b89317063e18949ee86b3097618bc3088a8309862d144eb82272cfa1054052883f0fc21e4c1e993450495145e1b8831f116a05a41b1894c8a1f47bc4f345078c865b3a281c67d09bd13f600289c481e70e0c079445b8276116a124c54b0ab2156c2ab81f08037006c12443e980360fa21f6c01b07d913e600d8bb485b7006c16d41f1803607c213cc01b04f10ef600d83bc82a7006c0a9401d803600721eec01b07b906fe00d81be89e7006c2794277803609da0b4c01b02d101ee00d807a8287006c0a144f7803617821dbc01b076d0f6600d83d889df006c43c434b80360d2a276c01b1551138e00d8cc289c3006c2e444d98036590a269c01b170d132600d8f008007006c0014431803610c2183c01b060d12e600d8eb8895f006c80744ab80362112252c01b0fa1126e00d9008892f006c855449380363b2a213c01b084d11ee00d883288cf006c5ed41618036058222dc01b12f5115e00d88ae887b006c47f4439803624ca1e4c01b0791103e00d845a87f3006c91b43f5803630621e2c01b18210f0600d8c0e877f006c5f543b180362f9a1a2c01b08710c9e00d8bde8643006c5ec42fb8036532216ec01b2a110a1600d87b88333006c28c4189803648920aac01b1789053e00d8bc2823f006c5e041058036115a053c01b1771024600d8ba48117006c5c6407580362d22039c01b161900ce00d803280e3006c045406fa16e42b202ec05d1fa618a202ec7bd1e7d01660828355059a0d12029d0b72161014602891110a82442a028c53d0ead013e88491752025008ea2784e307662cfa010cfeb023e3f9200dc0530036102444b800500420a4429b805d00360b740298721064201c417d402180420ce40c4402180e60b740378059050a225c010917f0a6e0144011804f0a5a05940c4833f02aa06644fa830d0762244202cc01b00b101c62fd892280bb225c00bc005002e029c2a586b480370b74038806f00e601d4048814f064e01741e085330a06502c1df801a8783053c2999590864f1c74048414f81220b7444b8005029e0174193968e831301c4037804f00e601d40c495910a5a006a193c09105ba0c9a0a7c0050a72010c2ac86b48123024444b8017034e564200bc525002d024616e889700e201bc039807500ba053c04883c512c624fc482896106222ba400d8935078214440a886730bae485a1e2c2dd029e02441e289710c5e243c02e83b900a60fd48bb940b029623ca1fac8970a6614b44958cd112790f1644b814f07ea0f1418c88a687eb225c18883c5829e0b74306805d004600841e08ae902c90f06209940b0a1a58ec175819510ad053e0a782dd0e410efe44b8053000a4b9c8258302864f142402e42dd85ba0ce416e833f077e225c16e832707820c6445943c1809e0d040aa42dd85ba225c009959085bb225c38a83bf0dc614e420782dd02990efe38d8968876b18bc91c43b1917e0cb44744347a2de1bfa02cc05300b25512193c0512c450b7626682dc842b186c03c898a81e71024225965f02764d0436786432ba60ebc8f58215011610b499f8411253e1adc1e083c5045203cc1248033052e1aa2189d0b3217214ec85e430b87ee4232171c7130121047e29f811e85a75a3437442498d762f7c114416b868e117a049c50b08f5024638b82eb0e2a0aa4afc86890a6e57c432385310e2e1c540a786dd01260944048816b049234b4b18963504c250c4044808503ce084c8bd9531087a31141e58339279a0c2c1df80051d6237f49708e90849314dc29895f102d61144afc86970d121c5c38a834103223114a108c9304922a5a0b5d57d2c4a46541a080871889024629b85312be2024c0b58b9f16d62944316822b05a65724ad2962517062d4c136850f01210b4e29b87150a6257c4afc868905a61af438b82e3192631141a09533011234b2171c4130c5a107c54b836f227605dc38389190b250b4e3048a2f2466569420f8a97227656220bbc6272b1105ae049814f1672289430695f1166618b429b95f90d7a191c2988b1d05c64f2c42e8855104a1fec903816b164650a44ab841306de195c2cb826d1c1905aeaf885310a6e20c4a2783b1029627ac0c78193005e068c08e40938a6214dcafc86892be2053c0b5817705a62ce404982e3863226d2049cb3304de18c475580930b5a0b8c2098415076a2c5a169c16b02ee0c9c18782d308ce4a02169c5370a6257c4afc8689061e18c430886bd0e2a0c4c585885d13561e5416984972c9e) (ReplayFast.packedGroup 6 0x39443a5875107961fd43ed800b08361adc32884c51a0e121c1c2859b05d9012e0208cef000233c401c8cf70a76143400c81f106920e7467384ab2c4a0fbc5334041800233c401c8cf70a760e5c030856921ee1224a1740398096310c0208038809700046788019197215a4078914d2742339c2438be119de095ca7b93b1101d0106020809517c101060258c6717c2059c00c8cb900c20104673404b800233c400c8cb90ad615a42b381811886339c5f08e1304ae011c04a8cef101e4e843a480e101d21c9401b8c04807311c46024001800233dc01ac46919f900061d28081000200dc01a8c05177604d406b807080030004683839b003232e4105808100d2319c06683a500c2013467784011a0614f401c8487023201c406b8bbb17c20ccc3fb80d880730184a108c0517c2010c0239268800301a4633801919722ea40258001194202ec6778039009a08241018ccd191204e40d6835311c206c418040399752159c01b803912aa048c6028c890b3a00c415a9542809b013406680610ad2159c90f87290eea1f4c1ba848728423014095c0432209048e01c803519120f945dd40bb8692100c2bf8122800307f4000404b803232e40348c67019a01845d4806b071a33bc1a48401080615fc681853d0246328402580ba8247540c0d983fd04c902ee2b585670255020600c8cb900d2319c06680610ad6159c040808503f2048c683843f194200041c68cef080202ea095c1e304a6339a091c1f9019a01842b58565073600046508213041e3334644812b10521f243be8773038a11140cd4001819a01840008be08177340c673853d04a6078c025d5d5033d0006025856b0ace09540f187390f161ca43a580010175024604a872280d30e945ab80db0302310c0fc8137003232e42b5856719ce2f840618257175e1d2c3c587c903c6328410987a7199a04ac68340198ad6159c00c83a501ba048c666809118ce04dc5ab828522d207e46838ca100d233dc09588270e7207941658ce680d301a4a7340918032048c666809128423014021817319ee116c8a681f9042e310c64494c1273209ca0b9c019032a33f425f83e1003a03ba048c019024633340348cf7012214e467e83e101dd01a609d845b050a07e410b8d0700d23222091c21d05f1024600c8487012203641cd8d0702320a1206cc0610989024625f8019074a0484048848700c21fe43f887f50f061f0c3e987730256341c06c8065034103666028091032a00642b4856701b20dd403180c719de09cc5dd834907ca3222090c48701ba018409a84d9050a01c46668d0703f2085c644806919ee0e6c117812a8123006406e83a50086301409a84d9050a33342388d0719ee04acaa884ca808705cc0b38bbb188654ec67e401999e2024463380cf003233dc1cb85410086121c030926e81b333dc633806124b5010e5f080472842301401b809118ce33c400c8cf70a820e5c067833d199a018406c8773033a001449c804281b30184a5c87351a0e08140ff8c891aa6328205cc1f105d500660488c67067a333467880610ad615a409d83a70172341c10f818917c203540238bbb006a023c06c914d023a50840708c0507a2006206cc569090e1284677914f276253da05cc13b019e01842b58569041a0e6405c8c89042e01c406a8be11776011c01a939d011e04841ff87228173083401c8121229a50846218c0504e64e644324091867a33342b3856501b233dc1d3843d0122048c6838207042e32846448069284230146738be10546096c24a40698072159c2b28069024202e43ec40d981b204dc19e8ccd19e201841cb835722d201c465081f9043e085c0258d07191204ac01c87ed00da03145f043578ad20ea41ce8d0719de04ac41387d321ee0614681431f800a1f3217cc3a501ba21c214bc393025109ce2b5856505460712108c21f031104ae2b38565041a0e6c2de41298ad215941ad412384220242090c4a119de01340308069071e543a034c5690ace121c2508cef071e0dd2033c5690aca0d6c8a088d7070e33c4677855f09424662030c06118ce048c6108129180a03a40988cf700d215a42b3856528424e84243847119de531c675406180d2019c2b4856500c206046108121024a301466682730f0a1f1c14b406180c201a42b48c43067e3334099812b024a33dc6028c212842121c2508be108be33ba14bc12706b633dc2388cea84e715ac2b296ad10560a74125c1c5191107ae35d9621039a11ea0edc88b08f906fe9348131024612420dec8b5037d006600c9498807f50b425193828047076c011824b063e4f7438d871d097606f4175803f055248cc5ac89d7168a144c0028415076a4c5c261403f8e3a076c175831f116a06fc227802327ba1c6c25d87130a2200fc5ce923110ce1b448f282c9000a272c93c89be807f12ec38e81db05d6144418f88b5037e113c01181bd04964f74389921510d61b4441287fb059200fc0028eb0807f0bac01f93d31699076e01184bb037a092c18f93dd0e361c7417582a90c5e076c5bb8b4d0a221bfc53189e483b7092c38d82a9246612ec317871d05d6008c0de831f27ba15940ed85110dfe21ac3f188250ff600fc8e086191cf620e4b3e823f2ba1076e5808b7b0b5e399c27c8a82807f182c17581bd27a619545778b4f04da399c8ee8a7903b609ca011c24b0e36)) (q (ReplayFast.packedGroup 6 0xda42709620811b02341888448811b284418c8ae4810f133c22596b3074a107c049408194e60c4454c407fa456057c011406d8d76396c267836522ce467a026c0cb009901ae974809a80d31a4439840678f2e328a032d34f13dd018e0528d9880c3158c02f8406809b420c0658f67059e432a025c1ff03560a7c242878105ad011ea9a944a808731f429e8d44808330c46718bf519921d14659403987721adc1b59235241600e4020869d09020ebc02395fd08460934021968122fe126404c4047a46a00e435b836b00821a742408ddd22ad010631386b706d6504c91a8041010e01fc02385d2809326a44d789750c660022023d5fd25d20b62020c6270d6e0daca09923522ae011cafd80411c56212c16c8029117a45fa020c36b0c4e48d435b94130082011e1d6842500e101060208509241648d41dc80490746171c023404986d6189cafd9157039a00e435b9413241601c405784f70087189cafd83b902ee09a436c824c8073189c35b836b2826455c01c955f2bfa010c40c82fb29520af405540398c4e1adc1b59413246a00e402085090c4e0dac905923522ae57ec02188bd07722574023d2a10815010e03f810b0e4e45fa020c6270d6e0daca099235244e40f401cc3ad0ba500de2518288806b50b423c82b3054e508200cc031046100062b4856b000230840208c0501c600dc024803519ee00e408987610e4a023400c8ceb0086011ca868bba808f00046108041180a038c01b804917c202fc047804a8073010c0008047184100de00c8ceb006e00e2023c48b091a340c2008cee8087010c67b8035803200d467540438086319c678801919d6011c01cc0391809011e0008c21009200dc0718be1018a012c0238cfc809715ac2b48836808f0064675808d011e53fc5dd404399e2150425f819519fa00741754041803233ac01cc47719f900662b48565003200e467b839306b500e600c85690aca0d6c0208cf10756010c633814501b601c40fc8039180a0e541c480471a0e33bc3c4814312ba1df466682731911010e67e8043177600046108039180a038c3318b7e808700e4602804119e2010c030953b188646bc5f040418ad2159400c9140807300642b485650072341c1ca835a807315942b4801906b601ac1c8838919e233bc5f08141050a32e41d78001184200e421c8d0b199a1d1465040398ad6159c06b8bbb0072328412a840503c500e62cf842d117900663e787cb0f0e1e3c92e87710032319c01c838700d601941c98391072a33dc6788d070256301402080d717c253cc5dd4041800230842b58567028210e46858ccd0d5e328201cc03919ee012c0208c04809700ec3e3803919ee1f2c3af87d30002308402480610ad615a42b380e30e460234031806d009a2f8465c808f177603540338ccd06420e840254067800230843bc8ce680c7006463387c70eba1f3c3c180011842018c06680c7019e32e45dd8cf1008609dc0808ccd053a33f413983e707b63222026cba9041207f41058203199a32846838c892ade06b4a5e88e1055a01cc114403980761f2c00c8039188601345dd8cfd012e12fc6339487003a0adc678404d8f964974a798be08073000461080490ad615a401c404b86e633ba023c0011842159c1c98391072a0e2467b8cf11a0e33bc0a280db087e050c4ae8ca1199a07ec64440198f8e1d740008c210032301422e844525650066025803b0f9600640238d0280331f2c3af80011842122c00c404780023084024856b0ad2060c621803997c2039c048401980023084030833f199a045c1668ce6800301845d4856b0ad215940008ceb003200e46818047180a03a4a108487009a33bc9d084b1095233dc1c9835b0f9e1e1c3c187f3098a14ec678839f282e2d5c14e833103f2092a026c047180a5084243800119d6159c2b292d70faa1e1c46b404780320604621800119d600ec2b5856901ca2f8402380950e461f2c14b806719ed00e60c28019800233ac01d856b0ad2319c0268c050032340c0c38be11886011c060809501ca059c391926c8033006401c853918ce14fc29e8cf119ee0eac80b40198072319c0008ceb0ad2159c2b28487023601a4681853d19ee4e8400c4069809a3014633800119d601842b28187095a310c67780e502ce040a026c00119d615a42b385652842121c0268d03093a12b467b8cef0726531a026c03918ce14f4025ccf7008311b467e40398072010460240398096310c0c38be1000233ac01c8cf70726319c03081290f0e1dc495c80430171012e0008ceb007233dc1c98c670082301409493790ef501060008ceb007233dc1c980610ace5084243804119de50bc0514041a842319c02080cd019e32e4678839f02410106a1084a90962121c0008ceb007233dc1c98c6700c22ea42b58565063e0a7435d8331054e32241578ccd040a1ddc0cf4039827600e4a778c4318ce50846028167023a03840008ceb008233bc1d084d707ba33f2020c0610aca040a01cc00119d615a42b38565090e128400cccef0712531a000c0191972000467880d100c200e40208181030e319c5f08ce70316095c2db880e808300e467b80191972000467880d100c2310c0208d03030a319c5f08ce70a8216dc4a8404198860004678803919ee0e5c00c8cb901a201845d4853b008233bc1ce83490096339c5f08257101e) (ReplayFast.packedGroup 6 0x2540c08185034e0d040d181a5004e02c4565402781fe4564013800508fe50b427e898b1bb64d0404b825703ee27d48ff8a76804f001c9a0924e802b06141a081a3034a00540388acb03ce083c01380c38236192c24b8267094212c411b814e804f06049088095030a069c1a081a3023a001c01380f529f20b8c00280c915864d9427e4015868206049088095030a069c0d180890c920cfc061800508fe50b4082801509fa047407a9364802b022400a8d2c820b507c69088d501a30ba44da40c9a6ce2612061c089000e38fc00ac64501921b3c1bd92d3002a04142594095867e0252058d3092a9e133c2259658812b04dc002833903460254003401181860044186879f05a902561a080b10672060409b8185034e04ac171800504f20984181809501a23e2c7d18f931c5e39341048a73061a280a068c005060609e404a848704c205bc09780bb1142043c09c816101a22c9a0b0c16f053a136c8f58b330d8e077c834905f1cda329c776820901864dc422583310e961d3c14490330efe1f041438241038e245c18d40d18c6e47d4361886b104a47ac59981df1cce165c776836f071e11dc068413995be2b842888ae6821f00141818261025e05441868a15170a47d4361886f021e077c8f58b7a825f29cc0a88a82812b09847d48e89217e424c838809504aa0824ab48a730c9a05448f588ad14ca280c547963682570d0405882610672060409b80050606069c36693cd0d9e04ac01481cd29f204e40b381fd02c204bc38d85cb07ee3eec21790e8825f1c84040864d1f52308c744412b867204dc00284b10946060435d812f02564b549c0927c825f0ce409b80050d32465c258811b0302061423b812f0e864a442764167a1263e4c0b88dd882c304e471782551aaa05c474441399f1641c40b88dce825f12c4366818505de4c2c19c81a702da1c82068cf8b20be39b483e907b018605aa058c137000a0ce409c80b1220e4f32058c139067204dc0028181030a069c0d2844b02860b0434f8293025e1284058846d057d02c6002812b0162493ca0a86412dfa17ac2aa872081634cb405a80b101a104be0c28139067204dc002844b02860b04149869f068259d40fb9431025e053a0a1c20f01fe45ec27780152cb104e609b80050672068c0034137867206040c28341067e04dc09c8143284213cc0b04143a3ae114c0b086050bf20f2413380ff2799001e003835c8273069c09c81a50682061419c90a30286381c05b80392229058623f942d283e019a0a1d0e7048a260209cc2e302720baa09bc1a705d606141a08261131602ec1718137027327c428889d6826f06048ac412f8c96028a095cfb71c0a05c4872412987ea50c419741238826254c29f853b1db9040e32c866104c9023e0e7808f00e1035638a810305224c5c32e866902460cfc8d082c1047603541a580ff0da20dfc2d34123a81a1c54012871f0206000c33286690e360a4417082df0862468498e94190a16058400c84d3058d048600c803282330b8416f80708207040c8d0411781d6221410c9196820706f498e8025020606040c181e8822735546e58d5682172d0c73a82531cfd040e11d8239020a18140de93630216022c2e0810280330064999410b85c2042c49c4103885a01c2080c605047608e425240db84420bda02fc213041e0b02012c2910d761b848d081bd0c0a036c0a08471004a017c1d584d729ce153c62240db87560a4435d9197058e051c10c8071068a036c26b9275023d03ce10e8c3481db0504001409380660474153809281cf0ecc20a95eb0905003e0078445205103967178f9281c32e5482282a52185036610d82dc8157437485e8f7321161d1475640a984921c8203dc0ed05f900f60028341050601ec19b871f0e2a004c05480ab0006112c01e833d05021aec08583c125aa022cad1913306d23c5425984c12ad64f32055d15f000502a638a80a90e36038c0a640a986821c7c009807b066e00f433786670cbe0cf414082831f02449405581411e2a022c34382e7011e277c0a09193098249341b6407b850201ec38d80a9066e0cf438f866b0a1648d44a480048153036403d834101c20d0406b93f5000a1b7c0ac80a881c71344267808a81530cdc19e80a881c30cdc1e840d9aa7e036203dc07b01b30d0406b818e80f70d04a9f846d003a038436d86df0a16001423b810b00f6273a054c27f068202a432f80d881c303ac13f8337067a197c335866705ce001406c829123420b040f588da81b30b9c0db81c304c9035e1f4801281ab06bcb528033097203ac181405180a240443db9014814f029c1a140d1ad1e1c82067c2a9082a270201cc03901230b8c4f84039935626040678091131647d443588670ff61cac97689e5246a16b401c8841091d024627f89d70a0a0bac04880cf0d8626d411a86e10a220b6498b82a9025e11fa067c50913dd024628489ef0a12024403280cd86520a3436185dc8123141417582e509fe14244d3851112ea024410a935b018221544e691370197115c91889a881831b041b040bf870603ccaa440bba10a428c12a8e98817311641a740af845a2cf2048c08d012102ae3338316811f1adc04740a385ce0b0a04dc5110869026626881d681070eec9e740078d3e001a00ac0830029025e29981ca812704141a74091934226b41878974811f))) (q (q (ReplayFast.packedGroup 6 0x8c54c40e180462e9a067c023153903260118324818f008c28540bfa252139c0c540bb875a041a05bc0230a16133400e40b58266049c71d40b1827a03b2056c023271102ae0708ee88147197c33382e680df008c1719388807700340c74021804200ec29e806e813714cc1de409782760c0202fc05f01c90226194956522a62042043d5d707e10206124915e80ff057400d406d87160a6a033c10b0175018e171805380461c82026c0e908765082020c0230072142a01dc0531fd5009e0bc8db2804b190c1e1832f12ae028c1bf83d88047598c01d8027004600940a4403b804a3df2013c713004a27c40118025004e275c38d82a90e3a0bac28896d110ce45440128ffd129d009e38d82a90c5e1c74175860f082a009c288896501ce0ecc4b6890d100a1f9401d8395259e120c1ea84df0a864d7c3fd8681018e04c4b3e8839041608fc45884c6804f275c012c71d05d6009c020804d2cc6008c0128b4501362c5a012d663009a009c38d82a90e3a0bac03380250a22298a012c71b05521c74175804d2cc61054020844508fe0c8c01280631479019e17591cd0e0a5b4a031c0a5061a37c49c290e0809b018c222847f004e0104423804d0e26018c222847f0e3a1c6c1548323004e211c5c4806722be1bcc1db406780ce2c741948af880cf0ddc17584150c5e144c12c8347032a12fc280800280c7008c020871b0552009c38e82eb00c61444026841514c64854902867d10b2285a031c0272db20092026c42b162d01062228f8708fd009e222847f1f0e1c4c25d8b3b088a11fc191802702960544026402780821c4c5aa84bb1676111423f83230e360aa458980271536294c05a830d00c501364ce8b8480831c4c5aa8041170a12ec59d804d02c6294a026c71316aa12ec59d871b055218c43168a9b1742115c52980fb16d901063898b5509762cec222847f064655e4529830d014a14046fc40278bd2294a012c0231645005629982e3034e0ce400a928b1dc1005600880bf05c6005423f8005067e0ce40d3802700822264a0c80250a1607dc02689aa8083262c17583d7138201044f7871b019e0aa43078067107a44dc28789f080cf0aa4318865704de2602020c6ad249621544849137137247d44d04027802202fc23f833f0672069c1a081a5254e04a46969625011240dc13a81932a665ab4326871b00ce142c0e0849e804b4fa4011401585c6009419c846f0046009438d82a900820ce401293dd08961c6c14e833f090e00440d383410346069405b853315ae009c15f919700da1a640389533028607e410d801505d6285c83584151459005600a830d162e029430a8d771c0237a44908d8a802b005402b90fd014a2bac576851115e5009e19c8025032a069c9ee80410a662b5c0d280b701fa009c03f8b55004a1c6c1ac841514a60a7419f8339090e00441a08195014a00541868b272ba21f9c3b6817b0296064a00acdf11b0e379400a8dd680ff28845238b4b165a2c1c0bd828d061a08ac2be4027834e0bac0d28341034e004419c833f004a1c6c02093dd016e01fc2998ad7053a009c05f80810aaa50c4927804d1601020620a8ad727ba112c23684b7096a4f3412e917b20d62c02013c44b090e14440138a6308da48149189655161501fe9ee853315ae1aec14e8487145a2d141758511004e2b0c379846d08ee02fcaa4837922f656242e591c10155010619c802527ba0cfc00881a70346069415d807f016e14cc4c0871b05520bac9ee80cf0576112c36d834100821554590808129960a24198825d1dae2902040c98105524f34367919b288e172c4ed83d7131609bc852404185760bac9ee844b053a11b423b84b7096a59549e686b104ba07cca23919b015a41ac6138d0d06264354893887b04e22492012c5330672020404a81a70e420cfc00883410346069404b93cd011e547434c919701d61b3c26086bb0c7a021c309807501f2118c20680250081025e22580950102069c390833f067200441a081a3034a0b242c180bf2516142c02080f7022d010631e84c102ca01d46e4809d081a493c0208308812b00440c94081a2b60204277801103a10206008845302ba1b7c04084bd06fa006a040c339067e05640ae8699279a465c0e48033081e11dc4a640279ee2445486c90bb002b0b3409286f480230ce40138341002a098404a818100220b8c04b83d680230d0400a8261012a0604002830300221c4c5c4401185c6069c0c0800506060d0400a8261004e0254533833f0022061439080b101024a2c8ad850b14de41d416590c2816300141818261015e10cc1c540118682005404a8181030a069c19c833f021609844c5800506060b8c0858a731316004456b80b08023042c0088329150a05447c682cb1f4d004653281510022394a058c10b0e42020432690771d1e3ec420b909a80bf38bc7c4825b1c9100467c68f9d1f6207f40084027834604740138005068200541308095067222d417183d6804f068c19c833f000d005619c8181030a005407f802700be190498481f7249e2dcc23f942d0e26070446a405f804e005404a8181030a069c1a081a3034a02c40fb81ef01920f5c002805f0d3e03fc4fa8ac302da1c8431c806a81930bfc45a85fb0476302408e40b181fe47fc5b9900c804f00540c281a3034a0b8c01391e10b3e10fc2044027802a) (ReplayFast.packedGroup 6 0xb0446e8ac30a7a00846d28242804759c4046812b01f6030a001c2e300060074154809b1301000e00e80531132000c1a081bd0bb202dc2279419067a1334290894d06920d8c8cf84b3096a55ac160803e800706f401592a9003a000c011803906be0fcc2ae80528047000c0de844f0056226445a9419003a00f44c5827d04f6484495e8691249a014c011849b09aa44fa01ec01d04a2260400082a8800706f42278899116a506419e801d0682000c124803d1a7601a41b1956b009101a6231847d05920432024c049279a0d2a024c47f021a02aa01ec1bd116a506401e40038082000a01ec44f003a0a3c325807506fe1044205834f0106148c721401d866e00741a0853313920304045401d807a0d04043871500d2012400e871f0005007601e8341003a025a024c06900ee012401e80872832555c23f83ed00f602ac04bc15f008101ee140950480d301dc01e808705fa01ec8da803900d101ee01e808705fa1a64348807700925064aab86e108fe0a041a0950507da025c0c680ab0a5a0102034c03d010e506417e829905fe08ec02482db00ee0d048da8069003a010400580ef13bd01de01e808700ee03ac03d4077807a0124043871f0e2a043405888990081012601e8281067a19ac3338049010e1b84a0c830312720a4405180eb02420b02024c0490cce19ac19e82810dc2506418181991272028c07581212799012613f803d13161c7c17580e30cd6197c38a866f067a0a0413689b5020204548cb824f1e56041c03286990b4a0124066807713d1045613f803d1316038c1a08477221e0cac4f84101936a1aec96a80392b4627041eb806521bd03ee057830f13e903e600a808681ef1fa420c40f58032021c2b0919906720e841d381bd116a506401584ec803300642b0833f028a001435d80f5233247c482183670672252207ac1a5000a00642b0833f233247c41d380f5018e14b41e240f58e7e0752068c101234102f6911818324ed008605e8fe9055e1aec63180210e12119411440bd9fd236a47ef82b91f8a091c029802100262602010cda91fbe0ae47e28247142e0abc35d813f01a203ac236801d08ee03d405e802101ee15d43348641004503de2c58fe281eb1aec7f08c632832478c8d093510c0a02747e8809305a23cea068cfdf1fc2178c7bb931d01a103a6187931881cf3d8486282cd21cd030621496b2810f021c4e64089982a002c80f408781d202244c0808701ee030407c95d70001030604380f7011202441e5851b01cd021e0448091130226d418780870a36275428a80c0810f02444da8b8b011218bc739800901ea021c4d140f58112024431782e32dda146c4d840e98e3e02264c089b500ca26d417582e313e2144c04489aa81cf03e444d80fa81c310840f84079824e13d2003c64d00c61c5c0008981020a18344fd8a53000e044403c8a24800f00045298539130227ec002811701520c741fc8a171496493c8f9400180023bcc070800105c61934003833d0046428408a89f081c30004171809b060a00041718611063a27c44c589ab020e076423f862f1191001e326800105c6014c29c81a701c2506428e83431a7628ec4c5810713ae039c435886910ce1e743fd87ef0e56455423f89f1044e225444889ab0c2218bc0ec832d1e22097c41795cf0cae03140ee89e707320fe407f80070a2a06fc02e40e7adbe27c2070c00105c6026e4f889ab020e3b044da40618c9a008a000c13305c6184432680050d76026c1378a9b01ca29ac3178319278e39cc42e8a730dc20c749fa829125ce00040298a83044a17ec30282490a72069c41c84e500c2108453c409b800a0b8c308864d01ce038454d80e514d618bc9e38e7300a6217453985390ff60c0ca0c92e7116a045c32b815b0bf6104c04d40e7800a0b8c326831d1712014c12489fc81c30b8c09980e10c9a014c12480e717124392073c005052250648ed85e481c3001418c811101ce03849fa8303065a47d497380f5029621ac2fd879d0262573c07486cf22da03fa099c2e30c9a005c02941318c221e7421b95cf01d103fe4e682e301fe2db40988b1d0622033457c4131800a03fc09888670e564d7451a413196da5b5498b8a7a82134794395867681b34a3c96340c3865a29ca012c52d004901ae56780c2803306942b082e329ce00642308341027a135c236904300a60fec17584bf032a231ca8c89c50a8a203489b89f10dfe18ac31b93112862262a00cc46d29ce158400286bb08e200641f9806b01b257341f9917f005247c40e9406b867200642b0847107e6568419f800505821a7c03581328033118400c846d2989006609b94e7067204c429c801103260014084813d08c2130409c833f05924b9c0b493cd0be647c482180188273001419c80111f02064c2608109113e059404e8409166a0554b624137867204c429c805b0267114402941318ac20baa097c2110f4e0982054c4fb0a0a14e408b81a7016d008e01180a8811b008c046412b804653a2094c02303b501960118064824f008c832411180460442092c023038104760118b528237008c309411780460532057c023015d02f601180bc821f008c57d410b80462a4a083c02313dd04160118a5081ff008c5b540fb8046276207cc023138503de01189ec81eb008c5c140ed80462c52074c023173d039e0118b1081cb)) (q (ReplayFast.packedGroup 6 0x2e03d800780de069c0378017031e01bc38b8539022e01640378039099a147c02a818103e250b409a800b0d3e001c01a8426800f180c19b8267000d00d607985c0801701640378039099a147c02a818103e20924a1686bb25aa0204075800b1d360f8c03b82f2801701bc01c84cd0a3e01540c081f1049250b435d92d5010200d4005944b233e227c01e92e6806b01bc01c851f00aa50b40c084cd03e2092435d92d500b20204075836300ee059401a815300b900d601c8035239501760378039099a147c02a818103e20924a1686bb25aa0e9409a80a7000d01660378039099a147c02a818103e20924a1686bb25aa0e9409a80810bd617dc2fd805925ce227ca25805d00c60184201919f27fd018e15e81cf01ba0d0a030c58901de04bc003405d8d760ae416f86fd01f5016602a806f099a147c0c080e080ab01bc0d381b8807301bc0d3806f0a36005c01c807d1592015201cc06f04923b8c01c806f0a3609242d996b1113e3b8c00b83372526011404e937300de1c5c5c4405580de005c0c740498aa615e2015c0ed0a26043a00fca730622033c411810a801f018c01584ff00f200ac17584ff05c613ac236846b08d2003c13480b3015a45348f8826927ea057436f841310360124705801e8093051c3438154803f0104000873d082600746b48d75053a040c06d824f184e01241aa853f003e0f3c79c92ee803f0a741c3801f07224b1c7a08ed912423fca007c02b27ea010427f846908d600040ae846d09d213ac17582e30dbe104c2648061003a019419a95790012537c14e873d0206036c0fa800f009247248ef40499c16104c6b48d75009214fc6f182a100b201541c894328093104c044805d1e7252ea004c4a309420124004400f890e0d5429f8ff1001e3f744fa84a305ea3f1a032d3f5008205742098065129a12e2032c01d0082133c692811880c7005407a402b85c60004015852701e900ae05680d680131b7c274807e800700e4004830300050026032802b02b6000403e800900260642004c001000a4b9c3028291283200248ed86bb116a018c03286e1003a0d0c1f5806d05c205d4049808308ee228203ec02b00dd019619f802b05c6000400280ad00d100ae01c802b0a720b8c37081bd0002001408b829125ce00f400286bb0a72045c26680a9247e2d9a01ec001000a1aec153874280730c74001402b802e0002004d31700070014000c107005603fc015808700020074048800305d600e4004807c807300e4000801d0056021c04886fb0d56022c4f28075016e0d2a01cc8670e564cac4c0402b812200e44da802b00ca0332015c02b0072000c1758091007a144406580910a2226d44338065021100f604889b5007a260201cc02b0122076400182eb0a2200e423f93170606262c0a586370dc900e605c802b01220764356800305d62404288914709ba000400e8039001318dc004402b80564fa44eb402b812201044da89d7130200ac01e4009a54e262a001c1ed00030b8c001808701aa4c5c0008980800727c4001814913e2000c4da862f020e00244c04003815a03542908015099a07c418e800302a60d0a06ac0d508fe041c4a08855226e05ac4c5816d23ea285c0b5800082db05ac1718001130905ae020879b00064a9a06ac47f020e02e618a8980816f03543684047808e4b6a038c0b9016e01c20b4c22300e1059e1e18264801f3b4c0078f3c82c74ba419d41259ec641fc749909d0e8a431a07cc0eb1dc503a606384e90dbe08a2064c3e7018d01ae0f68012808303240928005136a11fc145800300820bac08386ad130203a40a5966880830b8c0028107000a26d4035847f195e1ab40b1828b0a7203e44d38511008243e207cc9b5010e114c9b2814b01d22602035c47f02c600144d780f90d5a26d404382d31316115c696806b0321058e0028533010d037606e807080d301a4154407b80f60aa203ac0750551040e08182a881af035c154416184d60aa2023c0470551057e90982a880b7016c154401d803a0aa20aad6f5055105461ef82a88237046c154401380260aa20a7c41d0551053613182a8828b09341544143997e0aa209fd681055104ee46382a882731884154413789a60aa2099c2f1055104c692082a882570c241544127a2ca0aa2090c431055100fe01f82a8823f4c0c1544115a4d60aa2086d2eb0551040681e82a881f719348a440ef8c9a22f2071d5170551036eb1082a881ab57fc15440c3ab760aa2060c2d9055102ee94582a88173171415440b78b860aa2058c669055102ae33282a881471974154409b8c7e0aa204cc63d0551025e31182a8811f108c154408d8e2a0aa2045c6ad08fd018e04580630e2a2a6a045c98b000a039403188470606052c38f89fb15060bac9ae8511241901a618e829125ce007403a862101b650641008343058204f40d2808f03a5018e223898b0116005418e941906064b9c04e8063002e06f422a86bb0522047c2fd88b523b62fbc1718099099a02a40f88e9b270601a49c280bb08f60c2a045c98b05c6045c29c806280f30f0c03c404b8482012a041ce290c2d01ee00b81a8804b1b7c0124077908e05a203ac31d01a9014e227808280930f1c05c403f8d3e0c1a01ec30f042900e628893130212215443392070a061bfa015c6bb002a14a436f819107ea255c14982a68043) (q (ReplayFast.packedGroup 6 0x3e004800b000e5ab419f80688013001c046800f002a01040038017001a004400d86df002600242078293066a007c16281af0031007e8af87328013004400983ab0011004e00580150022003400f8007002a0044006801d002604ec93881548027001c00d8015001a004c00e8021081e013c5c48007023d008600883af0013002c00a801b0082003400b8191202e11a4004401b801e0cd4007802100820054006801b1f02002cb58889f0022001c00e84cf09a2008c14a8c6d05620c9c0c8809f013a4e84081813101be04540fb8168804700840088041002a003400d8f81006e064200dc00b0022005c00395970266003c0059597000e007419a801b01e2059404f809d0256338c5fa8d15179a11d466440218022002c00a800d003f45340c8401180160044b58889f002a00340038045013e05440058015001a0044b58889f008a027404f80170026001c095801f008634f200fc0070069004600a800d0022064200cc0a30156059a008c041001e008400c801f0556004200fc00f1e5e010200cc00b000e007400c94310262057401293388023001c00f801501620084005801d0032047c1d8809b008200340088699004653bc04281b506fe168a011c007003a006408f83f48033002c00c84eb0042007c0208015001a00440ae81590dbe001c011873d0255008eb1683bf26110066010800b002a007cacb800d0026001c00e92931dde103c85a8257023e0062010c00b002a007c020800d0022056436f800f000e007435d82b3057a508493b83bf054e028c0588021029a070c1e380468043047c8db8477081d007e00a8007001a050a00dc015001a0642008c0110027005c17540118082001c00e801504c2004c1498011032200640338007003a003c005959702260104058833504c2057436f83050d76052c45084eb02561cf4b5280fd284211dc27f82a7151200ec506885510be45cc3b5803902fa02940cb853d13ea444c74a9081213e43fc2204019803e0392009c007081e002c00884eb02ba1b7c11e812a8023001c0a1400f80160064abc8019000e0054020801d0d76002c1a181ed011a0bac009802b001e3b0c00881910262008c99b8d0100990046003801d002a0d0c0058041003207b4175802b001e3b0c41580eb0022023400986bb018e13a4275846d08ee03a436f815d02560084249805113ea057c2d09422801f001c009800b1dc62ae406384eb0dbe04ac024800f0a7614fc0918027017d0046003801d0056005402081ed00260bac046800b006200a401696b10dbe00445828ee320b613ac0af812b13ea02bc0248319001e062a008c00b2d621b7c020802900620054003801d03da004c175834305c2006435d882b089a006c01784f10be217e4008812708e2038c05891248023001c009844d0016549c93a8010805f00ac003801500165ac436f81ed05d613ac236812b022202fa015c015000e0074046804103da004c17583430b82002c04e802b00620a4cb588233036606bc25784e308da00844fa813700a100ae005809d000e007400a808d003201040f6801306860b842e086bb005600bc44f9577032231140198b05079a00f41a88469025a0d8c1df919f02c244ac16380af088606eca8f8a8a807b002c35d8009025100ce005809d0c0a180c7618477012500ae00583b10066031c07c4019800e005400581ed00260064260889f00560274022402b800e0054020801d03da004c2e0834305c204847c080c08033001c00a81ed002649da00ac00b000e060c05d81110016060c003808d034e0054175962703020cfc00c8a0d00760ce46fd8de51be2361c166802a8077047405281048033010419f800b032a052c42a885f22e61dac0be817f01fa0ce48cb8287003202949788b1680330654005814b0306001c04681a7002a010442f876b02fa03f419f8339057e060450b805701ce083c00c89d280732c5c005814b007227d451496e714c100e6005814b0cb64c3450b401989de001c19c833f002a03d4005815d02b2068c00e86df0082536400c83a501460e7ca9391b709d606dc0954019800e050c0c1800a8023001c23681410e66410c09d9264801b001c035400b80720ce400580950031002e003800b000a0064008801d001a4c9402d8097014204c419f803f232d00460058005001a0064003801126ad0066003800b1d920f4406b814480230cfc8cb869f0181003600c803b001a00e40088007007a030c02d403d803200ec006800700b6002c00c803b000a003401c833f232e1a9415f80110a5a001c00e8133021a14ac4754019834e00e2008c0d325d1002e00582490016001c00891590235004600c803d034a004481b403d801600640c6942122b6031c003811b013225640b1401f803e29ca01ac0bb018d007e54d86c514d50066005800701ae0064005852d000e046a00cc007003202f403d4019827a034c00a8005060600641a08007029e002c1778185018e03241e58035027e043419c833f06de16b40388c4b12ba2e240038125069a129c00f839700be00f47368e831cf239a40f080b5009500f606280f68017002c01c813d068200ec00a80d3000e026419c805b011e04041dc810d0cfe04fc03895008077025401cc017000e004c0c74035800e0232005c0070186002c00b803b1e29005e00381ec8017005400594210325) (ReplayFast.packedGroup 2 0x2001400482910d76003c370800b000e00741718003063a01d4006815b02ae01dca0c834325ce01cc302801100260a9c0c840138012003c003831d0016055c03b8075003a4b9c09c834305c203440298d2508cd00460078017022e0364028400f801e0024002833f0401)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32683 : (runProg 6 (evenMask 217) (s32683,get4 s32683 0) p32683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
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
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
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
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h46 h60 h64 h71 h78 h79 h86 h91 h95 h96 h103 h106 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32683 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,Z7447,(R u1 Z4 1)⟩,⟨(R u4 Z980 4),(R Z5076 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2008 103),Z6118,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2749 117),(R Z6850 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4016 u78 78),(R Z7600 u95 95),(R u68 Z169 68)⟩,⟨(R u96 Z1226 96),Z5285,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2186 106),Z6342,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2926 57),(R Z6980 u71 71),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z461,Z4400,(R Z7770 u95 95),Z461⟩,⟨Z1498,(R (R (R Z5485 u60 60) u91 91) u124 124),Z1498,Z1498⟩,⟨(R u106 Z2380 106),(R Z6556 u46 46),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3233 u64 64),Z7122,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z732 79),(R (R (R (R Z4765 u60 60) u78 78) u86 86) u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1805,Z5834,Z1805,Z1805⟩,⟨Z2600,Z6748,Z2600,Z2600⟩,⟨Z3493,Z7302,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3786,(R Z7470 u46 46),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R Z5108 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2058 103),Z6193,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2781 117),(R Z6878 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z225 u71 71),(R Z4126 u86 86),(R (R Z7656 u46 46) u95 95),(R Z225 u71 71)⟩,⟨Z1300,(R Z5319 u91 91),Z1300,Z1300⟩,⟨Z2224,Z6409,Z2224,Z2224⟩,⟨(R u121 Z2942 121),(R (R Z7023 u46 46) u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4504 u60 60) u124 124),(R Z7819 u46 46),(R u4 Z548 4)⟩,⟨Z1533,Z5559,Z1533,Z1533⟩,⟨(R u79 Z2434 79),(R Z6614 u46 46),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u128 (R Z3311 u124 124) 128),(R Z7143 u95 95),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4799 u78 78) u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1853 68),(R (R Z5867 u60 60) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2659,(R Z6775 u46 46),Z2659,Z2659⟩,⟨Z3546,Z7343,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3828,Z7510,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1087,(R Z5171 u86 86),Z1087,Z1087⟩,⟨(R u57 Z2095 57),Z6250,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2843 117),(R (R Z6913 u46 46) u71 71),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4224,Z7691,(R u4 Z339 4)⟩,⟨Z1336,Z5390,Z1336,Z1336⟩,⟨Z2247,Z6472,Z2247,Z2247⟩,⟨(R u57 Z3011 57),Z7058,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4662 u60 60) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5679,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2472,Z6682,Z2472,Z2472⟩,⟨Z3376,Z7194,Z3376,Z3376⟩⟩,⟨⟨Z885,(R (R (R Z4846 u60 60) u78 78) u124 124),Z885,Z885⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5998,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2696,Z6798,Z2696,Z2696⟩,⟨Z3603,(R Z7388 u46 46),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3879,(R Z7574 u46 46),(R u4 Z152 4)⟩,⟨(R (R Z1176 u71 71) u95 95),(R Z5210 u91 91),(R (R Z1176 u71 71) u95 95),(R (R Z1176 u71 71) u95 95)⟩,⟨(R u106 Z2166 106),Z6302,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u128 Z2896 128),(R Z6941 u71 71),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z387,(R (R Z4301 u60 60) u124 124),(R Z7735 u95 95),Z387⟩,⟨(R u96 Z1432 96),(R Z5424 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2318 u46 46),(R Z6518 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7079,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z644,Z4716,Z644,Z644⟩,⟨Z1744,(R (R Z5804 u60 60) u124 124),Z1744,Z1744⟩,⟨(R u128 Z2499 128),(R Z6726 u71 71),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3424,Z7254,Z3424,Z3424⟩⟩,⟨⟨Z938,(R Z4887 u78 78),Z938,Z938⟩,⟨Z1961,(R Z6061 u71 71),Z1961,Z1961⟩,⟨(R u53 Z2729 53),(R Z6825 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3672,(R Z7425 u95 95),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3753,Z7451,(R u1 Z9 1)⟩,⟨(R u4 Z987 4),(R Z5084 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 (R Z2025 u71 71) 103),(R Z6134 u95 95),(R u103 (R Z2025 u71 71) 103),(R u103 (R Z2025 u71 71) 103)⟩,⟨Z2753,(R Z6854 u95 95),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z173 68),(R Z4028 u78 78),(R Z7623 u46 46),(R u68 Z173 68)⟩,⟨(R u57 Z1239 57),Z5297,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,Z6361,Z2194,Z2194⟩,⟨(R u121 Z2930 121),(R (R Z6992 u71 71) u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4410 u60 60) u124 124),(R (R Z7783 u46 46) u95 95),(R u106 Z476 106)⟩,⟨Z1506,(R (R (R Z5496 u60 60) u91 91) u124 124),Z1506,Z1506⟩,⟨(R u106 Z2391 106),Z6562,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u128 Z3243 128),(R Z7128 u95 95),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R (R u79 (R Z752 u71 71) 79) u95 95),(R Z4780 u78 78),(R (R u79 (R Z752 u71 71) 79) u95 95),(R (R u79 (R Z752 u71 71) 79) u95 95)⟩,⟨(R u4 Z1822 4),Z5842,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2608,(R Z6755 u95 95),Z2608,Z2608⟩,⟨Z3500,Z7320,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,Z7477,(R u65 Z29 65)⟩,⟨(R u53 Z1030 53),(R Z5114 u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u103 Z2062 103),Z6206,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2787 117),(R Z6888 u71 71),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z250,(R Z4142 u86 86),Z7665,Z250⟩,⟨Z1313,Z5333,Z1313,Z1313⟩,⟨Z2230,Z6418,Z2230,Z2230⟩,⟨Z2946,(R (R Z7031 u46 46) u71 71),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4612 u60 60) u124 124),(R Z7837 u46 46),(R u4 Z557 4)⟩,⟨Z1566,(R (R Z5569 u60 60) u124 124),Z1566,Z1566⟩,⟨(R u79 Z2440 79),Z6634,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3323,(R Z7163 u46 46),Z3323,Z3323⟩⟩,⟨⟨Z811,(R (R Z4808 u78 78) u91 91),Z811,Z811⟩,⟨(R u68 Z1860 68),Z5914,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2663,Z6781,Z2663,Z2663⟩,⟨Z3566,(R Z7353 u95 95),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3833,(R Z7522 u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,(R (R (R Z5180 u60 60) u86 86) u124 124),Z1098,Z1098⟩,⟨(R u57 Z2102 57),Z6262,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2847 117),(R Z6920 u71 71),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4241 u60 60) u124 124),(R Z7700 u95 95),(R u4 Z346 4)⟩,⟨Z1340,Z5396,Z1340,Z1340⟩,⟨(R Z2267 u60 60),(R Z6480 u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3015 57),(R Z7064 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z595,Z4672,Z595,Z595⟩,⟨(R u65 Z1689 65),(R (R Z5690 u60 60) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2481,Z6702,Z2481,Z2481⟩,⟨Z3384,Z7217,Z3384,Z3384⟩⟩,⟨⟨Z892,(R Z4870 u78 78),Z892,Z892⟩,⟨(R u117 Z1917 117),(R Z6013 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2705,Z6803,Z2705,Z2705⟩,⟨Z3620,Z7401,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3883,(R Z7579 u95 95),(R u4 Z156 4)⟩,⟨(R (R Z1180 u71 71) u95 95),(R Z5216 u91 91),(R (R Z1180 u71 71) u95 95),(R (R Z1180 u71 71) u95 95)⟩,⟨(R u106 Z2173 106),Z6310,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u128 Z2902 128),(R (R Z6950 u71 71) u95 95),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4316 u91 91),(R Z7739 u95 95),(R u65 Z415 65)⟩,⟨Z1450,(R Z5445 u91 91),Z1450,Z1450⟩,⟨Z2328,(R Z6534 u95 95),Z2328,Z2328⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7091 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z654,(R (R Z4724 u60 60) u124 124),Z654,Z654⟩,⟨(R u106 Z1752 106),Z5813,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6734,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3443,Z7267,Z3443,Z3443⟩⟩,⟨⟨Z947,(R Z4897 u78 78),Z947,Z947⟩,⟨Z1966,(R Z6074 u71 71),Z1966,Z1966⟩,⟨(R u53 Z2736 53),Z6833,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3689,(R Z7430 u46 46),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3762,(R Z7456 u95 95),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),(R (R Z5088 u86 86) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 (R Z2029 u71 71) 103),Z6150,(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨(R u53 Z2757 53),Z6861,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4037 u60 60) u78 78) u124 124),Z7641,(R u1 Z180 1)⟩,⟨(R u121 Z1268 121),(R (R Z5304 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,Z6374,Z2212,Z2212⟩,⟨(R u121 Z2934 121),(R Z6999 u71 71),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4420,(R Z7788 u95 95),(R Z514 u15 15)⟩,⟨Z1510,(R (R (R Z5506 u60 60) u91 91) u124 124),Z1510,Z1510⟩,⟨Z2404,(R Z6584 u95 95),Z2404,Z2404⟩,⟨(R u128 Z3293 128),(R Z7133 u46 46),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R (R u79 (R Z756 u71 71) 79) u95 95),(R Z4787 u78 78),(R (R u79 (R Z756 u71 71) 79) u95 95),(R (R u79 (R Z756 u71 71) 79) u95 95)⟩,⟨(R u4 Z1831 4),(R (R Z5851 u60 60) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2623,Z6764,Z2623,Z2623⟩,⟨Z3527,Z7333,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3800,(R Z7484 u46 46),(R u65 Z33 65)⟩,⟨(R u53 Z1043 53),(R Z5157 u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2068,(R Z6220 u46 46),Z2068,Z2068⟩,⟨(R u53 Z2810 53),(R Z6896 u71 71),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R (R Z4179 u60 60) u86 86) u124 124),Z7675,(R (R Z275 u78 78) u86 86)⟩,⟨Z1319,Z5339,Z1319,Z1319⟩,⟨Z2235,(R Z6434 u46 46),Z2235,Z2235⟩,⟨(R u121 Z2977 121),Z7042,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4628,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1643 96),Z5576,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u103 Z2444 103),Z6654,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3351,Z7176,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z845 65),(R Z4818 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z5970,Z1871,Z1871⟩,⟨Z2669,Z6787,Z2669,Z2669⟩,⟨Z3585,Z7359,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3866,Z7528,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,(R (R (R Z5190 u60 60) u86 86) u124 124),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6274,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2878,(R (R Z6928 u46 46) u71 71),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z353 4),Z4249,Z7707,(R u4 Z353 4)⟩,⟨Z1358,(R (R Z5405 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u106 Z2272 106),(R Z6498 u95 95),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7070,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z609,(R (R Z4682 u60 60) u124 124),Z609,Z609⟩,⟨Z1712,(R (R Z5702 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u128 Z2486 128),(R Z6716 u71 71),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3390,Z7224,Z3390,Z3390⟩⟩,⟨⟨(R Z911 u86 86),(R Z4875 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1945 u46 46),Z6022,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2716 u124 124),Z6812,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3641,Z7411,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z3978 u78 78) u86 86),(R Z7588 u95 95),(R u68 Z161 68)⟩,⟨Z1198,Z5228,Z1198,Z1198⟩,⟨(R u106 Z2177 106),Z6318,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2908,(R Z6966 u71 71),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z424 65),(R Z4361 u91 91),(R Z7755 u46 46),(R u65 Z424 65)⟩,⟨Z1472,(R Z5452 u91 91),Z1472,Z1472⟩,⟨Z2342,Z6545,Z2342,Z2342⟩,⟨(R u128 Z3197 128),Z7107,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z660,Z4732,Z660,Z660⟩,⟨(R Z1787 u39 39),Z5817,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6738,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3470,(R Z7287 u46 46),Z3470,Z3470⟩⟩,⟨⟨Z966,(R (R (R Z4902 u60 60) u78 78) u124 124),Z966,Z966⟩,⟨Z1971,(R Z6084 u71 71),Z1971,Z1971⟩,⟨(R u117 Z2740 117),(R Z6839 u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3725,(R Z7435 u95 95),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,Z7462,(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R (R Z5100 u86 86) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2053 u39 39),Z6170,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2761 53),Z6869,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4041 u78 78),(R Z7648 u46 46),(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),(R (R Z5310 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6390,Z2220,Z2220⟩,⟨(R u121 Z2938 121),(R (R Z7006 u71 71) u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4498,Z7803,(R u79 Z526 79)⟩,⟨Z1520,Z5551,Z1520,Z1520⟩,⟨Z2428,(R Z6596 u95 95),Z2428,Z2428⟩,⟨(R u128 Z3304 128),(R Z7139 u95 95),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z773,(R Z4795 u78 78),Z773,Z773⟩,⟨(R u4 Z1837 4),(R (R Z5860 u60 60) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2644,Z6769,Z2644,Z2644⟩,⟨Z3538,Z7338,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3809,Z7502,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5164 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2073,Z6236,Z2073,Z2073⟩,⟨(R u117 Z2833 117),(R Z6904 u71 71),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4194 u91 91),Z7680,(R (R Z303 u15 15) u39 39)⟩,⟨Z1328,Z5383,Z1328,Z1328⟩,⟨Z2239,Z6453,Z2239,Z2239⟩,⟨(R u121 Z2981 121),Z7053,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4638 u60 60) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5584 u60 60) u124 124),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2454,Z6666,Z2454,Z2454⟩,⟨Z3357,Z7189,Z3357,Z3357⟩⟩,⟨⟨Z859,(R Z4825 u78 78),Z859,Z859⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5986,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2678,Z6791,Z2678,Z2678⟩,⟨Z3593,(R Z7367 u95 95),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3875,(R Z7562 u46 46),(R u4 Z145 4)⟩,⟨Z1138,Z5194,Z1138,Z1138⟩,⟨(R u121 Z2126 121),Z6286,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2890 128),(R Z6935 u71 71),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u68 Z377 68),Z4266,(R Z7727 u46 46),(R u68 Z377 68)⟩,⟨(R Z1418 u60 60),(R (R Z5415 u60 60) u124 124),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2295,Z6510,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7074,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4699 u60 60) u124 124),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1735,(R (R Z5793 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u128 Z2494 128),(R Z6720 u71 71),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3417,(R Z7244 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R Z916 u86 86),(R Z4881 u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z1950 u46 46),(R Z6046 u71 71),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2722 53),(R Z6820 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3649,Z7418,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3989 u78 78) u91 91),Z7595,(R u68 Z165 68)⟩,⟨(R Z1208 u32 32),(R (R Z5255 u60 60) u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2182 106),Z6330,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2918 57),(R (R Z6973 u71 71) u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4388,(R Z7763 u46 46),(R u65 Z431 65)⟩,⟨Z1490,(R (R (R Z5478 u60 60) u91 91) u124 124),Z1490,Z1490⟩,⟨Z2347,Z6550,Z2347,Z2347⟩,⟨Z3209,(R Z7114 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z669,(R (R Z4756 u78 78) u86 86),Z669,Z669⟩,⟨(R u103 Z1796 103),Z5827,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2581,Z6743,Z2581,Z2581⟩,⟨Z3475,Z7296,Z3475,Z3475⟩⟩,⟨⟨Z970,(R Z5065 u86 86),Z970,Z970⟩,⟨Z1975,Z6102,Z1975,Z1975⟩,⟨(R u117 Z2744 117),(R Z6844 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3730,(R Z7440 u46 46),Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,Z7448,(R u1 Z5 1)⟩,⟨(R u4 Z982 4),(R Z5079 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2009 103),Z6126,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2750 117),(R Z6851 u95 95),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4023 u78 78),(R (R Z7601 u46 46) u95 95),(R u68 Z170 68)⟩,⟨(R u96 Z1228 96),(R (R Z5289 u60 60) u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2187 106),Z6350,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2927 57),(R (R Z6983 u71 71) u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4406,(R Z7771 u95 95),(R Z462 u42 42)⟩,⟨(R Z1499 u95 95),(R Z5487 u91 91),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2382,Z6557,Z2382,Z2382⟩,⟨(R Z3234 u64 64),Z7123,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4766 u78 78) u86 86),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u103 Z1808 103),(R (R Z5835 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2601,Z6749,Z2601,Z2601⟩,⟨Z3495,(R Z7303 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3787,Z7472,(R u65 Z25 65)⟩,⟨Z1018,(R Z5111 u86 86),Z1018,Z1018⟩,⟨(R u103 Z2059 103),(R Z6198 u95 95),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2782 117),(R Z6879 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z228,(R (R Z4129 u86 86) u91 91),(R Z7657 u95 95),Z228⟩,⟨Z1302,(R (R (R Z5324 u60 60) u91 91) u124 124),Z1302,Z1302⟩,⟨Z2225,Z6410,Z2225,Z2225⟩,⟨(R u121 Z2943 121),(R Z7025 u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4512,(R Z7823 u46 46),(R u4 Z551 4)⟩,⟨(R u96 Z1539 96),(R (R Z5563 u60 60) u124 124),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u103 (R u79 Z2436 79) 103),Z6618,(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3317,Z7149,Z3317,Z3317⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4801 u78 78) u91 91),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u68 Z1854 68),(R (R Z5869 u60 60) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2660,Z6777,Z2660,Z2660⟩,⟨Z3547,(R Z7344 u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3829,(R Z7513 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,(R (R (R Z5175 u60 60) u86 86) u124 124),Z1088,Z1088⟩,⟨(R u57 Z2097 57),Z6253,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6914 u71 71),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4227,(R Z7693 u46 46),(R u4 Z340 4)⟩,⟨Z1337,Z5393,Z1337,Z1337⟩,⟨Z2249,Z6474,Z2249,Z2249⟩,⟨(R u57 Z3012 57),(R Z7059 u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4664 u60 60) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5680,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6690 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3378,Z7197,Z3378,Z3378⟩⟩,⟨⟨Z887,(R Z4847 u78 78),Z887,Z887⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6002,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2698,Z6800,Z2698,Z2698⟩,⟨Z3606,Z7398,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3880,Z7575,(R u4 Z153 4)⟩,⟨(R Z1177 u95 95),(R Z5213 u91 91),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2167 106),Z6304,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2897,(R (R Z6942 u46 46) u71 71),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4302 u60 60) u124 124),(R Z7736 u95 95),(R u1 Z389 1)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5428 u60 60) u91 91) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2319 u46 46),(R Z6520 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3158,Z7080,Z3158,Z3158⟩⟩,⟨⟨Z645,Z4720,Z645,Z645⟩,⟨(R u106 Z1746 106),Z5806,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2502,(R (R Z6727 u46 46) u71 71),Z2502,Z2502⟩,⟨Z3425,(R Z7259 u95 95),Z3425,Z3425⟩⟩,⟨⟨Z940,(R Z4888 u78 78),Z940,Z940⟩,⟨Z1962,(R Z6062 u71 71),Z1962,Z1962⟩,⟨(R u53 Z2731 53),Z6826,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3675,Z7426,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3756,(R Z7453 u95 95),(R u1 Z10 1)⟩,⟨(R u4 Z989 4),(R (R (R Z5085 u60 60) u86 86) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 (R Z2026 u71 71) 103),Z6138,(R u103 (R Z2026 u71 71) 103),(R u103 (R Z2026 u71 71) 103)⟩,⟨(R u53 Z2754 53),Z6857,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4031 u78 78),Z7630,(R u68 Z174 68)⟩,⟨(R u57 Z1242 57),(R (R Z5300 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z6362,Z2196,Z2196⟩,⟨(R u121 Z2931 121),(R Z6995 u71 71),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4411 u60 60) u124 124),(R Z7784 u95 95),(R u106 Z482 106)⟩,⟨Z1507,(R (R (R Z5500 u60 60) u91 91) u124 124),Z1507,Z1507⟩,⟨(R Z2398 u78 78),(R Z6570 u95 95),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u128 Z3245 128),Z7129,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u79 (R Z753 u71 71) 79),(R (R (R Z4781 u60 60) u78 78) u124 124),(R u79 (R Z753 u71 71) 79),(R u79 (R Z753 u71 71) 79)⟩,⟨(R u4 Z1825 4),(R (R Z5844 u60 60) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2610,Z6758,Z2610,Z2610⟩,⟨Z3501,(R Z7323 u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3795,(R Z7479 u46 46),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R Z5134 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2065 103),Z6210,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2806,(R Z6889 u71 71),Z2806,Z2806⟩⟩,⟨⟨Z251,(R Z4166 u86 86),Z7667,Z251⟩,⟨Z1315,Z5336,Z1315,Z1315⟩,⟨Z2232,Z6422,Z2232,Z2232⟩,⟨(R u57 Z2951 57),(R (R Z7032 u46 46) u71 71),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4616,(R Z7838 u46 46),(R u4 Z560 4)⟩,⟨Z1568,Z5570,Z1568,Z1568⟩,⟨(R u103 Z2441 103),(R Z6638 u46 46),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3331,Z7164,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1862 68),(R Z5954 u71 71),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2665,Z6782,Z2665,Z2665⟩,⟨Z3579,Z7356,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3837,Z7525,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1099,(R (R (R Z5184 u60 60) u86 86) u124 124),Z1099,Z1099⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6266,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6921 u71 71),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4242 u60 60) u124 124),(R (R Z7701 u46 46) u95 95),(R u4 Z347 4)⟩,⟨Z1346,(R (R Z5400 u60 60) u124 124),Z1346,Z1346⟩,⟨(R (R Z2268 u42 42) u60 60),Z6486,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u121 Z3036 121),Z7065,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z599,Z4676,Z599,Z599⟩,⟨(R u65 Z1692 65),Z5692,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 Z2483 128),(R Z6713 u71 71),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3385,Z7221,Z3385,Z3385⟩⟩,⟨⟨Z894,(R Z4872 u78 78),Z894,Z894⟩,⟨Z1924,(R Z6014 u46 46),Z1924,Z1924⟩,⟨(R Z2713 u124 124),Z6806,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3632,(R Z7402 u95 95),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3884,Z7582,(R u4 Z157 4)⟩,⟨(R (R Z1181 u71 71) u95 95),(R (R (R Z5219 u60 60) u91 91) u124 124),(R (R Z1181 u71 71) u95 95),(R (R Z1181 u71 71) u95 95)⟩,⟨(R u106 Z2174 106),Z6312,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u128 Z2903 128),(R Z6961 u71 71),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4346 u91 91),(R Z7744 u46 46),(R u65 Z418 65)⟩,⟨Z1469,(R Z5446 u91 91),Z1469,Z1469⟩,⟨Z2330,Z6537,Z2330,Z2330⟩,⟨(R (R Z3182 u46 46) u64 64),Z7095,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z655,(R (R Z4725 u60 60) u124 124),Z655,Z655⟩,⟨(R u106 Z1755 106),(R (R Z5814 u60 60) u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6735,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3456,(R Z7274 u46 46),Z3456,Z3456⟩⟩,⟨⟨Z950,(R (R (R Z4898 u60 60) u78 78) u124 124),Z950,Z950⟩,⟨Z1968,(R Z6078 u71 71),Z1968,Z1968⟩,⟨(R u117 Z2737 117),Z6834,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3691,Z7431,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R (R Z7457 u46 46) u95 95),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),(R (R Z5093 u86 86) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2030,(R Z6154 u46 46),Z2030,Z2030⟩,⟨(R u53 Z2758 53),Z6863,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z182 1),(R (R (R Z4038 u60 60) u78 78) u124 124),(R Z7643 u95 95),(R u1 Z182 1)⟩,⟨(R u121 Z1270 121),Z5305,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,Z6378,Z2216,Z2216⟩,⟨(R u121 Z2935 121),(R (R Z7003 u71 71) u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4478,(R Z7789 u95 95),(R Z515 u15 15)⟩,⟨Z1517,(R (R (R Z5507 u60 60) u91 91) u124 124),Z1517,Z1517⟩,⟨Z2407,(R (R Z6586 u46 46) u95 95),Z2407,Z2407⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7134,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R (R u79 (R Z757 u71 71) 79) u95 95),(R Z4792 u78 78),(R (R u79 (R Z757 u71 71) 79) u95 95),(R (R u79 (R Z757 u71 71) 79) u95 95)⟩,⟨(R u4 Z1833 4),(R (R Z5854 u60 60) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2634,Z6766,Z2634,Z2634⟩,⟨Z3528,(R Z7334 u95 95),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R Z7492 u95 95),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R Z5158 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2070,Z6222,Z2070,Z2070⟩,⟨(R u53 Z2817 53),(R (R Z6897 u46 46) u71 71),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z277 u86 86),(R (R (R Z4180 u60 60) u86 86) u124 124),Z7676,(R Z277 u86 86)⟩,⟨Z1320,Z5355,Z1320,Z1320⟩,⟨Z2236,(R Z6436 u46 46),Z2236,Z2236⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7047,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4632,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1644 96),(R (R Z5578 u60 60) u124 124),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z6658 u46 46),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3352,(R Z7179 u95 95),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z849 65),(R Z4819 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1879 53),Z5974,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2670,Z6788,Z2670,Z2670⟩,⟨Z3586,(R Z7364 u95 95),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3868,(R Z7533 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,(R (R (R Z5191 u60 60) u86 86) u124 124),Z1134,Z1134⟩,⟨(R u121 Z2121 121),Z6276,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2880 u64 64),(R Z6929 u71 71),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4251,(R Z7719 u46 46),(R u68 Z371 68)⟩,⟨Z1367,(R (R Z5409 u60 60) u124 124),Z1367,Z1367⟩,⟨(R u106 Z2279 106),(R Z6500 u95 95),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7071,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4683 u60 60) u124 124),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1715,(R (R Z5705 u60 60) u124 124),Z1715,Z1715⟩,⟨Z2489,(R Z6717 u71 71),Z2489,Z2489⟩,⟨Z3412,Z7238,Z3412,Z3412⟩⟩,⟨⟨(R Z913 u86 86),(R Z4876 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1946 u46 46),(R Z6030 u71 71),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2717 u124 124),(R Z6814 u46 46),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3642,Z7412,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3986 u78 78),Z7591,(R u68 Z162 68)⟩,⟨(R Z1203 u32 32),(R (R Z5232 u60 60) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2178 106),Z6322,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2914 57),(R (R Z6967 u46 46) u71 71),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4364 u91 91),Z7756,(R u65 Z427 65)⟩,⟨Z1473,(R Z5453 u91 91),Z1473,Z1473⟩,⟨Z2344,Z6546,Z2344,Z2344⟩,⟨(R u128 Z3198 128),Z7108,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z663,(R (R Z4752 u78 78) u86 86),Z663,Z663⟩,⟨(R Z1788 u39 39),(R (R Z5820 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6739 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,Z7290,Z3471,Z3471⟩⟩,⟨⟨(R Z967 u91 91),(R Z4903 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1972,(R (R Z6086 u46 46) u71 71),Z1972,Z1972⟩,⟨(R u117 Z2741 117),Z6840,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3726,Z7436,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,Z7463,(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R (R Z5101 u86 86) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2055 u39 39),Z6174,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2762 53),(R Z6870 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4043 u78 78),Z7649,(R u65 Z208 65)⟩,⟨(R Z1282 u91 91),(R (R Z5311 u60 60) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2221,Z6394,Z2221,Z2221⟩,⟨(R u121 Z2939 121),(R (R Z7012 u46 46) u71 71),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4501 u60 60) u124 124),Z7806,(R u79 Z532 79)⟩,⟨(R Z1522 u32 32),Z5552,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u103 Z2429 103),Z6602,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z7140 u95 95),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4796 u60 60) u78 78) u124 124),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1838 4),(R (R Z5861 u60 60) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2647,(R Z6770 u95 95),Z2647,Z2647⟩,⟨Z3539,(R Z7339 u46 46),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,Z7507,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5165 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2076,Z6238,Z2076,Z2076⟩,⟨(R u117 Z2834 117),(R Z6906 u71 71),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4196 u91 91),(R Z7682 u46 46),(R Z304 u39 39)⟩,⟨Z1329,(R (R Z5387 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2240,Z6454,Z2240,Z2240⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7055,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4639 u60 60) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1649 96),(R (R Z5585 u60 60) u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2459,(R Z6674 u46 46),Z2459,Z2459⟩,⟨Z3359,Z7190,Z3359,Z3359⟩⟩,⟨⟨Z864,(R Z4842 u78 78),Z864,Z864⟩,⟨(R u117 Z1903 117),Z5989,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2679,Z6794,Z2679,Z2679⟩,⟨Z3594,(R Z7368 u95 95),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3876,Z7567,(R u4 Z147 4)⟩,⟨Z1146,Z5200,Z1146,Z1146⟩,⟨(R u121 Z2128 121),Z6294,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2891,(R (R Z6937 u71 71) u95 95),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z378 68),Z4287,(R Z7728 u46 46),(R u68 Z378 68)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R Z5416 u60 60) u124 124),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2308,Z6512,Z2308,Z2308⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7076,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4708,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1736 u42 42),Z5795,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u128 Z2496 128),(R Z6721 u71 71),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3418,(R Z7248 u95 95),Z3418,Z3418⟩⟩,⟨⟨Z917,(R Z4882 u78 78),Z917,Z917⟩,⟨Z1954,(R Z6050 u71 71),Z1954,Z1954⟩,⟨(R u53 Z2724 53),Z6821,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3651,(R Z7419 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3991 u78 78) u91 91),(R Z7597 u95 95),(R u68 Z166 68)⟩,⟨(R u96 Z1213 96),(R (R Z5282 u60 60) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2183 106),(R Z6334 u46 46),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2920 57),(R Z6976 u71 71),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z436,Z4395,(R Z7764 u46 46),Z436⟩,⟨(R Z1495 u95 95),(R Z5479 u91 91),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2375 106),Z6552,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3211,Z7115,Z3211,Z3211⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4759 u78 78) u86 86),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1799,(R (R Z5829 u60 60) u124 124),Z1799,Z1799⟩,⟨Z2582,(R Z6744 u46 46),Z2582,Z2582⟩,⟨Z3488,Z7297,Z3488,Z3488⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5070 u60 60) u86 86) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1976,Z6106,Z1976,Z1976⟩,⟨(R u117 Z2745 117),Z6845,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3732,Z7441,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R Z7449 u46 46),(R u1 Z7 1)⟩,⟨(R u4 Z984 4),(R Z5080 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2011 103),Z6129,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2751 117),(R (R Z6852 u46 46) u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4025 u78 78),(R Z7602 u95 95),(R u68 Z171 68)⟩,⟨(R Z1231 u86 86),Z5291,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u106 Z2188 106),Z6354,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2928 57),(R Z6987 u71 71),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4408,(R (R Z7772 u46 46) u95 95),(R Z464 u42 42)⟩,⟨Z1500,(R (R (R Z5491 u60 60) u91 91) u124 124),Z1500,Z1500⟩,⟨(R u106 Z2385 106),Z6558,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3235 u64 64),(R Z7124 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4767 u78 78) u86 86),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1815,(R (R Z5836 u60 60) u124 124),Z1815,Z1815⟩,⟨Z2602,Z6752,Z2602,Z2602⟩,⟨Z3496,Z7305,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,Z7474,(R u65 Z27 65)⟩,⟨Z1023,(R (R (R Z5112 u60 60) u86 86) u124 124),Z1023,Z1023⟩,⟨(R u103 Z2060 103),(R Z6200 u95 95),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2784 117),(R Z6886 u71 71),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z248,(R (R Z4130 u86 86) u91 91),(R Z7658 u95 95),Z248⟩,⟨Z1305,Z5328,Z1305,Z1305⟩,⟨Z2226,(R Z6414 u95 95),Z2226,Z2226⟩,⟨(R u121 Z2944 121),(R (R Z7027 u46 46) u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4609 u60 60) u124 124),(R Z7833 u46 46),(R u4 Z554 4)⟩,⟨(R (R Z1551 u78 78) u86 86),Z5564,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u79 Z2437 79),Z6622,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3319,(R Z7159 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4804 u78 78) u91 91),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u68 Z1857 68),(R (R Z5870 u60 60) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2661,Z6779,Z2661,Z2661⟩,⟨Z3548,(R Z7349 u46 46),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R Z7518 u46 46),Z88⟩,⟨Z1090,(R Z5176 u86 86),Z1090,Z1090⟩,⟨(R u57 Z2099 57),Z6254,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2845 117),(R Z6917 u71 71),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4230,Z7694,(R u4 Z341 4)⟩,⟨Z1338,(R (R Z5394 u60 60) u124 124),Z1338,Z1338⟩,⟨(R Z2264 u42 42),Z6476,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3013 57),Z7062,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4667,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1659,(R (R Z5684 u60 60) u124 124),Z1659,Z1659⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6692 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3380,(R Z7198 u46 46),Z3380,Z3380⟩⟩,⟨⟨Z888,(R Z4868 u78 78),Z888,Z888⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6006,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2699,Z6801,Z2699,Z2699⟩,⟨Z3610,Z7399,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3881,Z7576,(R u4 Z154 4)⟩,⟨(R Z1178 u71 71),(R Z5214 u91 91),(R Z1178 u71 71),(R Z1178 u71 71)⟩,⟨(R u106 Z2169 106),Z6306,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u128 Z2899 128),(R Z6944 u71 71),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4310,(R (R Z7737 u46 46) u95 95),(R u1 Z392 1)⟩,⟨Z1447,(R Z5429 u91 91),Z1447,Z1447⟩,⟨(R Z2320 u46 46),Z6526,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7083,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4721 u60 60) u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u106 Z1749 106),(R (R Z5808 u60 60) u124 124),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6732,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3427,(R Z7260 u95 95),Z3427,Z3427⟩⟩,⟨⟨Z941,(R (R (R Z4891 u60 60) u78 78) u124 124),Z941,Z941⟩,⟨Z1963,(R (R Z6066 u71 71) u95 95),Z1963,Z1963⟩,⟨(R u53 Z2732 53),Z6829,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3677,Z7428,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R Z7454 u95 95),(R u1 Z11 1)⟩,⟨(R u4 Z990 4),(R Z5086 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 (R Z2027 u71 71) 103),Z6142,(R u103 (R Z2027 u71 71) 103),(R u103 (R Z2027 u71 71) 103)⟩,⟨(R u53 Z2755 53),(R Z6859 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z175,(R Z4032 u78 78),Z7633,Z175⟩,⟨(R u57 Z1248 57),Z5302,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R Z6366 u95 95),Z2198,Z2198⟩,⟨(R u121 Z2932 121),(R (R Z6997 u46 46) u71 71),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4412 u60 60) u124 124),(R Z7785 u95 95),(R Z487 u78 78)⟩,⟨Z1508,(R (R (R Z5503 u60 60) u91 91) u124 124),Z1508,Z1508⟩,⟨Z2401,(R Z6574 u95 95),Z2401,Z2401⟩,⟨(R Z3263 u95 95),Z7131,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4783 u78 78),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u4 Z1827 4),(R (R Z5847 u60 60) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2611,Z6759,Z2611,Z2611⟩,⟨Z3503,Z7329,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3797,Z7481,(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z5135 u60 60) u86 86) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2066 103),Z6214,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2807 53),(R Z6890 u71 71),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z254,(R Z4174 u86 86),Z7673,Z254⟩,⟨Z1316,(R (R Z5337 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2233,Z6426,Z2233,Z2233⟩,⟨(R u57 Z2953 57),(R Z7034 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4620,(R Z7843 u46 46),(R u4 Z561 4)⟩,⟨Z1571,Z5571,Z1571,Z1571⟩,⟨(R u103 (R u79 Z2442 79) 103),Z6642,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3337,(R Z7167 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4811 u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1863 68),Z5958,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,Z6783,Z2666,Z2666⟩,⟨Z3581,Z7357,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3854,Z7526,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1100,(R (R (R Z5187 u60 60) u86 86) u124 124),Z1100,Z1100⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6270,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2859,(R (R Z6923 u71 71) u95 95),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4243 u60 60) u124 124),(R Z7702 u95 95),(R u4 Z351 4)⟩,⟨Z1347,Z5401,Z1347,Z1347⟩,⟨(R u106 Z2269 106),Z6493,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3037 121),Z7066,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z606,Z4678,Z606,Z606⟩,⟨(R u65 Z1700 65),(R (R Z5695 u60 60) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,(R Z6714 u71 71),Z2484,Z2484⟩,⟨Z3386,Z7222,Z3386,Z3386⟩⟩,⟨⟨Z899,(R (R (R Z4873 u60 60) u78 78) u124 124),Z899,Z899⟩,⟨Z1931,(R Z6016 u46 46),Z1931,Z1931⟩,⟨(R Z2714 u124 124),Z6807,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3633,Z7405,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3885,(R Z7584 u46 46),(R u4 Z158 4)⟩,⟨Z1182,(R Z5220 u91 91),Z1182,Z1182⟩,⟨(R u106 Z2175 106),(R Z6314 u95 95),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2904,(R (R Z6962 u71 71) u95 95),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z421 65),(R Z4354 u91 91),(R Z7750 u46 46),(R u65 Z421 65)⟩,⟨Z1470,(R Z5447 u91 91),Z1470,Z1470⟩,⟨Z2334,Z6538,Z2334,Z2334⟩,⟨(R Z3183 u46 46),(R Z7098 u95 95),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z657,(R (R Z4726 u60 60) u124 124),Z657,Z657⟩,⟨Z1761,(R (R Z5815 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6736,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3458,(R Z7279 u46 46),Z3458,Z3458⟩⟩,⟨⟨Z956,(R Z4899 u78 78),Z956,Z956⟩,⟨Z1969,(R Z6080 u71 71),Z1969,Z1969⟩,⟨(R u117 Z2738 117),(R Z6835 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3696,Z7432,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,(R Z7458 u95 95),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),(R (R Z5094 u86 86) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2044,(R Z6156 u46 46),Z2044,Z2044⟩,⟨(R u53 Z2759 53),Z6864,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4039 u60 60) u78 78) u124 124),Z7646,(R u1 Z186 1)⟩,⟨(R u121 Z1271 121),Z5306,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z6382,Z2217,Z2217⟩,⟨(R u121 Z2936 121),(R (R Z7004 u71 71) u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z517,Z4482,(R (R Z7791 u46 46) u95 95),Z517⟩,⟨Z1518,(R Z5508 u91 91),Z1518,Z1518⟩,⟨Z2413,(R (R Z6588 u46 46) u95 95),Z2413,Z2413⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7135,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z758,(R Z4793 u78 78),Z758,Z758⟩,⟨(R u4 Z1834 4),(R (R Z5857 u60 60) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2635,Z6767,Z2635,Z2635⟩,⟨Z3531,Z7335,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3803,Z7499,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z5162 u60 60) u86 86) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2071,Z6226,Z2071,Z2071⟩,⟨(R u53 Z2819 53),(R Z6901 u71 71),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4188 u86 86),(R Z7678 u46 46),(R (R Z279 u78 78) u86 86)⟩,⟨Z1322,(R (R Z5360 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2237,Z6442,Z2237,Z2237⟩,⟨(R u121 Z2979 121),Z7048,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4636,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5581 u60 60) u124 124),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u79 Z2446 79),(R Z6660 u46 46),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3353,(R Z7184 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4823 u60 60) u78 78) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1888 53),Z5978,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2672,(R Z6789 u46 46),Z2672,Z2672⟩,⟨Z3589,(R Z7365 u95 95),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3873,(R Z7536 u95 95),(R u4 Z143 4)⟩,⟨Z1135,(R Z5192 u86 86),Z1135,Z1135⟩,⟨(R u121 Z2123 121),(R Z6278 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2881 u64 64),(R Z6933 u71 71),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4252,Z7721,(R u68 Z372 68)⟩,⟨Z1394,(R (R Z5412 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u106 Z2281 106),Z6502,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7072,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4697 u60 60) u124 124),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1724,(R (R Z5706 u60 60) u124 124),Z1724,Z1724⟩,⟨Z2491,(R Z6718 u71 71),Z2491,Z2491⟩,⟨Z3413,Z7242,Z3413,Z3413⟩⟩,⟨⟨Z914,(R Z4879 u78 78),Z914,Z914⟩,⟨(R Z1948 u46 46),(R Z6042 u71 71),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2718 u124 124),Z6818,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3644,Z7413,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3987 u78 78),(R Z7593 u46 46),(R u68 Z163 68)⟩,⟨(R Z1206 u32 32),Z5233,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u106 Z2179 106),Z6326,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2916 57),(R Z6968 u71 71),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4368 u91 91),(R Z7759 u46 46),(R u65 Z428 65)⟩,⟨Z1479,(R Z5473 u91 91),Z1479,Z1479⟩,⟨Z2345,Z6548,Z2345,Z2345⟩,⟨(R u128 Z3199 128),(R Z7109 u95 95),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z664,(R (R (R Z4753 u78 78) u86 86) u91 91),Z664,Z664⟩,⟨Z1789,Z5822,Z1789,Z1789⟩,⟨Z2560,Z6740,Z2560,Z2560⟩,⟨Z3472,Z7294,Z3472,Z3472⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z5058 u86 86) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1973,(R (R Z6088 u46 46) u71 71),Z1973,Z1973⟩,⟨(R u117 Z2742 117),Z6842,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3727,Z7438,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R Z7464 u46 46),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R Z5103 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2056,Z6182,Z2056,Z2056⟩,⟨(R u53 Z2763 53),(R Z6874 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4048 u78 78),(R Z7654 u95 95),(R u65 Z218 65)⟩,⟨Z1288,Z5312,Z1288,Z1288⟩,⟨Z2222,Z6402,Z2222,Z2222⟩,⟨(R u121 Z2940 121),(R Z7017 u71 71),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4502 u60 60) u124 124),(R Z7808 u46 46),(R Z543 u91 91)⟩,⟨(R u96 Z1527 96),(R (R Z5556 u60 60) u124 124),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u79 Z2431 79),Z6606,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R (R Z7141 u46 46) u95 95),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4797 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u68 Z1848 68),(R (R Z5863 u60 60) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2648,Z6773,Z2648,Z2648⟩,⟨Z3540,Z7340,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3826,(R Z7508 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1070 u86 86),(R (R (R Z5169 u60 60) u86 86) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2082,Z6242,Z2082,Z2082⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z6908 u71 71) u95 95),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4198,Z7685,(R (R Z306 u15 15) u39 39)⟩,⟨Z1331,Z5388,Z1331,Z1331⟩,⟨Z2241,Z6462,Z2241,Z2241⟩,⟨Z2999,Z7056,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z583 68),Z4644,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5586,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2461,(R Z6676 u46 46),Z2461,Z2461⟩,⟨Z3373,Z7191,Z3373,Z3373⟩⟩,⟨⟨Z869,(R Z4843 u78 78),Z869,Z869⟩,⟨(R u117 Z1905 117),Z5990,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2690 u60 60),Z6795,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3595,(R Z7379 u46 46),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3877,Z7568,(R u4 Z150 4)⟩,⟨Z1151,(R (R Z5205 u60 60) u124 124),Z1151,Z1151⟩,⟨(R u106 Z2163 106),Z6296,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u128 Z2893 128),(R Z6939 u71 71),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z379 68),Z4290,Z7730,(R u68 Z379 68)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5417,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2313,Z6514,Z2313,Z2313⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7077,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4710 u60 60) u124 124),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1738 u42 42),Z5796,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u128 Z2497 128),(R (R Z6722 u71 71) u95 95),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3420,Z7251,Z3420,Z3420⟩⟩,⟨⟨Z922,(R Z4883 u78 78),Z922,Z922⟩,⟨Z1957,(R Z6054 u71 71),Z1957,Z1957⟩,⟨(R u53 Z2725 53),Z6823,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3665,Z7423,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3994 u78 78),(R Z7598 u95 95),(R u68 Z167 68)⟩,⟨(R u96 Z1216 96),Z5283,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2184 106),(R Z6336 u46 46),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2921 57),(R (R Z6978 u46 46) u71 71),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z440,Z4396,Z7766,Z440⟩,⟨(R Z1496 u95 95),(R Z5480 u91 91),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2376,(R Z6553 u46 46),Z2376,Z2376⟩,⟨Z3231,Z7118,Z3231,Z3231⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4761 u78 78) u86 86),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u103 Z1802 103),Z5831,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2585,Z6745,Z2585,Z2585⟩,⟨Z3489,(R Z7298 u95 95),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z976 4),(R Z5072 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2004 103),Z6110,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2747 117),Z6846,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3733,(R Z7444 u95 95),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3741,Z7450,(R u1 Z8 1)⟩,⟨(R u4 Z986 4),(R Z5081 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2024 103),Z6130,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2752 117),(R Z6853 u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4027 u78 78),(R Z7619 u46 46),(R u68 Z172 68)⟩,⟨Z1235,(R (R Z5295 u60 60) u124 124),Z1235,Z1235⟩,⟨Z2189,Z6358,Z2189,Z2189⟩,⟨(R u57 Z2929 57),(R (R Z6988 u46 46) u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4409 u60 60) u124 124),(R Z7782 u95 95),(R Z466 u42 42)⟩,⟨Z1505,(R Z5493 u91 91),Z1505,Z1505⟩,⟨(R u106 Z2386 106),Z6561,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3237,Z7125,Z3237,Z3237⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4769 u78 78) u91 91),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1818,(R (R Z5840 u60 60) u124 124),Z1818,Z1818⟩,⟨Z2607,Z6754,Z2607,Z2607⟩,⟨Z3498,Z7317,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3793,(R Z7475 u46 46),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),(R Z5113 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2061 103),Z6202,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2785 117),(R Z6887 u71 71),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z249,(R Z4136 u86 86),Z7661,Z249⟩,⟨Z1310,Z5332,Z1310,Z1310⟩,⟨Z2228,(R Z6416 u95 95),Z2228,Z2228⟩,⟨(R u121 Z2945 121),(R Z7029 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4610 u60 60) u124 124),Z7835,(R u4 Z555 4)⟩,⟨Z1564,Z5565,Z1564,Z1564⟩,⟨(R u103 Z2438 103),Z6630,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3321,Z7160,Z3321,Z3321⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z4805 u78 78) u91 91),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u68 Z1859 68),(R (R Z5872 u60 60) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2662,Z6780,Z2662,Z2662⟩,⟨Z3550,Z7350,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3832,Z7520,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,(R Z5177 u86 86),Z1093,Z1093⟩,⟨(R u57 Z2100 57),Z6256,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6919 u71 71),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4238,(R Z7699 u95 95),(R u4 Z345 4)⟩,⟨Z1339,Z5395,Z1339,Z1339⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6478 u46 46),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u57 Z3014 57),Z7063,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4671,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u1 Z1663 1),Z5689,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6694 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3382,Z7200,Z3382,Z3382⟩⟩,⟨⟨Z890,(R Z4869 u78 78),Z890,Z890⟩,⟨(R u117 Z1914 117),Z6010,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2704,(R Z6802 u46 46),Z2704,Z2704⟩,⟨Z3613,Z7400,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3882,Z7578,(R u4 Z155 4)⟩,⟨(R (R Z1179 u71 71) u95 95),(R Z5215 u91 91),(R (R Z1179 u71 71) u95 95),(R (R Z1179 u71 71) u95 95)⟩,⟨(R u106 Z2171 106),Z6309,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u128 Z2900 128),(R Z6949 u71 71),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4314 u91 91),(R Z7738 u95 95),(R u1 Z398 1)⟩,⟨Z1449,(R Z5430 u91 91),Z1449,Z1449⟩,⟨Z2325,(R Z6533 u95 95),Z2325,Z2325⟩,⟨(R Z3180 u64 64),(R Z7086 u95 95),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z653,(R (R Z4722 u60 60) u124 124),Z653,Z653⟩,⟨Z1750,(R (R Z5811 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6733,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3428,(R (R Z7261 u46 46) u95 95),Z3428,Z3428⟩⟩,⟨⟨Z944,(R (R (R Z4895 u60 60) u78 78) u124 124),Z944,Z944⟩,⟨Z1965,(R Z6070 u71 71),Z1965,Z1965⟩,⟨(R u53 Z2735 53),(R Z6830 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3679,Z7429,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R Z7455 u95 95),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R Z5087 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 (R Z2028 u71 71) 103),Z6146,(R u103 (R Z2028 u71 71) 103),(R u103 (R Z2028 u71 71) 103)⟩,⟨(R u53 Z2756 53),Z6860,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4035 u78 78),(R Z7639 u46 46),(R u1 Z176 1)⟩,⟨(R u57 Z1250 57),Z5303,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2207,Z6370,Z2207,Z2207⟩,⟨(R u121 Z2933 121),(R Z6998 u71 71),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z493,Z4416,(R (R Z7787 u46 46) u95 95),Z493⟩,⟨Z1509,(R Z5505 u91 91),Z1509,Z1509⟩,⟨Z2402,(R Z6580 u95 95),Z2402,Z2402⟩,⟨(R u128 Z3292 128),Z7132,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R (R u79 (R Z755 u71 71) 79) u95 95),(R Z4785 u78 78),(R (R u79 (R Z755 u71 71) 79) u95 95),(R (R u79 (R Z755 u71 71) 79) u95 95)⟩,⟨(R u4 Z1828 4),(R (R Z5850 u60 60) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2613,(R Z6760 u46 46),Z2613,Z2613⟩,⟨Z3505,Z7332,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R Z7483 u46 46),(R u65 Z32 65)⟩,⟨(R u53 Z1041 53),(R Z5136 u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2067,(R Z6218 u46 46),Z2067,Z2067⟩,⟨(R u53 Z2808 53),(R (R Z6892 u71 71) u95 95),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z258,(R (R (R Z4178 u60 60) u86 86) u124 124),(R Z7674 u46 46),Z258⟩,⟨Z1317,Z5338,Z1317,Z1317⟩,⟨Z2234,Z6430,Z2234,Z2234⟩,⟨(R u57 Z2955 57),Z7038,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4626,(R Z7844 u46 46),(R u4 Z563 4)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5574 u60 60) u124 124),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u79 Z2443 79),Z6646,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3341,(R Z7168 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4812 u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1864 68),Z5966,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2667,(R Z6784 u95 95),Z2667,Z2667⟩,⟨Z3583,(R Z7358 u46 46),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,(R Z7527 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,(R Z5189 u86 86),Z1101,Z1101⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6272,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2869,(R Z6927 u71 71),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z352 4),Z4248,Z7706,(R u4 Z352 4)⟩,⟨Z1349,Z5402,Z1349,Z1349⟩,⟨(R u106 Z2270 106),Z6494,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3039 121),Z7069,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z608,(R (R Z4681 u60 60) u124 124),Z608,Z608⟩,⟨Z1706,(R (R Z5699 u60 60) u124 124),Z1706,Z1706⟩,⟨Z2485,(R Z6715 u71 71),Z2485,Z2485⟩,⟨Z3388,(R Z7223 u46 46),Z3388,Z3388⟩⟩,⟨⟨Z905,(R Z4874 u78 78),Z905,Z905⟩,⟨Z1937,Z6018,Z1937,Z1937⟩,⟨Z2715,(R Z6809 u95 95),Z2715,Z2715⟩,⟨Z3639,(R Z7407 u46 46),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3886,Z7586,(R u68 Z160 68)⟩,⟨Z1186,(R Z5221 u91 91),Z1186,Z1186⟩,⟨(R u106 Z2176 106),(R Z6316 u95 95),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u128 Z2905 128),(R Z6964 u71 71),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4358 u60 60) u91 91) u124 124),Z7754,(R u65 Z422 65)⟩,⟨Z1471,(R (R (R Z5451 u60 60) u91 91) u124 124),Z1471,Z1471⟩,⟨Z2336,Z6541,Z2336,Z2336⟩,⟨(R u128 Z3196 128),(R Z7103 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z658,(R (R Z4727 u60 60) u124 124),Z658,Z658⟩,⟨Z1765,Z5816,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6737,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3469,(R Z7283 u46 46),Z3469,Z3469⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4901 u60 60) u78 78) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1970,(R Z6082 u71 71),Z1970,Z1970⟩,⟨(R u117 Z2739 117),Z6836,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3719,Z7434,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,(R Z7459 u95 95),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),(R (R (R (R Z5099 u60 60) u86 86) u91 91) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2052 u39 39),Z6162,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2760 53),(R Z6865 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4040 u60 60) u78 78) u124 124),Z7647,(R u65 Z206 65)⟩,⟨(R u121 Z1279 121),(R (R Z5307 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R Z6386 u46 46),Z2219,Z2219⟩,⟨(R u121 Z2937 121),(R (R (R Z7005 u46 46) u71 71) u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4490,(R Z7794 u95 95),(R Z518 u15 15)⟩,⟨Z1519,(R (R Z5529 u60 60) u124 124),Z1519,Z1519⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6594 u95 95),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7137 u95 95),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z771,(R Z4794 u78 78),Z771,Z771⟩,⟨(R u4 Z1836 4),Z5859,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2639,Z6768,Z2639,Z2639⟩,⟨Z3534,Z7337,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3806,Z7501,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5163 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2072,Z6234,Z2072,Z2072⟩,⟨(R u53 Z2821 53),(R Z6902 u71 71),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4193 u91 91),Z7679,(R (R Z280 u78 78) u86 86)⟩,⟨Z1326,Z5382,Z1326,Z1326⟩,⟨Z2238,Z6450,Z2238,Z2238⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7049 u46 46),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4637 u60 60) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5583,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u103 (R u79 Z2447 79) 103),Z6662,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3355,Z7188,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z854 65),(R Z4824 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1893 u39 39),Z5982,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2673,Z6790,Z2673,Z2673⟩,⟨Z3591,(R (R Z7366 u46 46) u95 95),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3874,(R Z7557 u46 46),(R u4 Z144 4)⟩,⟨Z1137,(R Z5193 u91 91),Z1137,Z1137⟩,⟨(R u121 Z2125 121),(R Z6280 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2883 u64 64),(R Z6934 u71 71),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4254 u91 91),(R Z7723 u46 46),(R u68 Z373 68)⟩,⟨(R Z1415 u32 32),Z5414,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2293 u124 124),Z6506,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7073 u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4698 u60 60) u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1734 u42 42),Z5790,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u128 Z2492 128),(R Z6719 u71 71),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3415,Z7243,Z3415,Z3415⟩⟩,⟨⟨(R Z915 u86 86),(R (R (R Z4880 u60 60) u78 78) u124 124),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1949 u46 46),(R Z6044 u71 71),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2721 53),Z6819,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3647,(R Z7414 u95 95),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3988 u78 78),Z7594,(R u68 Z164 68)⟩,⟨(R Z1207 u32 32),Z5234,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2180 106),Z6328,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2917 57),(R Z6972 u71 71),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4374,Z7760,(R u65 Z430 65)⟩,⟨Z1481,(R Z5476 u91 91),Z1481,Z1481⟩,⟨Z2346,Z6549,Z2346,Z2346⟩,⟨(R u128 Z3200 128),Z7112,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z666,(R (R Z4754 u78 78) u86 86),Z666,Z666⟩,⟨(R Z1790 u39 39),(R (R Z5825 u60 60) u124 124),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2576,Z6742,Z2576,Z2576⟩,⟨Z3473,Z7295,Z3473,Z3473⟩⟩,⟨⟨(R Z969 u91 91),(R Z5059 u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1974,(R Z6094 u71 71),Z1974,Z1974⟩,⟨(R u117 Z2743 117),Z6843,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3729,Z7439,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,Z7466,(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R Z5107 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2057 103),Z6190,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2780 117),Z6876,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4122 u86 86),(R Z7655 u95 95),(R u65 Z219 65)⟩,⟨Z1299,(R Z5313 u91 91),Z1299,Z1299⟩,⟨Z2223,Z6406,Z2223,Z2223⟩,⟨(R u121 Z2941 121),(R (R Z7018 u46 46) u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z546,(R (R Z4503 u60 60) u124 124),Z7810,Z546⟩,⟨(R u96 Z1530 96),Z5558,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u103 Z2432 103),Z6610,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7142 u95 95),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4798 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1851 68),(R (R Z5866 u60 60) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2649,Z6774,Z2649,Z2649⟩,⟨Z3545,Z7341,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3827,Z7509,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1079,(R Z5170 u86 86),Z1079,Z1079⟩,⟨Z2083,Z6246,Z2083,Z2083⟩,⟨(R u117 Z2836 117),(R Z6910 u71 71),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4200,(R Z7688 u95 95),(R u4 Z335 4)⟩,⟨Z1335,Z5389,Z1335,Z1335⟩,⟨Z2242,Z6470,Z2242,Z2242⟩,⟨(R u57 Z3010 57),Z7057,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4660,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5677 u60 60) u124 124),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2463,Z6678,Z2463,Z2463⟩,⟨Z3375,(R Z7193 u95 95),Z3375,Z3375⟩⟩,⟨⟨Z882,(R Z4845 u78 78),Z882,Z882⟩,⟨(R u117 Z1907 117),Z5992,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2693,Z6796,Z2693,Z2693⟩,⟨Z3596,(R Z7384 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3878,(R Z7569 u95 95),(R u4 Z151 4)⟩,⟨Z1153,Z5207,Z1153,Z1153⟩,⟨(R u106 Z2164 106),Z6298,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u128 Z2894 128),(R Z6940 u71 71),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z384 u71 71),Z4298,(R Z7733 u95 95),(R Z384 u71 71)⟩,⟨(R u96 Z1431 96),(R Z5423 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2316 u46 46),Z6516,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7078 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4712 u60 60) u124 124),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u106 Z1743 106),(R (R Z5799 u60 60) u124 124),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2498,(R Z6725 u71 71),Z2498,Z2498⟩,⟨Z3422,(R Z7253 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z935,(R (R (R Z4886 u60 60) u78 78) u124 124),Z935,Z935⟩,⟨Z1959,(R Z6058 u71 71),Z1959,Z1959⟩,⟨(R u53 Z2728 53),Z6824,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3671,Z7424,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4002 u78 78),(R Z7599 u95 95),(R u68 Z168 68)⟩,⟨(R u96 Z1217 96),Z5284,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2185 106),Z6338,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2922 57),(R Z6979 u71 71),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z446,Z4398,(R Z7769 u95 95),Z446⟩,⟨(R Z1497 u95 95),(R Z5481 u91 91),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u106 Z2379 106),(R Z6554 u46 46),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3232 u64 64),(R Z7119 u95 95),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4764 u78 78) u86 86),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u103 Z1803 103),(R (R Z5832 u60 60) u124 124),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2598,Z6746,Z2598,Z2598⟩,⟨Z3491,Z7301,Z3491,Z3491⟩⟩,⟨⟨(R u4 Z978 4),(R Z5074 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2005 103),Z6114,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2748 117),(R Z6848 u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3735,Z7445,Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32683 ok32683)
