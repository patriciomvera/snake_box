import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s34949 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440941) (lf 6789194540624220913696) (lf 90117)) (node (lf 3288670247) (lf 131950321729612) (lf 3288670247) (lf 3288670247)) (node (lf 55531042086981) (lf 9297996782744185028662) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563297027211302) (lf 1022424879901212728) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1384581) (lf 3514795) (lf 1153043561404153892) (lf 1384581)) (node (lf 12819243175) (lf 1144037459580928096) (lf 12819243175) (lf 12819243175)) (node (lf 52232238784583) (lf 1035951066443415628) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449927759) (lf 6789122472035066576908) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013707411) (lf 14362386518) (lf 8191210156016643063868) (lf 12013707411)) (node (lf 103916265447589) (lf 117660227125306) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 9372026976508780085344) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 1153022669206519822) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805797005) (lf 1008905279020367877) (lf 10805797005) (lf 10805797005)) (node (lf 105015911276699) (lf 9371756731943835041836) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451415) (lf 1022413882771505178) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249050865) (lf 999880487445594132) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597573) (lf 3391803) (lf 846764696245076000) (lf 1597573)) (node (lf 1400875) (lf 1080977169192976462) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 9372026953419035902006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960214593576) (lf 103361073143868) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9597722763) (lf 3359083) (lf 140748629082150) (lf 9597722763)) (node (lf 1450033) (lf 1135039055815114757) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 8855401038958056620110) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510795824) (lf 8191147079233580695564) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 810731505810817156) (lf 16912539772) (lf 1153040264479834172) (lf 810731505810817156)) (node (lf 30239992635415) (lf 16912449612) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 846753702403866636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443449529) (lf 972855591817641998) (lf 16443449529) (lf 16443449529))) (node (node (lf 6509830169) (lf 100064618446902) (lf 6509830169) (lf 6509830169)) (node (lf 8389107757) (lf 1135001672419541036) (lf 8389107757) (lf 8389107757)) (node (lf 1008928926708973774) (lf 1022424878290599968) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260681) (lf 747680006884605974) (lf 3260681) (lf 3260681)))) (node (node (node (lf 565253) (lf 3162439) (lf 1153030366995988512) (lf 565253)) (node (lf 26941055082509) (lf 138547525812308) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286983) (lf 1144016568389894202) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 124807723941956) (lf 1958115) (lf 1958115))) (node (node (lf 11610988683) (lf 3187075) (lf 8191210149419573297200) (lf 11610988683)) (node (lf 3959857203) (lf 126455380754476) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 1144031961552699476) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 140746884251660) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797333) (lf 94567060373548) (lf 891820483728162884) (lf 2214797333)) (node (lf 100617327796375) (lf 17046683732) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825607806998102042) (lf 140754333843470) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072701) (lf 8191075026037589147668) (lf 2072701) (lf 2072701))) (node (node (lf 88253503491431971867082756) (lf 102259682131973) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341879) (lf 9371783757939645825076) (lf 8523341879) (lf 8523341879)) (node (lf 141302345490649) (lf 124805576458276) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227925) (lf 855766397941694486) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598023) (lf 3473751) (lf 792723701350400036) (lf 598023)) (node (lf 130304007577765) (lf 1026940568519524357) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302214667) (lf 117653516222540) (lf 5302214667) (lf 5302214667)) (node (lf 7315693613) (lf 639588118269378572) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288604689) (lf 98965106622469) (lf 846777890384609336) (lf 3288604689)) (node (lf 31339638579237) (lf 139650057355316) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974708232082422267924) (lf 8855446079352376918102) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566565) (lf 8191029986742780477454) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 1135001672419213319) (lf 1153043563685855302) (lf 1269787)) (node (lf 101717107974297) (lf 131956428636256) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510256205) (lf 1022405086409916438) (lf 6510256205) (lf 6510256205)) (node (lf 141304358887647) (lf 828743700665794580) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8412526040113757855876) (lf 113258757996620) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 3825606689) (lf 8265105214304626065460) (lf 3825606689) (lf 3825606689)) (node (lf 1859779) (lf 1130506872374657072) (lf 1859779) (lf 1859779)) (node (lf 3244321) (lf 1153024869035114522) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 155655) (lf 3309873) (lf 792721500716531744) (lf 155655)) (node (lf 3825541157) (lf 139646433067013) (lf 3825541157) (lf 3825541157)) (node (lf 97926681115943860034904068) (lf 1144014369366573110) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1108016365720846502) (lf 140752723574840) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1646737) (lf 3457381) (lf 1153018272770555942) (lf 1646737)) (node (lf 16040583345) (lf 1080989263955099748) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929465414) (lf 1035953265466703948) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194319) (lf 8191075021639542636556) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 15033171973) (lf 7969876248729490063420) (lf 14161207443)) (node (lf 134702591025301) (lf 126456320278586) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976631495) (lf 9372081021903331885156) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023607) (lf 855761999895183374) (lf 2023607) (lf 2023607))) (node (node (lf 12684845197) (lf 1026919677798285319) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150619963546) (lf 9297996777246626889772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913288357932669026382) (lf 1022421579353014298) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3162371) (lf 1153040261795479572) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3522875) (lf 7231979448788838760480) (lf 1597575)) (node (lf 1417387) (lf 1144027563976278094) (lf 1417387) (lf 1417387)) (node (lf 118211393151171) (lf 1008908577555447866) (lf 118211393151171) (lf 118211393151171)) (node (lf 892971) (lf 140750105829436) (lf 892971) (lf 892971))) (node (node (lf 10403045515) (lf 3375473) (lf 828759093828583472) (lf 10403045515)) (node (lf 7583703081) (lf 1144052852743716988) (lf 7583703081) (lf 7583703081)) (node (lf 62127843418185) (lf 9371927887421373104206) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153054011731837104) (lf 7010609501709550452748) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 84023517546404981246148614) (lf 810742499852582956) (lf 7969876249829001691198) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 119860592590926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691760790363645214744) (lf 1022435872064864268) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1153056760913395896) (lf 140747018665998) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 15100813457) (lf 963870384741597238) (lf 15100813457) (lf 15100813457)) (node (lf 139100906021045) (lf 8486511174787770613804) (lf 139100906021045) (lf 139100906021045)) (node (lf 1144036915530088654) (lf 1022439171941974048) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3195149) (lf 792716003158392854) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1613957) (lf 3293511) (lf 140748226428960) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 139647037456468) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028805) (lf 8855419042361449857082) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 1022439174492110918) (lf 1859787) (lf 1859787))) (node (node (lf 9961593089371192508422) (lf 3416479) (lf 882802290967740464) (lf 9961593089371192508422)) (node (lf 3959840787) (lf 100067638165556) (lf 3959840787) (lf 3959840787)) (node (lf 14698569923) (lf 1144034160575987796) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 5903624714399380570126) (lf 2007251) (lf 2007251))) (node (node (lf 5972959257) (lf 981879282806915077) (lf 999906875724660804) (lf 5972959257)) (node (lf 9076653869361651925158) (lf 126458199326806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 1022413882368851988) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345131196) (lf 6936714443421567451156) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88255274414894044227608580) (lf 102260219002885) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325179) (lf 1008905279020564532) (lf 17114325179) (lf 17114325179)) (node (lf 140752589668568) (lf 846767996055027750) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162391) (lf 1153030366324899862) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335889) (lf 3277145) (lf 828752498369429540) (lf 335889)) (node (lf 103915460010125) (lf 1080983764853276677) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504387) (lf 126450682986572) (lf 14698504387) (lf 14698504387)) (node (lf 16175177957) (lf 6124985642184786214924) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715087) (lf 131950455947269) (lf 1153025970560024632) (lf 10805715087)) (node (lf 31339638464533) (lf 12214501430) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 8486511200076538052698) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 7010483402019495477262) (lf 7852564533) (lf 7852564533))) (node (node (lf 1270064574753816586) (lf 1144008872412823596) (lf 122052770775120) (lf 1270064574753816586)) (node (lf 12416622761) (lf 131956697071716) (lf 12416622761) (lf 12416622761)) (node (lf 1567305452923551820) (lf 1022418280549646358) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 140203773386943) (lf 7305757411287486660628) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10846928731713944436742) (lf 117653516156933) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1441185969377509408) (lf 8855419039062914973748) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 107598678076773038304280644) (lf 1022425978875985968) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195173) (lf 140747823972378) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286731) (lf 3522869) (lf 1153018272367902752) (lf 286731)) (node (lf 7046897705) (lf 963883579015348302) (lf 7046897705) (lf 7046897705)) (node (lf 1026930679425286276) (lf 8486466144289054965814) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498697) (lf 882808887701962812) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7379454317793767374980) (lf 3424615) (lf 7010609516003201613862) (lf 7379454317793767374980)) (node (lf 16040583335) (lf 1144039658134208517) (lf 16040583335) (lf 16040583335)) (node (lf 122609439662223) (lf 1144040757645852748) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958119) (lf 8191093036038052151308) (lf 1958119) (lf 1958119))) (node (node (lf 1220629) (lf 15301927012) (lf 7969885255928744820796) (lf 1220629)) (node (lf 9002857885867424759956) (lf 13825065036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 1022398488668962828) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 8191237152325639897102) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684796045) (lf 1135006071070359604) (lf 12684796045) (lf 12684796045)) (node (lf 4094124085) (lf 1008900880974053420) (lf 4094124085) (lf 4094124085)) (node (lf 123710025162959) (lf 1022407286104293408) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293443) (lf 6789122477532624715798) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3522881) (lf 8191210140623480274976) (lf 1335443)) (node (lf 1400995) (lf 119855827861588) (lf 1400995) (lf 1400995)) (node (lf 7896134315035445444742) (lf 1144016568389828666) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811051) (lf 1022435875420307518) (lf 811051) (lf 811051))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 7010609521500759752752) (lf 7453250302387237781643)) (node (lf 11879686289) (lf 102266124582956) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192777) (lf 9371972923417646891086) (lf 62128917192777) (lf 62128917192777)) (node (lf 140753663525040) (lf 1153024868095590412) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 7896026202252887867526) (lf 837764097616855084) (lf 999903577189777470) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 139651802185806) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 1022405085873045518) (lf 15101272279) (lf 15101272279)) (node (lf 1024123) (lf 7969669061156398088212) (lf 1024123) (lf 1024123))) (node (node (lf 11208532131) (lf 1026920777309929477) (lf 11208532131) (lf 11208532131)) (node (lf 12685058221) (lf 9371981911925203976236) (lf 12685058221) (lf 12685058221)) (node (lf 6510338081) (lf 1022413883442593828) (lf 6510338081) (lf 6510338081)) (node (lf 3326221) (lf 828744801788035094) (lf 3326221) (lf 3326221)))) (node (node (node (lf 319495) (lf 3178833) (lf 1153043561135718432) (lf 319495)) (node (lf 97318390292645) (lf 1008923973335646294) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512069) (lf 9298185936127558189114) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 124809468690512) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1187857) (lf 3359103) (lf 1153030368069730352) (lf 1187857)) (node (lf 12148170899) (lf 12080283700) (lf 12148170899) (lf 12148170899)) (node (lf 5704933445) (lf 1144039658134208596) (lf 5704933445) (lf 5704933445)) (node (lf 2023603) (lf 666610815545278478) (lf 2023603) (lf 2023603))) (node (node (lf 12416393367) (lf 1008900883457245228) (lf 1153040265016705092) (lf 12416393367)) (node (lf 9076653868811560468630) (lf 123159932829786) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020317460381850) (lf 855765299705135124) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2089087) (lf 6789194534027151147028) (lf 2089087) (lf 2089087))) (node (node (lf 125906229436579) (lf 1008908577555300357) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228358193) (lf 8265069185507607035956) (lf 4228358193) (lf 4228358193)) (node (lf 1153045214564909216) (lf 1022425978204897318) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293463) (lf 140747555536918) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598057) (lf 3490139) (lf 8191201135623248773156) (lf 598057)) (node (lf 6936768500368374268044) (lf 1135026961925505114) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921869) (lf 1008923970718318668) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676909) (lf 7231790286609372577804) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879587985) (lf 12483338298) (lf 999900278654894136) (lf 11879587985)) (node (lf 93091568025198314593337364) (lf 125356540198966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 8486529214475047567450) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007221) (lf 1153009475066789902) (lf 2007221) (lf 2007221))) (node (node (lf 14698111123) (lf 98964972601396) (lf 140752387375198) (lf 14698111123)) (node (lf 34638710399003) (lf 138553901154406) (lf 34638710399003) (lf 34638710399003)) (node (lf 1826911) (lf 1022424877619511318) (lf 1826911) (lf 1826911)) (node (lf 9445881521099197104318) (lf 1153024868632461332) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12282306727) (lf 123154362794060) (lf 12282306727) (lf 12282306727)) (node (lf 13356277955) (lf 8855446060660679245876) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 124806381764656) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326245) (lf 738678305187987488) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 8191183119025716002848) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 1026933971449659397) (lf 11879653541) (lf 11879653541)) (node (lf 56630151012419) (lf 9298167919530025418806) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129454227497) (lf 124807186874428) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2885787659) (lf 3228009) (lf 1153025969352065062) (lf 2885787659)) (node (lf 1071953479747289230) (lf 1080990363332509798) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1071970524325265550) (lf 1080977167783460942) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1974385) (lf 7010555458514021908492) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840614172431630340) (lf 16107233392) (lf 103361072988220) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 15033172044) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 1022407284762116108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249001657) (lf 999877188910710798) (lf 17249001657) (lf 17249001657))) (node (node (lf 103364831690892) (lf 1144013270459334708) (lf 103364831690892) (lf 103364831690892)) (node (lf 68723570860085) (lf 1144008871808434220) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612375) (lf 846764697520144416) (lf 140202699612375) (lf 140202699612375)) (node (lf 3383707) (lf 720658410730946582) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3227973) (lf 882793494874718240) (lf 1089541)) (node (lf 12550758539) (lf 125353386082388) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489704943750) (lf 1008908577555513402) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941731) (lf 1022425980218163268) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017446539126980612) (lf 3473779) (lf 8191201142220318539824) (lf 81000834017446539126980612)) (node (lf 132503030833297) (lf 117659287601196) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901350691461164236816) (lf 1026938369496236116) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974947) (lf 8191237151226128269324) (lf 974947) (lf 974947))) (node (node (lf 1677910037) (lf 94567060308012) (lf 1153040264614051902) (lf 1677910037)) (node (lf 135802102669479) (lf 15301640276) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272217) (lf 124804099866638) (lf 15101272217) (lf 15101272217)) (node (lf 2072827) (lf 6789122476433113088020) (lf 2072827) (lf 2072827))) (node (node (lf 8338730055520019054755) (lf 1135007170581987382) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1135011022429913260) (lf 9371765743541136310324) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510288977) (lf 1022424878559035428) (lf 6510288977) (lf 6510288977)) (node (lf 3260687) (lf 846759198686937110) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1368199) (lf 3342673) (lf 6936768495413189017636) (lf 1368199)) (node (lf 95119232770189) (lf 1080981567373705302) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 981897974504865868) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 124809066119256) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957263) (lf 3473791) (lf 1153040263674527792) (lf 5435957263)) (node (lf 12550824099) (lf 125356405981236) (lf 12550824099) (lf 12550824099)) (node (lf 7852466261) (lf 8265123247394833252438) (lf 7852466261) (lf 7852466261)) (node (lf 1859763) (lf 6124994650483552600078) (lf 1859763) (lf 1859763))) (node (node (lf 14563877013) (lf 1035922481221517356) (lf 999907975236288582) (lf 14563877013)) (node (lf 3825655849) (lf 138553095848026) (lf 3825655849) (lf 3825655849)) (node (lf 8389402715) (lf 1022435872601735188) (lf 8389402715) (lf 8389402715)) (node (lf 14093884496544365527102) (lf 8191147083631627206676) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6641602578041397330052) (lf 1080966174076698682) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228259873) (lf 1080962874132299828) (lf 4228259873) (lf 4228259873)) (node (lf 811075) (lf 140752723427366) (lf 811075) (lf 811075)) (node (lf 3244315) (lf 8191147086930162090010) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1384583) (lf 3244383) (lf 1153029267752779812) (lf 1384583)) (node (lf 8707709974640019669132) (lf 1080987064931844192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448781) (lf 1080983764853276748) (lf 5436448781) (lf 5436448781)) (node (lf 7584211047) (lf 675616915288408076) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812111379) (lf 13825515598) (lf 7231979464182001549372) (lf 1812111379)) (node (lf 101716973740197) (lf 139650191573046) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 9372026973210245202010) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800679) (lf 8191147080333092323342) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073868947) (lf 98961684070405) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178115550791936065562) (lf 139654889193596) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690001999) (lf 1022439171270885398) (lf 53332690001999) (lf 53332690001999)) (node (lf 141304359002337) (lf 882786896194338836) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15503646887) (lf 125353386082380) (lf 15503646887) (lf 15503646887)) (node (lf 14161600707) (lf 9371981916323250487348) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 140754334122032) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309863) (lf 7010510433512864399392) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 6936768493214165762080) (lf 155653)) (node (lf 3825541159) (lf 131950455947340) (lf 3825541159) (lf 3825541159)) (node (lf 97926090784102505085681668) (lf 9371783759039157452854) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 124806918438968) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1646725) (lf 3375461) (lf 6789194543922755797030) (lf 1646725)) (node (lf 11879637135) (lf 1035953267547095140) (lf 11879637135) (lf 11879637135)) (node (lf 44535523106831) (lf 1080987063388209228) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 7010483400919983849484) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161191059) (lf 14362402902) (lf 855787290273235004) (lf 14161191059)) (node (lf 103916265447573) (lf 119859250413626) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 9298194966416557129828) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089207) (lf 7010609502809062080526) (lf 2089207) (lf 2089207))) (node (node (lf 12684894363) (lf 1008905281503756340) (lf 12684894363) (lf 12684894363)) (node (lf 105015911211163) (lf 819749695282135084) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 1022418280818081818) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249050849) (lf 81370840432660) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1138823) (lf 3440955) (lf 7969840204539308245024) (lf 1138823)) (node (lf 3020251171) (lf 1080977169327194190) (lf 3020251171) (lf 3020251171)) (node (lf 98531217821735768226848774) (lf 9372080996614564446262) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909421) (lf 124807187071036) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 3391851) (lf 1153043561538371622) (lf 10403029131)) (node (lf 3288703017) (lf 1135039056419192944) (lf 3288703017) (lf 3288703017)) (node (lf 62127843434573) (lf 9371909873022863589454) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419363505) (lf 792710507210866700) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1237015) (lf 17046741118) (lf 999902478349353020) (lf 1237015)) (node (lf 34638307581975) (lf 17046683724) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1022424876948422668) (lf 1777753) (lf 1777753)) (node (lf 17248755897) (lf 1153040261392826382) (lf 17248755897) (lf 17248755897))) (node (node (lf 6509830161) (lf 927841587722567734) (lf 6509830161) (lf 6509830161)) (node (lf 68723570810925) (lf 1144008871808499756) (lf 68723570810925) (lf 68723570810925)) (node (lf 1144037465621479638) (lf 1022425977802244128) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3293449) (lf 6789194535126662774806) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3211591) (lf 972865486348484640) (lf 1155205)) (node (lf 33538393350157) (lf 139646433132549) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028807) (lf 8043744288718243676218) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 140752723673156) (lf 2056431) (lf 2056431))) (node (node (lf 11611021453) (lf 3219847) (lf 1153025970023153712) (lf 11611021453)) (node (lf 3557187603) (lf 131952938975276) (lf 3557187603) (lf 3557187603)) (node (lf 14698602707) (lf 1008926169741606996) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 1153043559793541132) (lf 2023669) (lf 2023669))) (node (node (lf 3825410069) (lf 963864884028997637) (lf 8191246189211708604484) (lf 3825410069)) (node (lf 105015642742935) (lf 119861129461846) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 1022405086275698708) (lf 122610245066955) (lf 122610245066955)) (node (lf 14020088513050675347516) (lf 720657311219318804) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274378863047984037892) (lf 102263507484730) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705591) (lf 927840484519936052) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179297) (lf 140752723410980) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277077) (lf 1153025968278323222) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204805) (lf 3178841) (lf 1153018272636338212) (lf 204805)) (node (lf 103915728511117) (lf 1026940570734198874) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198019) (lf 119852807913548) (lf 13893198019) (lf 13893198019)) (node (lf 8389501005) (lf 1152999579327774732) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436088337) (lf 100064618266629) (lf 1153024871048380472) (lf 5436088337)) (node (lf 29140480991253) (lf 102266795671606) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 9371954913417183887446) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 1153003977508569102) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738707987) (lf 1135001673158066220) (lf 140750776762438) (lf 50031738707987)) (node (lf 12416639157) (lf 138553498501216) (lf 12416639157) (lf 12416639157)) (node (lf 8389402709) (lf 1022407285433204758) (lf 8389402709) (lf 8389402709)) (node (lf 141304358887615) (lf 828743702276407316) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1368103) (lf 5637767173) (lf 1368103) (lf 1368103)) (node (lf 1441185969646010416) (lf 8412679166894570913844) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859747) (lf 1022421580829409328) (lf 1859747) (lf 1859747)) (node (lf 3277089) (lf 1153025968546758682) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286727) (lf 3375413) (lf 7969786161343779700768) (lf 286727)) (node (lf 7046766629) (lf 139646903238732) (lf 7046766629) (lf 7046766629)) (node (lf 125907571876035) (lf 9298086854736732602422) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108012517094375590) (lf 855787289937690684) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1384601) (lf 3506533) (lf 6936804525309719674918) (lf 1384601)) (node (lf 16040468623) (lf 1135032459349426276) (lf 16040468623) (lf 16040468623)) (node (lf 122609439695047) (lf 1080989262411497548) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974511) (lf 720652913172807692) (lf 1974511) (lf 1974511))) (node (node (lf 12013756563) (lf 15033475168) (lf 8191237177614407335996) (lf 12013756563)) (node (lf 103915996881045) (lf 131953878499386) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631447) (lf 9372081023002843512934) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783975) (lf 1153025967741452302) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805747853) (lf 1026919680147488820) (lf 10805747853) (lf 10805747853)) (node (lf 9224218816401005428890) (lf 9371783753541599313964) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025195735) (lf 1022424877887946778) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195139) (lf 1153043560330412052) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3350935) (lf 7305766425083811184672) (lf 1204363)) (node (lf 11611234467) (lf 1144027564110495822) (lf 11611234467) (lf 11611234467)) (node (lf 127007486173379) (lf 1026922976333365306) (lf 127007486173379) (lf 127007486173379)) (node (lf 909411) (lf 140754334220348) (lf 909411) (lf 909411))) (node (node (lf 13624270987) (lf 3408241) (lf 8191183127821809025072) (lf 13624270987)) (node (lf 7583703057) (lf 1144052852877934716) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192781) (lf 8412724217184495861838) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990128) (lf 7969840193544191967244) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 118209782145171) (lf 819749699107340332) (lf 1153029269497610302) (lf 118209782145171)) (node (lf 105015777091763) (lf 123159127523406) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691792317210438467608) (lf 1022439170599796748) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 135256306548920) (lf 5903633724897170210836) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 123156108083344) (lf 981884783251111990) (lf 123156108083344) (lf 123156108083344)) (node (lf 12685107373) (lf 9298167914032467279916) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 124805308022816) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 1153018271696814102) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3342663) (lf 8191327234213792120864) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 981902372551442437) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973352521) (lf 9371927876426256826426) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 124807858159686) (lf 1859755) (lf 1859755))) (node (node (lf 13892722831) (lf 3441021) (lf 1153029268558086192) (lf 13892722831)) (node (lf 12282405043) (lf 102266661453876) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 1080987063388209236) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 6124985643284297842702) (lf 2007219) (lf 2007219))) (node (node (lf 5973155865) (lf 981879285692973100) (lf 107759119499332) (lf 5973155865)) (node (lf 9076653869361651925142) (lf 131955757547606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868874) (lf 1022418280415428628) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606975676) (lf 7231862348601457147924) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 125905424130211) (lf 102263641767994) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325175) (lf 1026919677798481972) (lf 17114325175) (lf 17114325175)) (node (lf 123709958062240) (lf 1022420480646676518) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211543) (lf 999881586957221910) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598033) (lf 3342681) (lf 7010609514903689986084) (lf 598033)) (node (lf 130304812884133) (lf 1080983766262743130) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698504331) (lf 131948912214092) (lf 14698504331) (lf 14698504331)) (node (lf 16980517101) (lf 6493920523659648335884) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879456911) (lf 11543830572) (lf 882806687403638840) (lf 11879456911)) (node (lf 33538661720085) (lf 117659958689846) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641470535) (lf 8855446081551400173658) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852433461) (lf 720654011073822734) (lf 7852433461) (lf 7852433461))) (node (node (lf 1270064576834265106) (lf 819754097288069172) (lf 140752387293264) (lf 1270064576834265106)) (node (lf 12416622745) (lf 138553766936676) (lf 12416622745) (lf 12416622745)) (node (lf 1567320846489043028) (lf 846759199962005526) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 9445881521099734106334) (lf 846758099175309332) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10847144904496058220550) (lf 119852807847941) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1441184869865881632) (lf 9298140896832749518900) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 107598678076773038304280612) (lf 124806381568048) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227941) (lf 6493992592248802672672) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548875) (lf 3424567) (lf 6936804522011184791584) (lf 548875)) (node (lf 11342766245) (lf 981897977390645326) (lf 11342766245) (lf 11342766245)) (node (lf 125357547602052) (lf 8265123229802647207990) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129454243913) (lf 1022424880169648188) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1138699) (lf 3457383) (lf 846767996390572070) (lf 1138699)) (node (lf 16040583311) (lf 1144039658604183652) (lf 16040583311) (lf 16040583311)) (node (lf 131405532684431) (lf 1135039055815114828) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718415) (lf 1153011673955860492) (lf 17114718415) (lf 17114718415))) (node (node (lf 46732801155093) (lf 15435874309) (lf 8191246184813662093372) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 688204) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068439) (lf 1022399588180606988) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781943) (lf 882783599270068238) (lf 16577781943) (lf 16577781943))) (node (node (lf 846764701211852940) (lf 1135006071204577332) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4094124077) (lf 1035922479140929580) (lf 4094124077) (lf 4094124077)) (node (lf 140202833862871) (lf 1022408385615937568) (lf 140202833862871) (lf 140202833862871)) (node (lf 3416479) (lf 7010483406417541988374) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3547567) (lf 855771897110446112) (lf 1597587)) (node (lf 1532075) (lf 123154362794068) (lf 1532075) (lf 1532075)) (node (lf 8486430125394151096454) (lf 8265069188806141919290) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 124807321288766) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 3359091) (lf 7231970450385677025328) (lf 1155085)) (node (lf 16174686381) (lf 11543347244) (lf 16174686381) (lf 16174686381)) (node (lf 101553310987325458780586000) (lf 9371981930616901648462) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974965) (lf 855760900383555596) (lf 974965) (lf 974965))) (node (node (lf 963870386017198214) (lf 837764097751072812) (lf 140750239694910) (lf 963870386017198214)) (node (lf 105015777091735) (lf 14362001492) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384969) (lf 1022408384407977998) (lf 14564384969) (lf 14564384969)) (node (lf 1040507) (lf 8191029990041315360788) (lf 1040507) (lf 1040507))) (node (node (lf 11476967587) (lf 1026920779524898870) (lf 11476967587) (lf 11476967587)) (node (lf 139100905971885) (lf 9372026947921477763116) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690018385) (lf 1022418281489170468) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162383) (lf 1153022669743390742) (lf 3162383) (lf 3162383)))) (node (node (node (lf 581639) (lf 3211601) (lf 140748226625568) (lf 581639)) (node (lf 103915728511147) (lf 1026938371845161046) (lf 103915728511147) (lf 103915728511147)) (node (lf 14564270279) (lf 9371972912422530613306) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 15234564176) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 3383707) (lf 999895880608383024) (lf 1140973581)) (node (lf 12550856883) (lf 117659824472116) (lf 12550856883) (lf 12550856883)) (node (lf 5704933397) (lf 1144040757645852756) (lf 5704933397) (lf 5704933397)) (node (lf 2056419) (lf 8191020979543525720078) (lf 2056419) (lf 2056419))) (node (node (lf 14563877015) (lf 1008900883591462956) (lf 1153043563551637572) (lf 14563877015)) (node (lf 1515577) (lf 125358956118106) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 1022421578950361108) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544902529118) (lf 6936768486617095995412) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125905692598437) (lf 1026922976333217797) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228358177) (lf 8855364995867386429492) (lf 4228358177) (lf 4228358177)) (node (lf 140752589619360) (lf 124805710479398) (lf 140752589619360) (lf 140752589619360)) (node (lf 3326231) (lf 7010483408616565243930) (lf 3326231) (lf 3326231)))) (node (node (node (lf 79791760605869320014184452) (lf 3195229) (lf 1153024869706203172) (lf 79791760605869320014184452)) (node (lf 8707709976289488486564) (lf 1026943869269082208) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448837) (lf 1008926169741606988) (lf 5436448837) (lf 5436448837)) (node (lf 16980484269) (lf 666609716033650700) (lf 16980484269) (lf 16980484269))) (node (node (lf 792721505079378060) (lf 12483354682) (lf 101162049732664) (lf 792721505079378060)) (node (lf 93091568025196665124454420) (lf 126456051843126) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511405016791359471638) (lf 8855464095949909688410) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16980549861) (lf 1153011674090078222) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627467) (lf 98961147199495) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 139653412798566) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690034775) (lf 1022425977131155478) (lf 53332690034775) (lf 53332690034775)) (node (lf 9408965512754617893054) (lf 7231979442191768993812) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15503532199) (lf 125351037075461) (lf 15503532199) (lf 15503532199)) (node (lf 13624713411) (lf 9371954894725486215220) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260036) (lf 140749300326448) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162407) (lf 8191093047033168429088) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3309881) (lf 828750299346173984) (lf 1138821)) (node (lf 12416524453) (lf 1026933973664432206) (lf 12416524453) (lf 12416524453)) (node (lf 56630687948871) (lf 9371954895824997842998) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807456308923179341512744) (lf 972880880249536572) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5033271307) (lf 3260777) (lf 1153029267886997542) (lf 5033271307)) (node (lf 1071961176731369614) (lf 1135033558861054054) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1071978770998050958) (lf 1144027563506171982) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129454063665) (lf 7231916387398939181068) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182981059645284720644) (lf 16912449541) (lf 140750105477180) (lf 10182981059645284720644)) (node (lf 34638441930791) (lf 15301640268) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571222) (lf 1022408384273760268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577667257) (lf 78072305549326) (lf 16577667257) (lf 16577667257))) (node (node (lf 103364428988556) (lf 837769595174993974) (lf 103364428988556) (lf 103364428988556)) (node (lf 68723570860077) (lf 8265069181109560524844) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612367) (lf 1022420480244023328) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178761) (lf 738672807629848598) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3260741) (lf 891800692518862880) (lf 106501)) (node (lf 1417261) (lf 131948912214021) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 1026922976333430842) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 124807723745348) (lf 2056429) (lf 2056429))) (node (node (lf 9887797121270128132100) (lf 3539315) (lf 846773493948710960) (lf 9887797121270128132100)) (node (lf 1080961228892078224) (lf 119858310889516) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728595) (lf 1035945568885194836) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 1153029266142167052) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 927836090164428844) (lf 999903577860980798) (lf 2214797335)) (node (lf 135802102669463) (lf 15435874388) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008925627905540248) (lf 1022439170734014478) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089211) (lf 7010483405318030360596) (lf 2089211) (lf 2089211))) (node (node (lf 1351717) (lf 1135007170716205110) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 8043618184630142189620) (lf 1564735) (lf 1564735)) (node (lf 6510288929) (lf 1022425978070679588) (lf 6510288929) (lf 6510288929)) (node (lf 3326223) (lf 7969840199041750106134) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1630343) (lf 3424597) (lf 7010555471708161441828) (lf 1630343)) (node (lf 103915460059277) (lf 1135024762768031830) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107537483) (lf 1008919572671742028) (lf 6107537483) (lf 6107537483)) (node (lf 7584194605) (lf 124809468772446) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731789) (lf 3539327) (lf 1153043562209460272) (lf 2214731789)) (node (lf 12550824083) (lf 126455917625396) (lf 12550824083) (lf 12550824083)) (node (lf 5973385237) (lf 8855419057754612645974) (lf 5973385237) (lf 5973385237)) (node (lf 1728691) (lf 6493929531958414721038) (lf 1728691) (lf 1728691))) (node (node (lf 12416458905) (lf 1080958476085460997) (lf 108858631127110) (lf 12416458905)) (node (lf 3825655833) (lf 139652607492186) (lf 3825655833) (lf 3825655833)) (node (lf 6107603021) (lf 1022439171136667668) (lf 6107603021) (lf 6107603021)) (node (lf 115457101795695841518534718) (lf 1153018271562596372) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412490009117514285188) (lf 1135009369605242938) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094107697) (lf 1135006070466052148) (lf 4094107697) (lf 4094107697)) (node (lf 811043) (lf 1022418282294476848) (lf 811043) (lf 811043)) (node (lf 3277083) (lf 1153018271965249562) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1646727) (lf 3277151) (lf 999889283538616356) (lf 1646727)) (node (lf 8707709976289488437388) (lf 1135030260326170720) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5167947789) (lf 1135026961187029068) (lf 5167947789) (lf 5167947789)) (node (lf 8523751535) (lf 6051252709085342334988) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812127763) (lf 13825531982) (lf 7305766440476973973564) (lf 1812127763)) (node (lf 101716973740181) (lf 12482871354) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 8855464099248444571744) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 792711606722494478) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073868939) (lf 98965106884660) (lf 120409073868939) (lf 120409073868939)) (node (lf 105016045559987) (lf 6862999537914772619308) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825498701911) (lf 124804636934166) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249067249) (lf 882786897804951572) (lf 17249067249) (lf 17249067249))) (node (node (lf 8486322021408760414342) (lf 126452763508812) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14161633475) (lf 9372026952319524274228) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 846777891659677752) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326247) (lf 747685504442744864) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 548869) (lf 3506477) (lf 7010555469509138186272) (lf 548869)) (node (lf 7046766631) (lf 138547391594572) (lf 7046766631) (lf 7046766631)) (node (lf 97926681079912863791333380) (lf 981884780365316150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 1022439173552586808) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1253521) (lf 3391845) (lf 6936768496512700645414) (lf 1253521)) (node (lf 16040468647) (lf 1080989262411497477) (lf 16040468647) (lf 16040468647)) (node (lf 52232238784527) (lf 1135030259721961548) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175194343) (lf 7231844329804901122060) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403111059) (lf 14630821978) (lf 1153025970828460092) (lf 10403111059)) (node (lf 101716973625493) (lf 123157785346106) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 9371981942711529554020) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023655) (lf 7969840194643703595022) (lf 2023655) (lf 2023655))) (node (node (lf 10403094669) (lf 1026919677798285317) (lf 10403094669) (lf 10403094669)) (node (lf 9224227824150620029098) (lf 9371765739143089799212) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364418639) (lf 846761398985261082) (lf 69825364418639) (lf 69825364418639)) (node (lf 17248952545) (lf 140747421122580) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1204359) (lf 3473723) (lf 8191201133424225517600) (lf 1204359)) (node (lf 3959791659) (lf 1135020364721520718) (lf 3959791659) (lf 3959791659)) (node (lf 118210990497987) (lf 927843783054819386) (lf 118210990497987) (lf 118210990497987)) (node (lf 893027) (lf 140750105632828) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 3457387) (lf 6936804530807277813808) (lf 11476770955)) (node (lf 3288702993) (lf 1144046255673950320) (lf 3288702993) (lf 3288702993)) (node (lf 62127843434569) (lf 8265123242996786741326) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419347121) (lf 1153018271025725452) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10256632912558071889926) (lf 17046683655) (lf 1153043563014766652) (lf 10256632912558071889926)) (node (lf 93696104730989123407855654) (lf 13825114190) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 1022425976460066828) (lf 53332287348821) (lf 53332287348821)) (node (lf 140753999134936) (lf 999877189581914126) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1297089471455625232) (lf 100061195714565) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103916399665325) (lf 8265123224305089069100) (lf 103916399665325) (lf 103916399665325)) (node (lf 1144037465621479630) (lf 124805307826208) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326217) (lf 6936768487716607623190) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1220741) (lf 3227975) (lf 999887084515360800) (lf 1220741)) (node (lf 33538124849165) (lf 139646903238740) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416069) (lf 8265123232001670463546) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 124807857963078) (lf 1958091) (lf 1958091))) (node (node (lf 774698310208405636) (lf 3375485) (lf 882802289357127728) (lf 774698310208405636)) (node (lf 3959873587) (lf 138550008840236) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 1080983764853276756) (lf 14430134467) (lf 14430134467)) (node (lf 2056437) (lf 140746884448268) (lf 2056437) (lf 2056437))) (node (node (lf 5972893717) (lf 963864887183458348) (lf 891820485338775620) (lf 5972893717)) (node (lf 135801968320663) (lf 123159664394326) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066907) (lf 1022407285298987028) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304224653501) (lf 6493992585651732906004) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88255274414891845003001860) (lf 102263641702458) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325111) (lf 98961684267060) (lf 12819325111) (lf 12819325111)) (node (lf 141302345490593) (lf 1022413883576811558) (lf 141302345490593) (lf 141302345490593)) (node (lf 3293461) (lf 882787995705966614) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335877) (lf 3211609) (lf 7231952429390097743908) (lf 335877)) (node (lf 130304812916909) (lf 1026940570868416602) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698537163) (lf 123151745450060) (lf 14698537163) (lf 14698537163)) (node (lf 8389500973) (lf 5534689831825006821388) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436219409) (lf 9060319237) (lf 855785089639366712) (lf 5436219409)) (node (lf 33538930286629) (lf 12214435894) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721031) (lf 9371972927815693402198) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566517) (lf 1153006176531857422) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738707979) (lf 1144008871808172037) (lf 999917870841004112) (lf 50031738707979)) (node (lf 12416639145) (lf 139653010145376) (lf 12416639145) (lf 12416639145)) (node (lf 8389402701) (lf 1022408384944848918) (lf 8389402701) (lf 8389402701)) (node (lf 141304358756543) (lf 7010609506107596963860) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 56628540153895) (lf 5637767175) (lf 56628540153895) (lf 56628540153895)) (node (lf 1441185969646010400) (lf 8265123228703135580212) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1876069) (lf 1130507971886301232) (lf 1876069) (lf 1876069)) (node (lf 3326241) (lf 84669375315994) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548871) (lf 3424565) (lf 8191147090228696973344) (lf 548871)) (node (lf 3825606697) (lf 113258758045774) (lf 3825606697) (lf 3825606697)) (node (lf 109964384813188) (lf 963870381587464246) (lf 109964384813188) (lf 109964384813188)) (node (lf 9076870067985174806694) (lf 1022421581634715708) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1646745) (lf 3539301) (lf 828753596270444582) (lf 1646745)) (node (lf 12819194023) (lf 1135032458745249799) (lf 12819194023) (lf 12819194023)) (node (lf 113813078204559) (lf 1135032458745249868) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718439) (lf 7010501415318493364236) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 15033171975) (lf 882808888037507132) (lf 14161240211)) (node (lf 6936804533563976614036) (lf 138550948364346) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 138001326563388) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783959) (lf 7305793436785970806798) (lf 17114783959) (lf 17114783959))) (node (node (lf 12684894357) (lf 1035926879402246196) (lf 12684894357) (lf 12684894357)) (node (lf 9224227823600260169882) (lf 94563637755948) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025195727) (lf 124804905173018) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227907) (lf 140747421319188) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3375425) (lf 855771895499833376) (lf 1335435)) (node (lf 12550774955) (lf 117656804573268) (lf 12550774955) (lf 12550774955)) (node (lf 127008023044291) (lf 1080966172667117626) (lf 127008023044291) (lf 127008023044291)) (node (lf 909387) (lf 1022424880303865918) (lf 909387) (lf 909387))) (node (node (lf 11476885643) (lf 3457393) (lf 828759095439196208) (lf 11476885643)) (node (lf 11216124826914660876304) (lf 98967589650476) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53331750395921) (lf 9298167932724164952142) (lf 53331750395921) (lf 53331750395921)) (node (lf 1153054011731837104) (lf 8191201122429109239820) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 819738705199775878) (lf 819749699241558060) (lf 1153030369009254462) (lf 819738705199775878)) (node (lf 101717107957927) (lf 131955220676686) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792317210304249880) (lf 124803965845516) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140753998905528) (lf 6789077440436839301140) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 1335331) (lf 1008906381015384118) (lf 1335331) (lf 1335331)) (node (lf 139100906021037) (lf 9371954890327439704108) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338137) (lf 140752723378208) (lf 6510338137) (lf 6510338137)) (node (lf 3260685) (lf 6936804516513626652694) (lf 3260685) (lf 3260685)))) (node (node (node (lf 122887) (lf 3490125) (lf 972865487422292000) (lf 122887)) (node (lf 90673421238057828838834188) (lf 981902375437156438) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047094345) (lf 8412724206189379584058) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 140752723689542) (lf 2056395) (lf 2056395))) (node (node (lf 13892706443) (lf 3473789) (lf 891809488611885104) (lf 13892706443)) (node (lf 12550840499) (lf 12080218164) (lf 12550840499) (lf 12550840499)) (node (lf 981902380672499858) (lf 1135030259721961556) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023651) (lf 6493920524759159963662) (lf 2023651) (lf 2023651))) (node (node (lf 10268893333) (lf 981879285827190828) (lf 140750642348100) (lf 10268893333)) (node (lf 9076626847213796245654) (lf 138552827412566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331868826) (lf 846758100450377748) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609606910140) (lf 738671708118220820) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 99517413499043) (lf 963872583764852794) (lf 99517413499043) (lf 99517413499043)) (node (lf 139650796044470) (lf 1080962874132234292) (lf 139650796044470) (lf 139650796044470)) (node (lf 1153045214564909216) (lf 1022421580158320678) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227927) (lf 140747555340310) (lf 3227927) (lf 3227927)))) (node (node (node (lf 335897) (lf 3359067) (lf 846766895268331556) (lf 335897)) (node (lf 130303739076749) (lf 1080983766396960858) (lf 130303739076749) (lf 130303739076749)) (node (lf 981897982089117834) (lf 138546787287116) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177901) (lf 6789068428839538032652) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 12214902838) (lf 882806689014251576) (lf 10805715085)) (node (lf 93089501971846011145191444) (lf 119858981978166) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 52232641372183) (lf 9298167939321234718810) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072821) (lf 8191075022739054264334) (lf 2072821) (lf 2072821))) (node (node (lf 1270064576834265098) (lf 837768490630152197) (lf 17180721232) (lf 1270064576834265098)) (node (lf 833265998702641304) (lf 139653278580836) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1567320846489043020) (lf 1022420479572934678) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 9445881521099734106302) (lf 7969840197942238478356) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88859811120682653817520134) (lf 119852807847943) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1597507) (lf 9371927873127721943092) (lf 1597507) (lf 1597507)) (node (lf 107598382910851810972958756) (lf 1022435874480783408) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260709) (lf 6936714450018637217824) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286739) (lf 3178809) (lf 7010591498306157215776) (lf 286739)) (node (lf 11879653543) (lf 981897977524863054) (lf 11879653543) (lf 11879653543)) (node (lf 125357748953220) (lf 9298140897932261146678) (lf 125357748953220) (lf 125357748953220)) (node (lf 62129454243881) (lf 891816086956720188) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1006739467) (lf 3178857) (lf 1153024869840420902) (lf 1006739467)) (node (lf 855780697633505422) (lf 1144039658134208519) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1071978770998051014) (lf 1144046255204073548) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2089199) (lf 6494001588452941152268) (lf 2089199) (lf 2089199))) (node (node (lf 10182836929063844724740) (lf 15435874311) (lf 1153030368875036732) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 14362001484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1022401787203895308) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 1153029266276384782) (lf 16577650871) (lf 16577650871))) (node (node (lf 87971266199692) (lf 1144013270325116980) (lf 87971266199692) (lf 87971266199692)) (node (lf 8389107771) (lf 1080958476085723180) (lf 8389107771) (lf 8389107771)) (node (lf 140202833862863) (lf 1022413883174158368) (lf 140202833862863) (lf 140202833862863)) (node (lf 3514795) (lf 720658409120333846) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3178821) (lf 1153025968949411872) (lf 1597603)) (node (lf 1400971) (lf 125351037140997) (lf 1400971) (lf 1400971)) (node (lf 8486466154191170060422) (lf 8855364999165921312826) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 140752723623998) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887652990688889487364) (lf 3391859) (lf 846773492338098224) (lf 9887652990688889487364)) (node (lf 16174686377) (lf 113261241024556) (lf 16174686377) (lf 16174686377)) (node (lf 101553901283135817486237712) (lf 9372026966613175435342) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958563) (lf 1153025967607234572) (lf 958563) (lf 958563))) (node (node (lf 963870385950048390) (lf 94563100622853) (lf 8191327250706466537534) (lf 963870385950048390)) (node (lf 135802505339063) (lf 14630469716) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564384921) (lf 846754801915494414) (lf 14564384921) (lf 14564384921)) (node (lf 1007707) (lf 6493947549655459119124) (lf 1007707) (lf 1007707))) (node (node (lf 12013838499) (lf 1035927978779656246) (lf 12013838499) (lf 12013838499)) (node (lf 16980091061) (lf 9372080991117006307372) (lf 16980091061) (lf 16980091061)) (node (lf 53332690018337) (lf 846766896543399972) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211535) (lf 7010609507207108591638) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1171591) (lf 3244369) (lf 7969741127546529169444) (lf 1171591)) (node (lf 97318390292621) (lf 1080981565829988357) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270277) (lf 9372026955618059157562) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 17181728848) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731791) (lf 3408255) (lf 96764003221552) (lf 2214731791)) (node (lf 12282388643) (lf 119858847760436) (lf 12282388643) (lf 12282388643)) (node (lf 46734814781461) (lf 1144046255204073556) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056403) (lf 1153002877996924942) (lf 2056403) (lf 2056403))) (node (node (lf 10805780629) (lf 1026915279751708677) (lf 140750642544708) (lf 10805780629)) (node (lf 3825655861) (lf 126458467762266) (lf 3825655861) (lf 3825655861)) (node (lf 6510305365) (lf 1022424877485293588) (lf 6510305365) (lf 6510305365)) (node (lf 14093884496544902529086) (lf 7010555462912068419604) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125906229469349) (lf 1026922978548154426) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228325425) (lf 963869282075836468) (lf 4228325425) (lf 4228325425)) (node (lf 827491) (lf 1022435873809694758) (lf 827491) (lf 827491)) (node (lf 3162395) (lf 720660608143589402) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1187975) (lf 3342685) (lf 1153025969217847332) (lf 1187975)) (node (lf 8707655931444491223180) (lf 1026943869403299936) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162629) (lf 1026940568519524428) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135039063399366828) (lf 5903633720499123699724) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1204243) (lf 1089612) (lf 140749837041720) (lf 1204243)) (node (lf 93091568025198314593222676) (lf 131953610063926) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038389123694614) (lf 9371972930014716657754) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549813) (lf 1153012773601722382) (lf 16980549813) (lf 16980549813))) (node (node (lf 14698111115) (lf 98965106819124) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 138554572243056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690034767) (lf 124804636737558) (lf 53332690034767) (lf 53332690034767)) (node (lf 17249067261) (lf 7969849205141493235732) (lf 17249067261) (lf 17249067261))) (node (node (lf 12282290339) (lf 125353251864652) (lf 12282290339) (lf 12282290339)) (node (lf 14161584323) (lf 9298185932829023305780) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260004) (lf 140752723509296) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211559) (lf 738678306798600224) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3326265) (lf 1153022670414479392) (lf 1204357)) (node (lf 12416589993) (lf 1026933973798649934) (lf 12416589993) (lf 12416589993)) (node (lf 98530627489893313900199942) (lf 9371972910223507357750) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282128667113555558440) (lf 1022435875286089788) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1812062219) (lf 3309929) (lf 1153030367398641702) (lf 1812062219)) (node (lf 1071961176731336846) (lf 1135033558995271782) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1071978770998018190) (lf 8043744299713359953998) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577312605488510992464) (lf 7305703363693911605260) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147925139) (lf 16912523388) (lf 8191327249606954909756) (lf 12147925139)) (node (lf 34638441930775) (lf 15435874380) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076770979996205891734) (lf 1022413881831981068) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248985305) (lf 140747018469390) (lf 17248985305) (lf 17248985305))) (node (node (lf 103364831641740) (lf 100060658843653) (lf 103364831641740) (lf 103364831641740)) (node (lf 4094074925) (lf 1008900880974118956) (lf 4094074925) (lf 4094074925)) (node (lf 140202699579599) (lf 1022421579755667488) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211529) (lf 6936723451720333836310) (lf 3211529) (lf 3211529)))) (node (node (node (lf 172037) (lf 3293509) (lf 7969885240535582031904) (lf 172037)) (node (lf 33538124898317) (lf 131950455947348) (lf 33538124898317) (lf 33538124898317)) (node (lf 4899528773) (lf 1080966172667183162) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 1022435875822960708) (lf 1941707) (lf 1941707))) (node (node (lf 9887797121270329483268) (lf 3252619) (lf 1153024870511509552) (lf 9887797121270329483268)) (node (lf 1466419) (lf 123156845821996) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1080981565829988436) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 999876089399083020) (lf 811059) (lf 811059))) (node (node (lf 3825410071) (lf 927836090298646572) (lf 1153043563148984382) (lf 3825410071)) (node (lf 105015642841255) (lf 16107044948) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 124804100063246) (lf 1794139) (lf 1794139)) (node (lf 2056411) (lf 720657309608706068) (lf 2056411) (lf 2056411))) (node (node (lf 55528894308389) (lf 1144014369836744758) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341815) (lf 8412553066105004310580) (lf 4228341815) (lf 4228341815)) (node (lf 6510223393) (lf 124805576261668) (lf 6510223393) (lf 6510223393)) (node (lf 3178773) (lf 8191201127926667378710) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204807) (lf 3490133) (lf 7231916400593078714404) (lf 204807)) (node (lf 103915728511141) (lf 1008926172224684122) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214723) (lf 1026933971449659468) (lf 5302214723) (lf 5302214723)) (node (lf 8389501029) (lf 17181728872) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473613) (lf 1105925) (lf 140749300367408) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 131953475846196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972254741) (lf 9371927891819419615318) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056518695862450) (lf 7305586271203111387150) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563942553) (lf 1080958477495304236) (lf 140750776565830) (lf 14563942553)) (node (lf 11511025036863824265240) (lf 125359358771296) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389353557) (lf 124804502716436) (lf 8389353557) (lf 8389353557)) (node (lf 141304358953183) (lf 6936804515414115024916) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8412526037914533249156) (lf 1135009369739460666) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094107681) (lf 1144013269855010868) (lf 4094107681) (lf 4094107681)) (node (lf 1876195) (lf 846773493613166640) (lf 1876195) (lf 1876195)) (node (lf 3178785) (lf 828746999200677914) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1187973) (lf 3318163) (lf 90166933454884) (lf 1187973)) (node (lf 12819243179) (lf 1135030260460388448) (lf 12819243179) (lf 12819243179)) (node (lf 100344827885064449117683724) (lf 1144034160575987788) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211023) (lf 6125039685380314759180) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 1089620) (lf 855787288662622268) (lf 10134659219)) (node (lf 103915996995749) (lf 113262180548666) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881991) (lf 9371972933313251541088) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800631) (lf 1153018271159943182) (lf 8523800631) (lf 8523800631))) (node (node (lf 981886983751221386) (lf 963869285364187188) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559963) (lf 810742496027377708) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701903) (lf 140752723296278) (lf 69825498701903) (lf 69825498701903)) (node (lf 17249067233) (lf 1153029266679037972) (lf 17249067233) (lf 17249067233))) (node (node (lf 1384489) (lf 126452897726540) (lf 1384489) (lf 1384489)) (node (lf 8338874188302428700867) (lf 9372080995515052818484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 1022420481854636088) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375405) (lf 7969741125347505913888) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90119) (lf 3522861) (lf 7231916398394055458848) (lf 90119)) (node (lf 3288670245) (lf 138547525812300) (lf 3288670245) (lf 3288670245)) (node (lf 97926681115941660810297348) (lf 1080963973643862070) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720846534) (lf 124806918635576) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1384593) (lf 3424613) (lf 792724800862027814) (lf 1384593)) (node (lf 12819243151) (lf 1080989263820882020) (lf 12819243151) (lf 12819243151)) (node (lf 52232104501263) (lf 1144037459110920268) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114734831) (lf 720652911562194956) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013723795) (lf 14630838362) (lf 882808886426894396) (lf 12013723795)) (node (lf 134702591025317) (lf 125356808634426) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 9372026978707803340900) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023639) (lf 1153024868229808142) (lf 2023639) (lf 2023639))) (node (node (lf 12684845205) (lf 1026919680013271092) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150620029082) (lf 837764094328520748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12913153249393756520526) (lf 1022420479841370138) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 1157564759124345056) (lf 972858890352525332) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1335431) (lf 3506491) (lf 1153024869437767712) (lf 1335431)) (node (lf 3020251147) (lf 1135020364855738446) (lf 3020251147) (lf 3020251147)) (node (lf 127007083520195) (lf 981886979388571706) (lf 127007083520195) (lf 127007083520195)) (node (lf 1007725) (lf 140752723607612) (lf 1007725) (lf 1007725))) (node (node (lf 13624254603) (lf 3285391) (lf 7010591507102250238000) (lf 13624254603)) (node (lf 7583703085) (lf 1144046255808168048) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192783) (lf 8855419053356566134862) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663541484) (lf 828739302619283468) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10256777027746147745798) (lf 17046757502) (lf 140750105673788) (lf 10256777027746147745798)) (node (lf 93696104730989123407855638) (lf 117661569302606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103971162662587912732344344) (lf 124803965648908) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140753999134904) (lf 1153043559927758862) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 15100813465) (lf 100064618512438) (lf 15100813465) (lf 15100813465)) (node (lf 12685107381) (lf 9371927868729675431980) (lf 12685107381) (lf 12685107381)) (node (lf 1144037465621446862) (lf 1022435873407041568) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3178765) (lf 7305703369191469744150) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1351813) (lf 3260743) (lf 87967910199328) (lf 1351813)) (node (lf 90671650296583557193433100) (lf 139646433132551) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5973286981) (lf 8412697184591615311930) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 1022435875957178438) (lf 1958059) (lf 1958059))) (node (node (lf 1215980696489771014) (lf 3391869) (lf 8191237171017337569328) (lf 1215980696489771014)) (node (lf 3959840803) (lf 139649520484396) (lf 3959840803) (lf 3959840803)) (node (lf 14430134419) (lf 1135026961187029076) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 5534689832924518449166) (lf 2007267) (lf 2007267))) (node (node (lf 3825475609) (lf 963864887317676076) (lf 1153030369411907652) (lf 3825475609)) (node (lf 7010591510958326464662) (lf 125358687682646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 1022408384810631188) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153060609606975724) (lf 6789140490831622602772) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88255274414894044026257412) (lf 927843786880041018) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200551866551) (lf 981883680853688372) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345441441) (lf 1022418281623388198) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326229) (lf 8191246163922941165590) (lf 3326229) (lf 3326229)))) (node (node (node (lf 204817) (lf 3227993) (lf 828752496758816804) (lf 204817)) (node (lf 130304007577741) (lf 1035947769988956250) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893197963) (lf 125351037141068) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 5903624713299868942348) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731956877) (lf 9060384773) (lf 8191210153817619808312) (lf 9731956877)) (node (lf 33538930286613) (lf 113261912113206) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775720983) (lf 8412724223781565628506) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852564565) (lf 6493974567954688507918) (lf 7852564565) (lf 7852564565))) (node (node (lf 1270046982567772170) (lf 1144008872278605868) (lf 140751984590928) (lf 1270046982567772170)) (node (lf 12416639129) (lf 126459138850916) (lf 12416639129) (lf 12416639129)) (node (lf 8389304397) (lf 1022413882503069718) (lf 8389304397) (lf 8389304397)) (node (lf 140204310257855) (lf 7231970434992514236436) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 56628540137507) (lf 9060384844) (lf 56628540137507) (lf 56628540137507)) (node (lf 1441185969645944864) (lf 8412697181293080428596) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 57731139018789) (lf 1022424879364341808) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178789) (lf 140747823775770) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3473717) (lf 792721502327144480) (lf 155659)) (node (lf 7046832169) (lf 963883575726948357) (lf 7046832169) (lf 7046832169)) (node (lf 1026930679425286276) (lf 1144014369366638646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243941) (lf 1130507972691607612) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1646761) (lf 3359079) (lf 828753597881057318) (lf 1646761)) (node (lf 12819161231) (lf 1135032459483644004) (lf 12819161231) (lf 12819161231)) (node (lf 122609439694991) (lf 1144039658134208588) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040911055) (lf 738667310071709708) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 15033491552) (lf 1153029269363392572) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 139650460008506) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 1022395190134030348) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783927) (lf 882783597659455502) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684894349) (lf 1080962875541815348) (lf 12684894349) (lf 12684894349)) (node (lf 1548349) (lf 981879282807177260) (lf 1548349) (lf 1548349)) (node (lf 140202833862875) (lf 124804905369626) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260675) (lf 6493974572352735019030) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3408193) (lf 7969849211738563002400) (lf 1597579)) (node (lf 11611234443) (lf 119852807913477) (lf 11611234443) (lf 11611234443)) (node (lf 127008023109831) (lf 1135009369000869946) (lf 127008023109831) (lf 127008023109831)) (node (lf 909355) (lf 124807321092158) (lf 909355) (lf 909355))) (node (node (lf 13624369291) (lf 3482023) (lf 1153022671488221232) (lf 13624369291)) (node (lf 11879686313) (lf 100067101294636) (lf 11879686313) (lf 11879686313)) (node (lf 62127843418129) (lf 9371954909019137376334) (lf 62127843418129) (lf 62127843418129)) (node (lf 140753663541424) (lf 846753702739410956) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 963853893275631750) (lf 837764092583575557) (lf 972881979022901310) (lf 963853893275631750)) (node (lf 101717107957911) (lf 138552290541646) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509769) (lf 140752723214348) (lf 123709622509769) (lf 123709622509769)) (node (lf 140753864687800) (lf 6936651393026784149524) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 2617548835) (lf 1008906381149601846) (lf 2617548835) (lf 2617548835)) (node (lf 16980091067) (lf 9371972904725949218860) (lf 16980091067) (lf 16980091067)) (node (lf 6510338129) (lf 1022408385884373028) (lf 6510338129) (lf 6510338129)) (node (lf 3293453) (lf 828744800177422358) (lf 3293453) (lf 3293453)))) (node (node (node (lf 188423) (lf 3457359) (lf 1153040262600785952) (lf 188423)) (node (lf 90673421238059478307602444) (lf 1008923973201428566) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047159881) (lf 8855446063959214129210) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 124809065988176) (lf 1663147) (lf 1663147))) (node (node (lf 927820697673220230) (lf 3539325) (lf 8191246178216592326704) (lf 927820697673220230)) (node (lf 12148170915) (lf 113261777895476) (lf 12148170915) (lf 12148170915)) (node (lf 5973385299) (lf 1144037459110920276) (lf 5973385299) (lf 5973385299)) (node (lf 2023635) (lf 6789068429939049660430) (lf 2023635) (lf 2023635))) (node (node (lf 10805780631) (lf 1008900880973791237) (lf 972885278631592004) (lf 10805780631)) (node (lf 9076653869361651826838) (lf 139652339056726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331803290) (lf 1022420479438716948) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1139548161054703804) (lf 738671709728833556) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 125905692565667) (lf 981886982274367546) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228358201) (lf 1144013269854945332) (lf 4228358201) (lf 4228358201)) (node (lf 140752589668512) (lf 1022424878693253158) (lf 140752589668512) (lf 140752589668512)) (node (lf 3277079) (lf 1153043560464629782) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598041) (lf 3391835) (lf 7969840206738331500580) (lf 598041)) (node (lf 130304812884109) (lf 1135026961791287386) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388921925) (lf 139646433132620) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980484325) (lf 6936642381429482881036) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456909) (lf 12214919222) (lf 891813886658396216) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 123157516910646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 9371954915616207143002) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007269) (lf 720654012684435470) (lf 2007269) (lf 2007269))) (node (node (lf 12550627475) (lf 98961147199493) (lf 140751984722008) (lf 12550627475)) (node (lf 1531963) (lf 131956831289446) (lf 1531963) (lf 1531963)) (node (lf 1567320846488993868) (lf 1022421579084578838) (lf 1567320846488993868) (lf 1567320846488993868)) (node (lf 9445881521099733975230) (lf 846758100785922068) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10847144912192706764806) (lf 123151745384455) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4765294659) (lf 8412724202890844700724) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 1022439173015715888) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309861) (lf 7010501426313609642016) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548883) (lf 3227961) (lf 828750297735561248) (lf 548883)) (node (lf 12416524455) (lf 1008919575289135182) (lf 12416524455) (lf 12416524455)) (node (lf 1630279) (lf 9371927874227233570870) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 103360737443900) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812045835) (lf 3211625) (lf 855775194034716710) (lf 1812045835)) (node (lf 1071961176731369638) (lf 1144039658738401380) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 999912930287337614) (lf 1144052852273938508) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1958095) (lf 6936768482219049484300) (lf 1958095) (lf 1958095))) (node (node (lf 10182981044251920580612) (lf 15436144742) (lf 972880879511273532) (lf 10182981044251920580612)) (node (lf 9002857885867424645268) (lf 14630469708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 1022405085738827788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249001689) (lf 1153030365788028942) (lf 17249001689) (lf 17249001689))) (node (node (lf 103364831690900) (lf 1144013269854748679) (lf 103364831690900) (lf 103364831690900)) (node (lf 33539064504365) (lf 1135001672419475500) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245099727) (lf 1022418281220735008) (lf 122610245099727) (lf 122610245099727)) (node (lf 3547567) (lf 7969714098252183502870) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 882793493264105504) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 125351037140999) (lf 12550758563) (lf 12550758563)) (node (lf 8486466157489772093574) (lf 963872580610719802) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 140754334236734) (lf 1958125) (lf 1958125))) (node (node (lf 9887797105876965343236) (lf 3424627) (lf 7969840213335401267248) (lf 9887797105876965343236)) (node (lf 16174686353) (lf 11543412780) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461298454544) (lf 1008923970718318676) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958515) (lf 882782498147827724) (lf 958515) (lf 958515))) (node (node (lf 1253401) (lf 94566926090284) (lf 972881980096708670) (lf 1253401)) (node (lf 101717107859607) (lf 15033172052) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 1022424877082640398) (lf 15101272265) (lf 15101272265)) (node (lf 1007675) (lf 6493974571253223391252) (lf 1007675) (lf 1007675))) (node (node (lf 12013854883) (lf 1080963975053443126) (lf 12013854883) (lf 12013854883)) (node (lf 16980091053) (lf 819754093865517108) (lf 16980091053) (lf 16980091053)) (node (lf 53332689952801) (lf 1022420480512458788) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244303) (lf 7305757412386998288406) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1237127) (lf 3260753) (lf 6789194542823244169252) (lf 1237127)) (node (lf 103915460059301) (lf 1080981567239487574) (lf 103915460059301) (lf 103915460059301)) (node (lf 118760746303684) (lf 9372080998813587701818) (lf 118760746303684) (lf 118760746303684)) (node (lf 8389533805) (lf 1022439175700070488) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288473615) (lf 3441023) (lf 140749300170800) (lf 3288473615)) (node (lf 12282388627) (lf 123157382692916) (lf 12282388627) (lf 12282388627)) (node (lf 5973385285) (lf 1144052852273938516) (lf 5973385285) (lf 5973385285)) (node (lf 1859795) (lf 5903633721598635327502) (lf 1859795) (lf 1859795))) (node (node (lf 12416393365) (lf 1026915281966759980) (lf 972886377069412422) (lf 12416393365)) (node (lf 31339772813353) (lf 131956025983066) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510305357) (lf 124804502519828) (lf 6510305357) (lf 6510305357)) (node (lf 14093884496544902398014) (lf 792714903646765076) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125906229502117) (lf 1080966172666970117) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228325409) (lf 1026919677798547508) (lf 4228325409) (lf 4228325409)) (node (lf 843875) (lf 124805710676006) (lf 843875) (lf 843875)) (node (lf 3195163) (lf 792718202181648410) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1253511) (lf 3162463) (lf 882795692287361060) (lf 1253511)) (node (lf 8707709976289488486540) (lf 1035951068658057312) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 1035947767908483148) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 6936651388628737638412) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 1105996) (lf 999900279326097464) (lf 1543675923)) (node (lf 103916265447603) (lf 138550679928886) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610110882003) (lf 9371981937213971415130) (lf 122610110882003) (lf 122610110882003)) (node (lf 16443547829) (lf 792711605111881742) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698373275) (lf 927840488345157684) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 139654083887216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701915) (lf 1022435872735952918) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304359002353) (lf 1153025968144105492) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15503515811) (lf 125351037075463) (lf 15503515811) (lf 15503515811)) (node (lf 13624729795) (lf 9371972909123995729972) (lf 13624729795) (lf 13624729795)) (node (lf 1099004218327990436) (lf 140749300523056) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227943) (lf 6789149504627947126816) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 7010609512704666730528) (lf 1335429)) (node (lf 828759099802173604) (lf 1035941173053407310) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 98531217785703672605851654) (lf 9371981917422762115126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960348811304) (lf 999902478013808700) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2885804043) (lf 3342697) (lf 999890383050244134) (lf 2885804043)) (node (lf 1071961176328683662) (lf 1144040758250029158) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092016033906830) (lf 8265105228598277226574) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510992432) (lf 792710505600253964) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12147957909) (lf 16912449543) (lf 972880880585080892) (lf 12147957909)) (node (lf 31339772698647) (lf 16107044940) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 1022418279878557708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248985273) (lf 8191327224318187470862) (lf 17248985273) (lf 17248985273))) (node (node (lf 1318945) (lf 100064484229174) (lf 1318945) (lf 1318945)) (node (lf 8389107765) (lf 1080958476085788716) (lf 8389107765) (lf 8389107765)) (node (lf 9371954918371161194702) (lf 1130507970812559392) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3227913) (lf 7305658333195195957270) (lf 3227913) (lf 3227913)))) (node (node (node (lf 303109) (lf 3342661) (lf 891800694129475616) (lf 303109)) (node (lf 33538393350181) (lf 138546787287047) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436416071) (lf 1135009369000935482) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 1022439174357893188) (lf 1941675) (lf 1941675))) (node (node (lf 9731940491) (lf 3449251) (lf 855780691592855600) (lf 9731940491)) (node (lf 3691421747) (lf 125355869110316) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 1135024762163740756) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 76972793921548) (lf 679987) (lf 679987))) (node (node (lf 5972893719) (lf 94563637493765) (lf 140750239891518) (lf 5972893719)) (node (lf 105015642841239) (lf 16912449620) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087579) (lf 140752723230734) (lf 6376087579) (lf 6376087579)) (node (lf 2056379) (lf 7969714097152671875092) (lf 2056379) (lf 2056379))) (node (node (lf 55528894341157) (lf 1144014369970962486) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341883) (lf 9297996781644673400884) (lf 8523341883) (lf 8523341883)) (node (lf 53332287299617) (lf 1022435873675477028) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195157) (lf 1153024868766679062) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335879) (lf 3424599) (lf 8191147092427720228900) (lf 335879)) (node (lf 97318390243469) (lf 1008926172358901850) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107553867) (lf 1144027563506122828) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 5903597691702104670220) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957261) (lf 94567060045829) (lf 7010609525898806263864) (lf 5435957261)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (node (lf 5704818709) (lf 8412724221582542372950) (lf 5704818709) (lf 5704818709)) (node (lf 2007157) (lf 675618014800035854) (lf 2007157) (lf 2007157))) (node (node (lf 14564139161) (lf 1135001673023848492) (lf 8191327255104513048646) (lf 14564139161)) (node (lf 101717107974313) (lf 126458870415456) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389353549) (lf 140752723279892) (lf 8389353549) (lf 8389353549)) (node (lf 141304358953151) (lf 7010591491709087449108) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8412526040113556504708) (lf 1144016568994218042) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094042145) (lf 8043744285419708792884) (lf 4094042145) (lf 4094042145)) (node (lf 1892579) (lf 1022420481317765168) (lf 1892579) (lf 1892579)) (node (lf 3211553) (lf 7010609509406131847194) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1253509) (lf 3342687) (lf 140748494864420) (lf 1253509)) (node (lf 11879669903) (lf 1144037459110920197) (lf 11879669903) (lf 11879669903)) (node (lf 1695823) (lf 1026943867054456908) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 6493974566855176880140) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403094675) (lf 1106004) (lf 7969849227131725791292) (lf 10403094675)) (node (lf 103915996995733) (lf 12482936890) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653084887) (lf 9371981940512506298464) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 828740402130911246) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805797013) (lf 981883683873701940) (lf 10805797013) (lf 10805797013)) (node (lf 103916399648923) (lf 9297969755648862617644) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909938767) (lf 1022405086678351898) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304358904033) (lf 8191246162823429537812) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 2751782949) (lf 131948912148485) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 837769591349788726) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1022421581366280248) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391789) (lf 747685506053357600) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p34949 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ace2ee86ef0be54ac64578888a55f19fc2fe479f917a1e7c03947e590b2069441587e4a55b12dc93dd27b00e54a0e039928303814aae370865d0baa0c4c18881bb071e17ac3a192a9910e22fc46552a7a53214aa952c8630f9323043e452a38a720242946c15b251922d646488b50d811e863d08072a52f069494b87cc99db333408b8ce390ca1efe46187be99bb157c6434ccd888e14b2663c073016a330e948879c994b15646524ca99986159c6394ca58abe15746324ca381ee049a64fcc9f0ae615d42bb8ca2993f327c657857f19c5327e2c08583193d3276652858519b1321666e8579195131ee2bd857d193931b663d8c6d190a156c6664c6d8aaa155c6364c7b99da31ec2b08cc6a3db054c09647a9a3da1ea224fc435093d4a8602a80590531204e45f8812a53f1cec39f83cca53b1ba445bc8bf116e1b02433c8bd10cd4a6e3ee87b391821eca94cc867252f22f43f05295879a0a5a600c3bf07823002949c8532523230c3d4528f82ba4a360788090a5171554520528987260e444b181d713254a1e32186a6977b0e7c1ca8bbca50b057c3934a6594ca298c04852838fd21e72940c2b30771105602484148f431e8408b88a70f8549fe29691f780e647dc434527ba4f61e7a93ec86724f722f442a52798572024293bc055053d1fae45e87eaa4eb460c1f1527382be0242938c22507360dda937c2b324db1a2c14d526b89860fe4218526986a20d240828151025d497639e854f0a9a191492e5267a4a6154432884cb099208bc1158036a3130eac8c452258e761a54912526581e206aa42fc8bf10bd498e4198828912722bc44952018e6e0f0c9005261885e181a468c8d1103e1d5639987550d760dca92fd1a7118949763678772a4b71cdc1de9200a43b1cfc1e486950ca2151c2358469243a0e32901c5d72405496637c867f0ea5495e0fc8298a4ab03ac067521d85b24872929c6490dae1542928c41b0bf9488639f917d071645fc16c82db24411f5646087d4a49f47dc039517d8e7e193c11b823922f9205e45e8816903721f440d44f1898213c23ccc7990ff9229633d87528c6b229431a524d8d0e1daa916c66d08ca48b2925c68b052d49263a586c90a95491e386876aa48b1cc437d8756a43f1cfc36d82d905b6487c2a948c78e7e231c2a652438e7e05dc2a7854d0c9e231e36d838c8f271e4c463524189461a8291fc2330ca148f639f823307921a543b986d1071948ee39f823307921a541c286d10ee521b6469886c8eb31ccc3ac5239885e45e291bc6830eb1467639f919ca46b0f9c919c8c7119220ba918c6fd0ead48be08281348a3f149427845198a3e1b3c28c522d8d121942915c46708c600da914d205244f1ccc37c867f0ea918062eb8600a44b0f243b6522387961db2450c2130be921c63cc88a10c691e563ca887090df2324437522188d6487e2348036a43b0b6c01b521b854e1a7a90cc60f0bfd224644888d6a42f17842f18036a42b1bec2c28752a427231c46488aaa4234604454520f8cf648363998754a4170a9c35052098bba1bcc33785f4a40f177433891cea40b47fc4684891917e2242451c8a30c69480e20d860090c3224c4578860a4030b141b944ef897a13ba3a9c7330ea547fe46988c4a3fb1a440fd51fb81fa04828fcc691236d47de45387a0a3eb0b5c36e8109069547ce1f88432a3e3011c10981b103b90c5e199836c861b0c343658316a3df1efc8f6c8c30fbd05b6261854c82d705b4007816aa3d7040c08086dca3d30b341c251e7825a1c5409751e585960d2a8bcc71322f1478e36886db0a2d13fe27b84ff0db947868f090010422403a8f0c20d041e406a8efc04502ae02428eec5df0c0619428edc1b103b6076437b8310a3b306c40ed51d78de20c42207c5dd0bc2103a815d02b088640ca8ead1cf0ca21cf40be51d3842a084c13951d1a3a240e422290468917122c1fb8430a3a311342249036a39f1cfc1168650a38f08a48e351cd8026000426f84029fd7083c1058feaa3970044000823f0381472602c82170121143e34a83cc8a13143c28486dca38f1a4414c5053a0a61a6c82451c584c60aea8e1c5df0e761c2c36e51c186da46fe3788314a37b05fc0c18314a377062c0c783148fd3230c3f451b7842646da8dcc15b035546de02c81b103f546d60098007000201cc20e879b1083230442051b38e7219bc3798748a36323143cc881f11660dcc31886c08c4b189431486c106e646be45b88bf1045465e39e858d232d46b6042853aa35712f429284eea3531a5c24f51a791a6207a8bdd17b0aa5469687c8ea908ee43f28c6c5d50dd219848c651a3859a0c528d0c7390ce60edc3768748a33f17742f9519d870e0e24365863f0e9d466e3e688bd0f6d20c638a86dc8f2f1e5c418519988aa1c922cbc73d0986165c8cbc4650a95465639e84c30b2e11942a9518f8dca19941d18742a3171ccc8ca48218e66463c3cc88c5231620843c988d5232b1d5c3ac86b30c461d0a8c5c3750d6e462a8c9c8d523232324410518f8e66207c46883750d761d5a8c6c1bf0bdd462e1bb86290e8546261168388a30f18d446a88a39192228a8c2c3f108a21bbc2085183905a460646988d0a2ff154436d838aa2fb15448bdc4c9099600da8bcc5df0d2207e4306517787ee10e28bac70f0ee545ce042808b0575) (ReplayFast.packedGroup 6 0x491a3b8c6950ee14abe3499246a55b1a4c2ca876aa55708640f0528d8dda1c9a944c0e9012149c62c592698986152a933c4010bd149462748fd0a4931c0c918c6930ed5125e3228496a4470fc421a521d8dd24bc28edc0532559472e01d92bca38b1cc4955517f8e7a499a8bdc2332439328e2ee92fa893f008c24f48d391a249a2464c73d22f5189e02391da8c4b189c31245f38bba17ca461c6ff24a1230639e9248917f0e5494448bd8e7e45fa45dc5d7261522e639d92229167013c65148af8bae4aba456c21d2519229e39b9270862f054418b489f8e6648c244dc2072395226607791c486ef1cdc1bb45e98baa17a208ac03d022917f62eb85fc838f00fc0e341c3807e070a0e2c03f0389070601f81c0880b010420244038082100a203c041080d02e601d80b8817700ec05d40b5807602d205bc03b016d02f601d80bc8253013c0944127809e049a092c04f0249046601e8118818f013406340c9809a03220f5c05103d507b602881ec83d301440f4411b807a046a204c0410811072601f81c883df01440f74117807a045a20fc053083d10860298420883b014c20e442380a6108a3abc7330ead17fe2eb85fe8fff23243ff4885919222123d1c8d30f45223e469888e8033229c00c483b914e20ea3f6c8a70fd91eb645387ac9103229c44d47b9914e1ee242bc8a710ad211e45388468f1b22f43c64845917a226241cc8bd10711fde45e87f68f9b22f43e647c1917a1f02419c8bd108920464198810900f20cc403485d91022172426c881109918d64578634910f22bc456480d917e203242dc8bf10b521fe45f8886905720ac43f4875905621d241fc82b107d2276415889e90d720ac435485990562162425c82b109521f643e889c901321f440447f990fa1fe23f7c87d0fdd1e2e461878a90e7230c4394837918620da3ebc8c30fad1e26460878890ef230443b47f391821fca360c8bb0d811e9645c86c08f4722cc36040738f4a01ca3cec7a300e51e6e3ce80728f1f1e6c03940198f1e00623c8c79100311e363c680188f171e2c00c531f91b61d6a90cc6790bae486291bc733246d0dce39b837286eb1cdc1ba43798e6e0de23adc7330eb5150639a85408bd717542f545ed8baa17b22f7c5d50bdd4c2602d93088157015405551ed80ae47b2975c73b25d54ae639d92b8a4ab015492a526b80b649aa8c4c73f231149be114926ea49b1cec92652478e76491a8f3c05723cd47f602c91fc9143177445051fb808a47ea8f9c05b23e548be02b922ea42b1a0c90a416d8e7a05b28f4c73f23d1122e02d848aa3b3084c8ec41fb80b207ea21ac05b086910e602d84388867016c219443180b610c221bc05b086d45de02d91768edf1cec3b7476d8e761db23b8c73b0ee11dae39d876a8ee71cec3b951758e7645d20edc04703b5153e39e854e8a9b1cf42a6438d8e7e0e322a9c73d0aa5152e39e854a8aa31cf42a8474b8e721d2a0dcc5e303710ff62f083fc8c1b177c306412f80ae04ba098c057026104d602b81348267015c09940cf80aa033a062c043018904860228120825b015c09645f58bba17d22fbc5dd0bed182e2ef860a8c13177c30446078bbe181a0ecc04703b1078602381e083bb011c0ee41df808e077a206c0490819104e02484128823012420843858e7e0e121c3c73f070d0e2639f838887171cfc1c5518f8e62463a2fcc5dd0bf11d3e39c874e8e9b1ce43a647498e721d223a3c7390e8d3dfe0238f7ea63b19a495952c78cda4b1a929c73d24a5103e024840ea30b01248c24e93848608fc74947898f12006298dc5c30a754ab621f92aca63301cc08a87bf0f394c5e21a85e107f21b7298ac6dd021e4c42989c64b047208dc36e84c5898a131c01b53118c964c42676c145008233b2988c6490162485a987d02721c60f8485e530d833a065c05180c4a61719fc2ff530987ee10ca983c6c70d9a1c92055c0ab019d47fe2ef81f923fd4c1637785dd0bea1c9c10d92f2a6071bbc39253018cc206fc12452ff96c615dc5ac52fd8e0e1a24930c5df24c11cbe397805b0a314bee2f1864b03ba09d2966c3672599426e84d91548be71bbc8cc85f2893f00bc233849e8e5f1c1c28c851b07f210ca396c72d0d861cba97cc5d3254714dc95152f782a6054439452f58da21b2c979c7250e4e057c1b652cd86ca02427f9cff31e820ba480c4f7f80f2009c0ee4ed39f023b4c2418f7e91a3015c02c8350905320a441992cc903f1cc446847998f32207a978c80b05de0d4c39352ef8dc219743a1c7310e854bb62ef91fea5d71c0c95c52e98d161a9a973c3c1077e266a972c70324494b8e4078803915e200a970d0731ee20ba487152df8b8606aa96ec045008e353c6db82e91bf94b6e1d392d9808a011c95bc6f1234547fe38292b684a7094c32848d18e8647fc46852d7a5ae440a427c8af109d4b5e2f390f8a5ab16043a952d3808a010c0ce52d1919e1e5c1f152298e6248a43a14ced89ba33b28a3c4f90db9426e84d85fb228d4b3e16e86dca5831bc496052cd91b6489a965c2ef11132224457880ea59308941c9925aa58f010c02382b3045209d2962c887117e2002961c2bf06aa0c928d7d1af0d814b06022804705960d8c18952bf83fe375a661ccc300e54af60398cc301794aee34486a6a5731a1c3b652b78d0a182295ad1a71059)) (q (ReplayFast.packedGroup 6 0x6dca6d81faa9cf085410b94e59dfa0f8478054e18fbe1efc08a54df80a23bd4a7094df29c7054439654e1868a0cdc39454df826200c439694dd842e07eaa6dc6050e4950de8f39437025947ee0a691faa9b306c40ec54d7a3e21822a6ac2d9046e0e12756cead20e2090485c54d38e321c7c36e521f8db6487a11cc64f046e08e446454d18dfa4832a67c21b03c1533634286a6a9971ee43ed53af8cd60ea49d754c9a6aa1d4a358c1bf10211abe35886370d5d230e2eb88c2a98f053c09754c58db615148be838ca9874d74909921a8f470afc38087a2a98343041e990b8a97f402481683d5202d487e2a9846b243d52f62618516a97710bc3888516a5ab1bec96a54b98a8a48829dbc7090e7e4edaa5bd26311b64832a5ac58b02d952ce2328494a9630f0490654af8c1e19e490d54ad85a247ac18a54aba41a18bc1b954a9854e0922a53c7110c0d52961698384a437196c90d4811a7fe0afc4085199a3321052a51c58f0ed5528633d83bf2815527e20d92150b0a23644278488a93b4ad41f1549b8e761c3ca4cc2cb0db9525e15383e2a92b08941b94885910a22aaa49c2d1023a0c42a48c60f0bd1523e367872aa91b1c241b191e4a9171b941cc8742a91348443a953898ce24e22a43c1510e421c6c3048337290b04c4a41c109020e1b72a40c017001e120c064841d0f77212c3dd547f846207dca3ec691052d51ee018814f03ea04b2a3cc1530a0a04baa3bc0f702311f9607187e5096551d616782d506d9517621e83ef022e517420154738bf607aaa38c7e1034951be01d80df0f1d51b606d803b009e03dc3d0546b860a048224ec84b0fa5125e24b849c90131a343b942ad8f3a202415647e7a88a1f9aa34c403107e1ec2a33c08f011614eaa32c12528c700540f45461a8ba045aa2fc7ab016d517641f87c6a8b71a6c8b854598f4e1ecc063545788861e7aa2ac6570dca0e7c3a1545385964ff2a28c7130d2207e4304544f8c7a193c139544d8ce6512e37a874e869f082401f804f027a493a1a3c34f0da20d1aa24c0290819511e34b849a8f4b224c3d254458fe607aa9fcc0e727f1510e08586dca88303dc08b543f836a07723e2c06f00d601c40e087ef0f8a1ebca1ec115001e02d2a18c06f00d6004400a9430a8771bbc2fa543986760cbc36e543786821b72a1ac7ef0f5d50ce3d580b4a86302d4a17d3cf022d50b607c811690f71ee443d542b8f9650a63df8116a84f003c05b542581ee508e08b87bd0f9222caa0dc1ed0fe61f9a815c7ef0f8940a621d903320561124a0d9028a8330254a0c5421a5221ed2a0fc6710ca209642fa541d822a4f54093541b87e21032a0cc0c9282e1ed23ecc0fb02d2049c3e687d8a82f4a4405b5415812e02d4a09c1690faa1e9aa08c0a101ce033a3aad181234e1d52a07c82f105a46448c08754a81b1b64366834ca8171cdca048635104a23643aa54098d721af4a03d20d280b464c1b9540384320772a00c21b03b54ffe15f835505dd4ff63848348a7f703c48dc4bbf977e0e4c5bf53f9814203129fbc4c30a354fd626686dca7e71aec1b953f181f604929f7c0d701aa40229f6c09d01914fae07180d91dcd3d2e01e8041007e3d2a9f4c4db022d4f9e1998132a7cb1e7443e8620a7c719943718742a7c320ac3e9522388a2488a9efc1af03814f7612f81daa7b735741758dc096f70e841ca839f16f50e261168388a7970b4c9e55289a5120a6a9ecc14f02654f5e08a93d58f7e1f2a9e9c2d306954e5e1199396a7a3082c927465f8cbe4e729e7c7ad0f854f36160839106e94f2e1e293c984660e329e3d24f10d214a29e2c6ed0e494eb638493aca787041409753c186aa0afc19353bf86c64ec29dec22d07560e1261acc35094230b29ddc70f078e1db29dcc6730e914ede16986dca75b1bc49d652618d1e1c4493053b5837e1ba42f553b38d761d6a9d8c2cb23ad4ebe37a874891731c3c34a88b8a75b0d8c39453ab85960d8c18753a9845209da9d3c22905354e961148650a747036c05e53a1837e0bba9cfc69507921dca9cec4010bdd4e6e0eb8314a7330e9c1669366a72f0e9c8f44bd3979a12845e9539586fe1b72996c6f726594e4e989838aa7231c4436e538f8dee467a9c6c0a1006d4e2e0a6812ca713075c2fa451f897a147a9c3c64f04ed4e161628374a707054c099481190221b029c0c2cd06214cf61d5933ca6ff09ac328537d829e04b29bdc1d726f319c42fc537782ee48829bac67326e70edc3a75371872608941bb536f8d2e19429b6c37d07994dae1168384a6d30b3436e536784660e2a93dd27b09694d9611691e8a6c7073413953618e0a4d4a9afc3f508194d7633283a10e854d6e37588b6a6b3464c3ab5357882e181a9aad2050e854d4e3488606a6a306d40ec534f87e210c29a6c74324be0dd29a5c68d0e16114c30353498352174a820d0492082120c77853478de20db29a2c403107e01ca9a1c66f0de61d1a9a0c3af07994c9e3379326a67f0544096533d845a0e2a99dc3a707154ce68b99337843a0db299ac79d26671fe40f4533185360a7411881faa65f08143cf504d84660e127fecffd0bf64132933c65f24cd4cb60eb830ea6571e2c3da532982521f243c753278de6467a992c3af0e954c8e0549254a64302a4067530b8c7a1d1a97dc69525e31c0c3b552bd8d2a) (q (ReplayFast.packedGroup 6 0x9c431f827a893b1274210542982ba5632294c5292852219251bca370a4d57a60fd91fd0c0d5386a7081a4abcf076430181dcabcb025406355e380660fb409784e3083957861f895df88a21032aeec4550a7521ee06c84850b5e14fc064887b0b11576e06f8477016d576606f95d788f202daaeac097016d56f60a095bcab6b21544298833252256d4ae9c43f0839574629f8b50a52f04ec94b8126ab9f0574ae6c0e90355552609c942b2a91572e19b95c9842e0db2ae3c4852831571604a80d30191570e33486a8ab83520c09752eb8ef64baaadfc453086156f607b91eeab7713b420e55b981fa04baadbc33506561b72493d291106e56da491c92712460242adbc47b080656d600980b6a8af014ca2b55b3803a009404855b1836a0b72ad7c01b00460242183c30705f21b72ad6c43f090212caa1ed291287956ae23d80b6ab530214043832b05ee0db2ad3c7070e0a10d2ad2c05307de4d12ad1c2f903b90c2609082fb06121b72ad0c3f1244610c4acfc68f0c1156760a0942c814b02940538650ab371404ac75599890a0322a6cc21329b1565e24180c8ab2b021c04780c5005e10323d0c03d0f41564e01e814508961e82ac8c09508ee02e2ac7c1532785563602180ed0121562e3ec816900ce1f6c3d680b6a89b1a4c3b952af8b3a4e7a654c3bf044a1d52652c59d255d31b637e83c106aa49d490643b387665132631c3f50825124e2498c6d1952158c2b28c6289273294636448d891a124c328427f84fe0a2c328558981f2561e26f945ca86b13a409340bb817650d49ef424f81f20ba408a4247848e18a412752998b76136c0d292990a4d56160a98501025d560e02884430bf61e743fc81ecab0300d40ee557f807e04fc027844f27a155f609d80fb252e0492abdc0f92af3051426d8ce3822e338c29355778a1604240975575891e02aaab9c10523d955c62488430a35b02248d6556f83fe06bc0e2556d843617d2ab5c4912641509609c9424800b211c9278005083955a6a288436a3df06948f78116aacf1144248934eaacb027406351d3a3a60a041a581fa9bbf55946ef83e11bf955961ee83df1bb5558e1ee83d31bfd55860549216aaab192caaa555f86c65462aaec05700b25032aadd55b161e0ef457c555b877e0f04571555995960efc570553baa7636cc6fe82eb1a95555e06a8d38a6e719cc3639372aaab09e4a018276aaa71a6c6d255519a8605146d3554f88ee037c05e554d85ce050c08a554b8272552607b8124aa8f0a1c69b55398bce36daa9ad5351c82111472952bfaa724afc6e0554585d64f7aaa1c14902823562aa0c047008609e2a9fc0970169500e2ee85e3280554f618f8bb6aa7754ec6a782e51a8954ee17382e91b6d54e610582051b5d54de020803f1b7154d622684491c754a0e0d79282aa6711dc8e5552daa5a1e6aa98c0db01c6349aa97c79f0f361eaca1ec7bf287954b63df811aaa5700f40208d54aa530c14a8c4d3380a2013469955278d360ab26e2cdc51be208046eb4dc5841e08146e2550588a65412a92c7cf024d548e07c8cecaa4318d44128378aa3f049c95285268f531ea40d2551d890249eaa8dc43f0f3554662ee85e329dd545e2f38da0aa2b0f846f755138276049aa88c053009e35caa87c6cd0db2177c2f181fb07960d2aa80d50d2a02369aa86c5bd0b76393aa85c4ab080238eaa84cda109ba369aa83c87d0f3954162ef85e109fa10d2a81c60f1cb954062dc8da4a9d30114a7454ff9b8235741748e06a9fb01cc41f8408a9f717742ef8cd119aa183c66954f991aa46441ba54f79c0e0f846f854f59b66179c7004a778bba177c53b8a750c1e29e2a79d1f1052d53c62c28b2aa9df086c0ee54ed8dd2179c1774c9d8ea2327c64e4e579b2e36441748d429af3392472b84e91af153ae15986a8a9d303fc0519216a9cf1ddc92654d78de61d3a9c4c17502e200da95ac3bd25924ad41f351f78dee4e22030c04f00c23b8a8fad1f70a4d350631b863f053528fe0db82dc907747c4a6c86038ce2467a08cc1530a0a04c2030cd410de2014477a8061066e3c046a080531e2e47ec76a91850dde3c548f891f51e5101866a080531e2e01848c28f1480c3539c76a80531e2e180c2828f230a223c9c2718d4100a23bd426e80610232535c2f291f11de6179c79441198b663c72030c4dd09c60034004805d00c20b7c37a8119147e1f0c3e3883b10d6100c2b28526a9cf350437891faa9c70fc420854d7801a01740308527080e28de41d88688c0735040288ef51e52539c7918a37011a023c098803101fa180c0fd4a37a9ce3c8c7948a3729c604c251bcd4100a63c5c01980fd086a180e76a80531e2e014477a86030d861bc48c286ef29ae3c5477984dd0bce28daa73c0531e2e014477a8f291a82054c09880fd0de2461439086ef1daa3c5478091f123eb3bcc17485e7131135060288ef500a63c5c6a08d3f23ea054c282845329ce04c401994830c0a10d2a73c345066e1c9aa6fc465093547d6a6f8ef100a23bd40298f1723ea536c0288ef500a63c5c6a08d3f26fa00cc018810703f614540478434a3eb537c778814f00a23bd40298f171a8234fc1a1834506820cdc8fa8515025d537e0298f171a8234fca73851529be014c78b805129b63bd228ac50d0a2a1b72a73c0511dea539c0298f170682) (ReplayFast.packedGroup 6 0x5bc62c594bcaddf0b5c01b56ed82c20de2b75c7130c155b9633e96e4add31a5c2328650adcf1c4c0fc834cadcb128c34e549d87265274b3156e3a7f20652b70c6ff116d5b7e3f78790ad070b3cb4156dd8d1a1c2c30456db81fe0482b41c22b2d055b6615392b4adaf0a9c1f356d58c9a510c328823502f95a66b4c817cada7011c0218270a2eb1a541e5917488e311c43504c8d8cb2195464656d1806605f2b67cb0d07262b129cdc6f727355b3607780c4ad9706141828270ad930fcc2365365874a4d92920c67d24815b1e2a6854f0db6193c1c54f7589be3dd29e4c6cf0aa5429e1e493c8a02b437c85383df20295b1626f8f62ad87221434f56c187e6104ab5fc455082158aeb15838aad7b1c14304530d833a03bc98656bb83a200dab12c3c52c495ae61538ac6ad37467cb4d840cad6f0fcc20656b580e6216425956b38dde4d84af085f6ad2b1e0cb4a56b182b20482216c05b085a00dab0dc39d2c355abe3228552ad5b476414b829f243f086490f4d0b8c1e342ab55c6550c1e52bc44293b4ad530a5c14a869726415a9e0a9812ead4b07e4a3e56a385760a6ab50c3fb0999231e463864f0a9d495614b9255053d5a7e8f191ed0a4149de02c9276ad3b07d414c569b811e07642fa500ba16e0f4c805424b8cb6092ab4cc02f09995a5e39a84bf1169487e07582ba847308e490f838c82f70b4c9e584c302f6132446981f5006d5a563be8b78ad270f04a68536384564d8ab48c151025d47a611991e8a57b164c95e568f8dfa46048d3920d0c5e496ab46c23103ea06e21bbd2ef118a469c8c086e10cba4d341bb86bb0c5e4832b45c65d0dc217aab44d685271215342a784cb2d0f11ac01b5685899211a42a55683839a06e2b40c2cd267959fe234846b271200dcb3ec11d032d548639b9520acf70e4432a96770f32598ab1bc67b073a0a9c63653bba776191cb1b56798efa1c0c3b65677837e59d611294a8ace70e543a188c5234e0efc37e925b0c5e4d52a03c8c50c5e501ab38c2290cda1942b37c17705a60e2a460c74d0c7a2302b36c807119d4d569aa920cacc70b041cb9494a7271cfc9c951878e66461a326c64d2cc5598632b9660ac7f0504b1f4a37888e28da94cc149253156d606f95b48a53051429455a5887a569205dc1ff0175560e10295828613055c184400580a600128f7c14123dd521e2ef9486a83f1774a0f53138e7e4c4a98bc05b262d52de37e94b6ac8b113cb22563d81a658f2ae3c0db2b8d32a61c98ca8a52f03ec94b487b813a21eaafcc0fb2bf1249e06d8926acd704ec0d2548181b25202a36c13b28d9527e341949ea81318aca044ca38c72328a313c2130c4d59961629664a9a319eca684403889e100ab20c1432c81093e0a1824eab2f0364acb559981b25662ad0c4512b4150d609f9434ab230364ac8554583fe5512b34c141022d50660699418a8e70814a39565d81de5972b2dc1532cb558b61d4962cab47086cad155b9829a56e2957c70d255d4f7e0ff93deaaab18e4aaa546b82ae51aaa29c36328a5230e34088c2a7bb08649ee53ef81b24fba9f5c0e527d54f9e0a893e691771be445d48b3827222ca457c6f9115d226610e889880c3013403054e388a2538ab33c455081d20263858808a6f71bdc9bd534f88a24d3a943c63b250d47ce22891f2a3b3011c8ec54b7878652dc9005665844a0f0c1b951878bae461c9135663a88602bc0be5637878e5292168c2d12c6d59869aa94d099c70514671565f85664ea2926c7032499501e8d383728c47188c3149406a4e70874939565d8432097c15d565b8a0e04c2b1ac5b92c69596634b9410acaf013c09f879ea71f07649c781daacab023c044868b0575070e10285e7035e070ab29c7050c0d594620e964f80260322b26c6890d56592e31e849aac9314c428c56478d2e12629f4c0f9028a4fa2b22c2112c87052c3cf54318cda1aaa201c14b0a59000e02088390f3e003420140018002000c0b447c5a8621f12b20c2e9023558fe26f91eeac7b11eca0c563b8e0e1482b1cc0af015a1942b1bc2cf006d05e60bc8036ac6b111426b8473146f28dc201524d8ef649329b4c73f26d1473e99e91cf2c6705cc0b79216a427484c35056318d921b3c394429d969e2cc42bf8b5a852b0a743238294ac5f1bb43a554d78cde535ab16d1e90dea58ae31f874ea70b23548c89384ac53153c2a884c30b4d589e0e781b8ac4b0b4c82654918caa5242b11c0e926415886abb93c30aa1587e26185990a955876365834aa2bf195ca454f1f9e3e4594241915eac3706fc82c554981ee5522addc44507de1204add544182725102b0cd1e72aee1b72b0bc511025d56d6ad684812b6958560a883330259584eaf08496ac231034af083f30929583e3e3886b0a59583694895d4ac171e7c3db80c6ab3f10c4acf8434a8870434a21560988f24cce04a80d3016d1f4699987d084b30964328560787de574ab02c4812ba5580e2d7853f0b0d58060d781e8abff0104222924eabfb11fc9f655fb88a60242acbc09d2b2d57e604b803b01c604ec027878f249e1e6c3ea87e3252205a40d28557016d57de38d872123d557d63d480b6abe71244a0855f1a49e21a429555ef909601caaf6d24f2bd71f8c0d2558d8e3a1c5ca41531b88a6057427e931a99871154206427b812e037c66195da84e3)))) (q (q (ReplayFast.packedGroup 6 0x605e3c19342b02b19acc09c781300960461539240b01f1bec45254978e06525ac06c2312dd1602e0ae809108a6125aa58c6fd296160263818772a50707fc94154658f9a1fdca325807826604b43839482b00b1bb43a358038e4213ec36e529b81aa59ac94d9564b00343647ad84dd21955ffe2818496affb03bc15d46b1873a1ac2baed75d2fbd4dbe119936eaff706ec90457f9910e2092bfbc0f70f415c66b8c92c8afeb116c31a57f384760ab2bf8c4c10c495fbe90494d90c111f9e0ff87e6aef71b64bbd523f8e7e48fa9cec6e727395c9e2249726add31cf4b745481887e5202b7ac6692de94e4639e93908cbf1b9c32f57878df25e1ab96c58b2e59499e3739266991b195c64653b58cc24ed2bd4c7792f51568e0da95a2afbf0ebc0bb838b0d965f7c45e552188b25482965c661276a06fc96557ed82821e82bd4c58f2fd61d1cbd486c30c8a528abf5c58f0c6e18f4a5186cf0a955fa62ae856718f15d4e38597528edf1dac287876eaa4319f4a9046f5876a1bd2bf3c779268513ce029804f09e5587eb0f859726115f96337974eafc7135c7be57e18f320dcabefc63d0e9d1a7633c869cafbb02743ec51e38e761c3436e852123c6054ca41812ca83b04e407b941ca483196492057db85660a62662ccc50aee332abecc81329555f5e1599430afab0e4417754eb8cda1a2ca7557d38d121262be8c4a70d415f3e25586590d415f3633d869cadeb1a1435541e783ce5bd2be5c5590aca2e3aa8fc13f2a3d5b7e01f96df2add5f26028804f06515f1e3f48896af8b11942c685528deb1bd43a54c5d894e12ac62e4bc389562f0abe1c57d246d4e9639c93a4904f119c24d479584521a2c15982968eb7498c46d88270f2a13042c0875b0c5b18b42a057c18c9e0a623f3c1af0fce0712985c54d0a9e1b24985576d858a0f0cbb657bf84520a62bdec63d0c8a1aa2130c7110d221822128c25104c21942bddc67b0d062cb2bdcc7110a355ede0a68130ad771bdcb5d57b58c464d529d2c69727494e462ef9390af671a44a5357ab8e225eaabd4d7a90e8d5eb601297aca793166c23293c924615ec636497af8c7a1542b30c67b2cc15eb603b8120a3bf08748ef57aba33e57849a9539189864e42bd4c6c90a955e9e11294b6af4b12fc25e8cd8a6af11649ab8488af47520c09a54bb82a204c28cad4bb23295e862329670a33b0ebc8ce54bb8e2210bca5d95730a415e7e33d92d4af3b47641a6579ba58a4c02bccc2c105e5512e1da944aaf2f193c14d5795a34e220abc9c6f5076a1d22bc8d1912cc55e3e3b6876f0d261682bc6c64704ed5a1eb4296870a955e2e0ba846b0aa55e260fa9254af0f19fc30057858b022d12bc1c39b27c55e062098456aeff065c0ce80a302f95df607480ceaef71b1c2ee91d9061d2f465e88bc8addf0b54b774821877e20825f8d61f0c8a491a5e8cbf109462f42bbccca90ff95dde33587770e8d5dd692f88a6ad775d3cb5d42fd85fa1b7235ed1910d7a228abb9c59922e946760bb919d2d8e1d943a586c90d9605dc1c5864f0aa15dc60238045062951362cd944caedf469cb3151878cfe461a360c7330d815db63119672a417196c90556fda4a65bf42a8576b82ee4f2aa78d4f116895da633d865726a952ae41194aa8d83502436088b724c652ae46b94aaa81318c4a04576796ca2d442c18b2aa47f1a2c91f5765a242443c26e8f70aec719941d09354ace31a2cb3857618e761a5491f52318b3648c2bafc54b0d9e1dcabaec17722f9491e2cc9246aeb712f431256fd8992132cb7e8650a09b0b341d3904cae0b03dc09c9704ae9b0ea4ba65759875e5892babc15d035541361e4904caeab129ca0c411f8596047c1b08310aea71a3430356758cb659d29d2c67326e64e92ba8c45508295d3e02480470bf14e4e2ee9392ad775aec2fa574d879247a29c9d369059a4e4c2fa817303a21312ba5c0c303395d2603a8036ae8f055c090574582ee4e62ba1c177074e0662263c12b098e043a989c71526255d063e08854a363083caf64625872a1cc41de82c50e0218948d88742ae7f192436e573d8e0e1bc4166931326754cb61d8932cae770b4436e57398dc61cc4b70c4bd2dc11af631886bd06e55cde232854e8f5f0d743d780b6ae6b156c59157338f121e9ab98cb5b0abe2c8a89dc69b22755cbe9ff83e303760a8413a572d8a621c1c9fb572ba3b20c4ab94c7090de20d8c39557278bce1012b92c043008a0652b91c44d2bd9206e3be881b16455a562ae8b5aa91f1b24a47533b859a4cea9dec44d0f3d206e2b396948f5f206c3d74bb185a60f149de4baf975e183c5d857218d961b44395571f878a490ab8ec3e307ce113410880e3028e57b2b8dc35507c55c6692f935c8c1b016402d860cae2f193c13a41678f961f5c0b3571581c20ab2b89c1772d014a4e94984b2ae230eac9bb570f83620d32b86c3a726ed525e34a8772a4674d749199496ae1705dca5a570982ee5b1ab83d29b034957d604b80db2be95c169eb8124ae0703e408a54e181f20504a7054978742525ab70c5d72dc11e463fc8790ad1b0b54b46570188ca16342a756ff806600d496756fd846a08c401b56c38dce1964b619266adf71cdc16292c90e0246bab7cc46b08d20b4401b81cd061d4eae37893aaadef1c6418456f580321f3ab79c4c30db9) (ReplayFast.packedGroup 6 0x32ce2f185e1313532c65fb860f17f117fe33c867d1965145e31c86c70e8d06f628b83672abe0d8c1b28cff0b560d4c5bb86cd0d8e32c467287250f06206c32a86410c96177431c85df29f6335cc418a4514922f745238cd31486370472c839f0dc2515433c81bd119a232c9588893110e20342f4869f07fe111c15082ab04ea34142ff85fd03c6105c14c845701ce0242682c6bb0dfe0bc40a291f499cb1c8cc518e5c99630d9436686410c921b6436985dd0bbe1b1c5498a971a0a334440d93070a6e14c4951931719ca393420d8cb10196126269fc2c107320bba67fc5171a7e0d8c3c3937316ee17742ef950b19fa33fc5f996ab1759542e28b8d3f06c62ddcb5c80890f0e4dcc2ee85df0bc21044c41950b19222e62a85c5dd2a162db2648c5dd0bbe324464796ab179d5ae65bb85171a7e1e1c9b9836505765ae4c4c8df0aeab352426e8de6aa0718e4363818f0e9d34fe5bb85dd0bbe34fc67e950319fd34fe28b8b770bba39741b28363260e628c5fb98a5175e0a9c1ce8df51c4e226415d80eb1a5e34fc72a84ab2ea962962ee98a326e634242b194fab147557c6e185e72cce390ac50cdc31bea090469753df89562eb2900c35d24024f7a28bc6cd0d8e1c9c5bb857f0d9a1b1c39587833132145ac4dd38924a562662ee85df16da183c5b955338bba2db25d7c5dd0bbe2eba69ec5e716d9145e28b8e071b826264c4d8dab02ba499469e8df101ae013410486410c960a6c14c8343035635ec04480ed027a103c7298d2d1c8254d41209532b137381c28b8dc104120c6436686d9028e53dc1eb8e3305020d346eb81af03d21fcc40a835d05be47eca7f58999c12573cb61d4f71b55356e34d8df48aff1b3432086490dae1b6436985df0d8e1c9c39598990f0e14dc2e093170a9612542bf988b1cb515fe40d857e9937183cb61457f9982326c2bf8cc88a2f1b3436c85dd0bc6145c0ee91f103be023c1a693733136041407e812b0d9a1b6436386d30bbe4c5c32086490dae1c9c39587870b8215446ad589b8bc6177428b81df26e61b3436c91f1069a0774045812f31331b3436391d38e4e1cac29887868a2f011caae86d90bba178c363989b0622145c10c93dd03b64dcc8e9814d01fa382498882b101221b34363817f2b7262643c3852f0e55474e366864b0db218e42ef85e323a5382636686d9050e0a0c1a445178db21b1cc4d83110c96177431c85e30a2e076c13b818b1bbd145e36c86c731360c44a49811f008e1b340478079010e084c1a685171bbf377c6cd8d9707b6365228bd2170bbe17840bf818b262206ac09780cd0866382436686d70b8a171c28b4e099c4e38241ed8df4b1372ddc2ee85df3136627c1d88e5d1bea0a9c5d7589f8bba178c12e989d8432076ac4dc3b53135554e6d595531b29626e36686c70e560c2c32086490dae1b6436985df0f0e14dc29885c1262e152c6adc40f092a0a7472d8d5b1c7e137ca7d58999c4e38241ee8dacb12f06fc5d951d3a3a65032bf0c22505820f841eb97e12601625636686c70e4d624e40d8cd4a5c70b043748225037e4c0497182eeb12317742f08412aac30414ab0588f8a0a1252944c6410c964a22c46c7873117206ca7d4de39bfe378c1f08d9cb113206c3c358878a624f12c42d25911225e1ac41cbdd19a62e8c66a96ab19a1620686b907f04823b02c3fc72109fd592e31b964aa2cf16f42dd9166b0fb0c0c1b64831adde20c2a51c7030efa528ac3dcf1d090e4572c3cd16b22c2120c793563b80b6015c261963ab0ef01ec29d58758e1a130cc37470b80f601dc29d468d8d1a1c2c306587388a61252c38c453023214140198430a5871bf41e092c2b0df015c02d8520b0db2d2c2bd8b60b0d756e49df569f8da25a7a995d32b019161a638a82d50db9619e23c8485283161961ef83d922094e2e07e938aabf7016cafd518982ee4622c31c1512785618646a919130bf0efcb31564f80e61e7c42587b72c9e107a3adc6fb0eb561762c79688b0b7489c44888bab0b31adc3a146818dfe1a02b9dc6f10e7a1924235973aae7f1cf4b9f8552b0af12f437d86c0b0ab1b3c2a2876aad771324265863d2d754d6e25f935aa80b1b84b39481f844a0e6c1df881f30aa1adca025855a41a1acc40f54d187865342c29c6570e856146335979290db0b6411b838c8c5b460443684c10b0218b496a52038482345a340c6812405613e0518036ade71cf4b79584d877e501e31197b5280e1d0ac25c6f1008e011418951a38de2524c08e94012345321664f8c84ad7711acb5d51099eda137c884478d8f821e3402e8114b093014494148a78736229c92f92eeacbf19b4b2f58478c6e1252c22c3951881610e1ca83bf245161061ca83bf26a960fe12680dd049160f68b585c7208960ee1e0889ea40b48143ac53f38eb21d5c31793f2b06713747b2477f8efe60ca3d7c0db03421eba96bd2d720d54f5e07b813927ad4ece399868308b218d441288d927660dca900c7ed103146be39982c5235e48021bbc3bf06ed60e633d87588d3b183c34e58378dfa5db2bbad7752f0560d602980512f0d60ce34394a2b0630b1445a582f8d0e608aa83d5070c3d60b63498494b0571254c14c4530869609e232859b0a956096383872ab04719a4353582181e20aeac0fd3cf28816076082981b815205f2c0cc4831f99)) (q (ReplayFast.packedGroup 6 0x76c50580912b062aaa505c04500ea5e5408e9749017e282a54fc5e30bba076c6e08e591c8222646ae84dd19a229245228ba3037e2f741b58091056e5ae2549ce5d11a31e0444cc5e30bba226410d81db26e6546416f830511a239046ae8e5d0f0e1c8c2d58e59088e051426e960f023523462f185dd1132086c0ed93732a320c0402385df11a262345498e27072a4b443078a9f2f2a2c22549c5dd0bbe342a468c8990bc6177410d81db26e62344a7d8d0708023252468d88d1c85226631c86c71a7a2264468988b0e9e1e1a468c8990c721b1c3a78d3d0e46234244ccd3d11321e1c391988b11a3390472c84d71492291466b8cb31992157c63748999a7a17742ef9373076a620c39188991c82135c72c48999a7a0ed43c187230bba4dcc2ef988315262ebc153889911a2324244cc899032237b2552d5091a852a4e69e85dd31261e1c9b98aa51b822a4cc4b4aa5b12634045538aa529f615546598cf8b127624c69e589d9cba390c2f38dc29a7b177472e8e431a7a370aa8bd5171b5534161c78b7b1a09560e1c7864b0c720e841ca958313be47d4c5a8278ab07192c36c863907160614ac157559c3a384c26e8d4e9bdb5d546f658979a0e625c5fd57958c961b64c51550b82a256ccb0a42c3a76a5e54b3141bd858606f436387810c721d1a549c639289523462ee88d115262a5c67e8cb30aae33d2a74c5dd0bc662729edcdbd1a3211dc6dc48d1914e179c2398dbc914f348c23c8e3a8587542c453836317fa557c46882c3037a190431c94e927b6388cc5786aaa9d3542c453836317fa2aac46882c329d2064432586d91c460e2c1c88c56b16b010c32586d929d20e2c8fa80c1023a485aa85c8d1114e06f41b196b92a1662be13181893169542e4688043114e0b0c711839f072a0e841b191cf8c82192436c8639178226648e78b80a3eb0e541d08b8a941734b46e08e23048a2ed41ca8b8a91a3234445382c32abe0d8c50581bd114e2344aaf864b0c7247d4453836305860ee4a858bb4941708ec1dc8d050742388a468c6cd0db20f144688a0ab133345c6ca82411b215d262f185e100fa5d22ac1c279251325a44b396329b03076c1808276979f36046c183e11afd229e45392892b06557416186d90d8e626418998af008632ccc5b8bfd17da157c5e758b78586560c45392892aba6264a7f58b5a7960ee2c57d5830db21b1c161955d114e4a24c4c83130c9618e413a8ac73156480c6d88d4905d22b82c4ccddf0c9618e40228191196609d4c4c8bb5174e157c5cc5899b15637c4901c3e124063642944c8a705864a246d58e2307ba381a944c1bd0566560caae86d90d8e4a241dc984b0626061c08e819131314a26aae8a0ba79658cc5548a0b0ace2912453d583037a229c1599289315a060c9e558ad8db21b1c1dc818d06254a260de88a725120acc14095830586192c36c86c7061e5294682950b96f6388a682c5dd176a34145fe52898d8e560c36c81bd114e1b341a482c325120c3c15996251c462dec5da839318ad4a2636c86c7031e063418983c52a15229e0de98ad037a1e14aae86cd0db2229c1a5814f03560224043807d2511229e0de8785315e18e4ac1864b04e655741dd88a73167192436b85510925229e36386d9061e17740b0817f2a762e045fb899517fa229cb198bc0b16303140cd58afab06192c36c86390d8e62bc0c7818d030609d4189838d077162be32586d90c721b1c0c7818d04ea0c4c1e283b8b15b190431c86a8b157376c6d982411a3d62a6104820d1b61341662b8cff1a095ae632086390d55560e023955d037a1b3432086390d8e1c9c35587852806627cb5c52798d9a1b1c39541f183e2087a514cdb10bce379a161d533037a1b3436382c30e4e1e14395955d0c8218e4355940d02a6560cc5392792cce28a2a83c5bd1c8949e62ee85e3008e086493c81da9453190431c81bd0d56557434c86490db2541c10a82b3056e38240489647309626545408967145206fc50584a11b79541ea7a953506324994a8358a78bbe17842828434ab071b3416186c7037a1c9c3c2955d01066292a83c2112a6e545c0a38daf00a2560c6de8dbb01c617eca8355838bce06bc71d8e3901c6560a6d7cdaf0bce373ac52ccb3092554362b1856518dd33962ee8a9319c933768c7948b17150b0e31c81bd0c820b0c354872306c6557c5bc95330dc219741a9864b2a1a233446592b1101a3374021899504ea0e7c4b38a45037e36fc2f784dd05e95436370864b0c724d74977838f073e09cc5c04cdd8c7206f432082c30d521e145bc8cdd0c82192c9504cdd99663372968c5dd152e2a4c32086490db218e41ca91cf18a52eb696892ee85870d8caaf81bd16f2626c3c2872305660a841a995330dc20b0c9ae92ef073e2e02161c8cf0f2e0b0c5f98b81074254341f542c3919e1e5c370865d073e0fac161950d17590b0e465880d119a4ac40df8dbf1b7a17bc17782f50b7e0b0c67658a3ac660e2ac4dc6410c721a9aa06c6cd0db20d2c140940cb13338249885517aa2e3642b5cd72906c61b1c36c85dd0bc60c3cb5c82190566076ab5cc6d90d8e0c446ef95cf2926062c0bf9310aa17192c31c83b923eb0acc13a4d0b9a163422682c3971b6d33fe68481bf176932c62ee85df196133962ac8cb319e93376672855919b93396677856518f9) (q (ReplayFast.packedGroup 6 0x68c2ee8c1d0cba1b844cb838f25de2334958968b0bd206ec4cc81bd0bba30740f286d90d8e53fc8e28bb8933306f40c88d2d08f630224cbc1bd034626f44df8e23072a5e5460149958ab232cc60b41a399a62aa40d187850afd0a962ef85e3042a07ea0d1c999132a068c1aa82a4834717744cc8aa9034626543c382b3313e0a841c781e507c636cc41782a516da1e4c9778cfe932b2aa42bf87851332068c55481e50db217743c3928105662654c2598a4932b2a5c55589df12d218863709718834706f40d18e330c420f322bfc1e50afd068e0d18621976a2664152c3a715c1068e4cc8aa9176a2fe40de81e517fa0a940d1835b17ed0a960f286cd0d8e3414a9b41a38db207944ca8bf31a1606f45fe8cd30d9a177436382a5132e376c108872b2cce28a46f38449311a2a5434c878527ca068c67e42a583ca1b34363872b2cce06342ee8feb2a2e36546c88da1152a112431081c9054e0a949f246218fe21fa444e879b055618825f9ccd319622fec3c2950d17e52656c258994932f0f84070820f03ca315c6848e010892342c4cb83b919625fca685c1e5037a1b643638bfd0625342636686c71a0b599c3954c578d9a0794363872b2cce192c32092a103ca38042248191030e32cc68f8d832d2a025cad5847b00061eaa5fec64b0c82177c62b4bf995522ed45fe864b0c8226640de85df074e2fe462bd1b725292fe64cc8aa9176a2ff41d383b103ca06f4c5683cd1bc52ed6554899903ca17742f182df17f234146848c570756077c6648bb49a0b34140f283551c0d341636681e50d8e1cac15f8999071e0d54a9992ef11962034a7696671c01334e0f29894992f01142f185e1015203fc01b4bf986de0d540f281bd17ef0f346ff4aa993320ed40f28aa91bfe2fdc4cc46a98f021aa25fbc1bd26812aa64cc85df15520d545fc4aa98c721b1c3a393730bba0d541d78bf6933326645548e0c97ef2f045c08bf725921e044128bfb110e52ba554c1e51bfa2aa464b8cd325ba5e52669c1bd03ca334c6fe8aa9132a5e52669c6d91bfa177c3638cd2992f06f41e64aa980ae016464b499983ca17746828aa9004a01dc7bf8999024254ea554cd0512cf2aa49b98967132a2e041c997951781259e1ce839112ce5e545c54aa99a162aa45fe83912f2a315a685c39f1a15341e6b28d7b0bf635ca682c1bd0bbe1b1c0f286d9061e46dc320864b0bba178c682807900aa076c14c9373056615fa682c1e50db21b1c188984b0c9618e4682838b1a0e1d041ca91f5316a597c13b94932622310414398891c69341e36c864b1a0a0e2c0de85df0d8e079418791b70c82341c62b937329d24a52683cd050d8e18e41c9874f03ca1b64c2586c72926485c0de85df061e46dc188864b0c722ed4060931104ee0a1c9c58dff1b9a0c7c6b74d0583ca1b64c2586c7062203fc90b81bd0bbe0c3c8db80a9037a1904325963319cb0f3414f4cd3861e0c448db938b192d33261aa81bf1b65325e6b6831f1b952a9ea748df095270234047836c948b29147224a0b9416368a522ce530bf6374a505cd930bf636aa15cc2b91cb90796c488a0b03ca2266180951883cb282c44c81bd0c82177431c81e5152e2914648821d0d521e043c28d0919ca33f2522ca450e4617740f28cd1154e2a0626b84df1ab12346224844f1c79187e6dc956f1b9d079652281e5037a2ebc6d78a0b150232444688a930bf6110c44c86990c3d32460ab987c8c3f177c0de8baf1b5e4afc66987230c3e332444a8db90fe606bc0f54a818bbe07940de8baf1b5e234454985fb0c722264320821d0d52334c40d80790f022a025d7c5df0bc65372553cd5509b638f2468c899148a1e1452288d100b62a062498cb3150254345544a9f886638e2549ce390bce36ea505c6cd0d8e2a4c39281e511321e045d79529154e32445d79529154e22643c081e50d3206f42ef85e305be0da40fd92bf192e335c32586390742282c13c8a9f3169325e7098db71b9611242f3956f2f8e1882553ca931a7a2a9c26b8e1c954f34f45d788990f022a9c0f28d05192e341c32585dd0c7209e468c8a0b0bce0e846844c978c9618e40598279141609149ed83a1192d34f65d788990f022a9c32586391b72384c6828d0704f2348c1228a0a9a0f0614c594d0582ae01140de864b0c7204841b68025043a5e541398d04975f22643c08a9303ca1b642ee86c7175e0c5464897551a0e33246dc8d5505d62ff4685c99507420e548e74cc98bce3322683cd09073e2fda664cdbf09ba3512648c5dd19ae33445ee839f2a72384a5d7c8990bba178c10d81db05662eba637cd231a5213746884baf8c8218e43558898954f22643c28a4495271c8c522d89b11310ae66ec85fb1c99079672e87231cba226415c81e50f0a020c03d8a933149282eac18bb48573226410e96b883cb390472c84470082226434c81bd0bbe178c0fd8dd700a22a4c505823b153e0ae41c781e506da61f416f83011aba37040a284dd25062914068809083cb0144223804106a606f42ee85df026e056c0ab81511b5635746bd84dd19a2334c6078cd703ca0c8cb8a8bac8573177c0de85e303f62a7c32586391c46550415c81571aba137466b979530892a7e320864b00aa5f6a15cc6390c9655043208091057250c2505ca93037a2a7c0ab987d06da388c02285e30bba) (ReplayFast.packedGroup 6 0x26fe71d861f019238040a1803d0d9a1b1c92780531c722a9c01e8e3b0c3e03247008143249e013469b80531c7200242ef85e1086610d4c53849109c638f471f85b32af1187e21d844b087e187c71e499981aa55924cbc09701ba02d23dac095016903263da87e9007a26646e78051170a03246f38201137e36840a08e3b180654d43cf87b7055a0f7c11d89971c26348c0c493f91b16559469b49df88f202f24dfc0c91bce1ed43f489991b9e2e143df929113be348c0c08d8b2a06494c9f489bf0925277e0598997114e02f24cbc5dd0bc608ec12094011b7103263da87e91332373c5c2929113be34dc54f8d23012a03246d080b5047653a45dc8db88193277c69b8a9f1a4602543da87e91332373c5c280512a6a38ec948803d0282265c6dc933303fe1e7c3f087b7019212840d24a9f93be34dc3da87e91332373c5c280512a6a00f42ee85e327ba36e40ff8a9f0312362c04e818f1b420504b054a9f8bc617749ee8db913be08744cc8dcf0f6a1fa43df81110c82192c36c86c71c260c54175954504765b340518d8b01f2045409c8d71062e0a7a4efc7b50fd226646e78b850f7e01545f98db9153e36840a089df0086028490b80f517f6384c175811497f7098c9fc49df9332373c3da87e9170a2fcca9a8a9f1b4205049488d2313be08ec45393a293bf36e40ff80eb043a0a1c15d8e2d13be4bac1e081a297e7015410e87b5252217742f180472a32076c9ee82df0476348ca1e953f0272362cab08d70953f1ed43f489991b9e36e454f8d2317732ee470982452a892ee669187b50fd226646e78b852522060c6c588a72ba92a7e0c793f9153e384a5c2ce3b0bba178c07280d901be038c6f38d371a4636840c793dd27f2384c6dc8a9f847655124ccd5351c76266407280d91bce0a0c69b4999953e2ebc19b8d710272266418c803d249e1f3caa54a9f8bba178c54f87cf0f722e146f382831a6e579469193dd1b72082c7204b85975e0cc471685dd040e36e48f8830107a2384a3dac7cb0f6a2a7e5c28bae8f6b1f2c088803d1b9e01445dc87b51ae204e45f98a9f0f3638ec06f8d230db217742f180e501c6379c6d0821d27ba063c0ad91c0953f35c42ef85e1087639042218e39086a234627188b28f6b2ff471688d11bce1ed46918c1f2a8d1ed63da8bfd1c5a23446f38a9f087608740a88bb906da373c02887f5007a17742f193dd1b7206bc0ff81eb1c8217ec71c845317f5307e3da8c1d81a6579254fca9f043a542a54fc5df0bc2022407580ef1a6e38ec69195c508fe120c54f48d19b9e014401e86410c96177c2f082a104020a6460e88d10112032c07484331b4238ec71c81412a35234660e8dcf0402014401e8c1f1b420504468879a983f05445dc864b0c820a8414c812d0056033c0998c1d1b9e0804028803d0356307c71e81450f36112c71d4c1f8b221904324988e983b039471d4bfd877619043258bfd052d300e34d8e4097fb390c10e81511772373c028803d11a239041b68723040a2fee71e81450f3638ec36c85dd0bc61b1c07180df1b42348c9ee91ba97732ee46e74bf981be1e6a5fbc0e303492ee65dc8bf3840a39025dcc3190fea557cb008db8976b138c2ef85e109ce13b471e98291c712e1619b83192a9635c2554c051040a1e6a4ccc051009e373c19b8d708c23390c3088137028e052c6d08e3d0b8e4992308c9990c2254d410180510bba178c4ef94e927ba08ec691803b0f361e3c94887f303d22a5600880b493bf01446dc9537035e4cd2308c61106320c7c9c58d708c2318446d0835306222a5418f8d711aaa36e40d786c7028654ac10180510d9a2664468878f0fe607ac72085fb1c72277c553c4530e55277e2ef85e1086a629c27185111c7a38fc2da95f091a3390421d88d10886187ec538e388c230d4c1888a951aaa36e417481af028654ac10181e300a2277c07a81150f7a1f0c3f987ed03d6187c4cc924f0c223902188c6d90d8e627c1889402952b35540a182031b7206bc17481e9102b1fcc40a835c945303dc98c49bf9c7a171c72149bd8f8654d49274999840626646dc81af137a379c4df87f303d20c6c7168287145126fe4df8a299a6e036471d49df86320c7c9be8d70937f26fc6d08815133236e40338203050e38b418d83cf06ba384c174818d1aa926fe1eb80d52a8e38b24ccc9991bce26f607080dd07b63684691818f1c2526662ee85e327ba348c06f8e3a932f53a411d80b492cf2ebc1528e0107c2379a2bfc0952b3238ea1c2c6410c960a7c152829a83cb18e4363874e8347068c669857f0f0a2de4a868b64837b014c21e80e508e654720d1d37312ce0e141da8ae10bc64dcc2ee81df12ce265c32586d903460eec1c681bd03ca54cc6649288932f06f40f285dd18a633245c54385837a068c1dd81e50c961b642ee85e3070a314c5c5899703be33245e049978c82192c36c86c72ef60c3ca74829692cf068c1de81bd837a2be20d1c1bd0346259c36385dd183a079436687292cce390c6048401181d26566a583e11a91259e0de81a30bbe307c2ee8c1d12ce183c610878118461e1460d81bd137a26fc4ca4967837a068c2ee8c1d132e308c9b98b8512ce26646e081bf076a2ee24ccd3730bba178cc4f81df07522ff24b3c1e51c0e06f40d189bf0db21b1c711896707b62a9c1874997837a))))) (q (q (q (ReplayFast.packedGroup 6 0x37b42d585c318de34a423984e9146d347e6888d1301920ffc36c86c702b605741888d1f281a31bc68c831305d254f26f6cd5b1bc6345a6f3c0d91a4d373e6898d5b1a2e373c27684e91a5634a42e18d5b1a2e05546f1c0d10355373e06483ef1a26349c06c8d0f0c3e345407d8dcf1a5612046e84dcf9ab6345c0aa806701a20324b1a92df1a51356e6ad9530893b12744594d5b81c6373c6ad8bfb1c320a1c1e98e2e9bb301ac034887d0c393746033806b1ba2049a20ec3ef08391f463e881249ba31f3c423841c9b9f03840718dea9b9b14fc59a4d8183fa083c108820b1b02376a4dec2df0bba178c17382e91c3226f46de4dcba79e57526e2c0f923dd370621f924e9b7f110c9274db99c060f7470c4db18bba178c6e293dd257d360632585dd0c72178c6d88d812a3135ceb06879a975f35cc5d795109b4303e43d04d8b8d320aea6c1c01103d132f636685dd0bbe1b1c65d8cb9196e183c3928785197935e622584b324fa149a6bbc149027635da6b9c05300a237426b8cb9119062f2463f96ab190135beb8395649ab7038caab4d59814202a40cd4d5581f6547a6a2c2871b3934f62e197569a6f11fc2be97669a4704e4bfb4d0b8a7e13b43ec4d09829e06aa682c4412c852ebe19b8bae819362440644cff8eca169267ec7b32b2d327632e86e1245131ee72e8d5b1ca92ff68cd88b297e7171472a4bb598f632722bfc57f1ca2120c72448a79af2229c27284e71ae5229e72384ed1aed1ea60a793c28c23015c0828bf28aff12142438e44819303246aa87a91b1615fc0bf8da08aff229c71f87a91b162ed469b80c91aaa03540c381851c26348c30880950afe259ea1080b4914f03246aa87a91b16061445347a98f52259c5fe8bb51a6e38fc29f86d70c9205842a886411c76126c2428b28992f532c0b448a79a462ed469b87a92a0a38ec4538e39090650625dac9670f522ed471f8bfd8b82390a5dace3b176a038c5fe4bb599fa35c45da80550192355464b8d8b12ce16ac94b8bfd97fa368267ece3b00aa03246aa87a912ce16ac02280fd154e485c71f80930142348c45380df016e1ec442c95ad1c72114cc534c23824e1f4c435852a8f5338f45fe8da10292259c2d580c91aaa38ec0718c231b16187c0c28d371a46229c3d493329847192436b80c91aaa05842a88c230322334e0f28c5798ae332459f855f166933262ad856716b1315e5908b170aba2c4a611c96717fa368471e81490b56348c45395f497fb259c0648d550c921b5c32586d9031605fc0c685511b16384c0f2838b114e2c8472185c51c7e14fc1ca8c26937f16ac0d24967819235544df80fd029a308c4b38a9f008a32cc67e49bf9846259c54f86390d8e35c45fe89bf12ce38f40648d5518462a7c5fe8c571b4216ec27181870322362c69180db252d2a7e36686d700ae016c28e4967953e177ca828e3912ce01646e78e410bf6245a658c55118ad2e5e5cb97cb1721259e5fe8493019235546118a9f0a0235c45fe8c571b4233246698cb112cd315e31c86c718ad33f631c81212896124a664cc23153e14046b88bfd0c721b1c66489be99a718e46118a9f0a0235c4363831919921d3c5fe84929993308c27180c91aaa06340c381911b42362c691813b01b603ec04b81252afa1f643e58557282d32c631c86c70e461d1a611cc23019235540ac8cb0984703246aa95b91ae2011471e8c231966494c02d817f1c72368427485bb168932c60648d55008a32c4c3b8cb299632a7c2d186390d8e124c3ba8746984703246aa86390d8e308c6d08c57831a26fa611ce3d0b76307e59b8c0396a2156c58c4bfd819235540228cb2977301549c649679c020c7c4b38dce954f03f4ac24a9f9c7e2a7c6c5853f0c921b5c2a580c91aaa177431c85e30d8e2e149b9944b0e9e077c0c68db91b4216c45534b858c921b5c2a58492954f339c5f281bf17492a7e0648d550c921b5c2a586390d8e061c4dfc74f0925265e2d8966a8c3f015464b4611847609141218db929d2379a064c61101923804088820d0412379c1888db88c2338ec0648e01028618446b880f7132e348c4df81150f86187c3f680e5170a379c6e7940d054926fe0648e010bba178c16f82e905ce36e470989bd84d2077a4cbc6111ae203dc0278e3b019238040a18111007a17742f180df0c3e045416f82e91b720c440ef8de71c8254d454f461f809e03247008143007a26f2308ce3b019238040a1803d00ae187c4df87c30c22265c69b804d0f364a445538db905d2093c08a8d8b01ea2ee45f9c5e30bc2010cc274aa79c76184401e861f019238040a189971a6e01343cd9291137e1f0c02b85e30bc2011c55382df022a03d407c80371b16028c5dccd23114e4cca553c0c902220c446f3804d1c02050c01e85dd0bc6077c7208a9f8476549a4cbce3b0c2226fc3e1861f00ae03247008143007a17742f18a9f1bce2a9c6dc80472ac2362c07c811505be0b9c8f881df1c26373c720823b04d22aa46919291132d2a9e4df87c3153e379c71d86110c3e015c0648e01028600f4174824f022a362c00480152ac21e6c02187e91a4609040e04a9f80ae0324700814302220c446dc82e9049e04546c580f52ac201fc704812c8c23032470080e501b2379c69b8611153d26fe71d87ed137e039406c8b851bce34dc54fc2831b9d) (ReplayFast.packedGroup 6 0x263e0df839d11fa1b9c00d898f136e0f049ff889f2302202a4c7c8fd073a263c9f18aa30036514454c925930c25d644ec498f837e0e7447e86e7003601fc03e80810106232c462880d23024ffc7094987847623f403e8045008e01240408699054e0aec82e84df1e89260e11d867500fa02044c38991149e0aec4c782a712e2263c47e80490802432c3c1898309564312527c987302a26424c3c8fd0ace25c233ac047009219d469c89868ceb19d45318957149e29cc6898a8a94e7006c03f807d0102020ca2a88c523025a4c6d74a6391fa347c6e789f5926e159c4af4675808e012469c801b1c7e22ac8c8985f0cea2a2c37689d513ea29cc3c1932493eb19d4545801b1c7e22ac8c8985f13aa27d46f18a6293eb155c4fa4e3f950627d433a8a831516390433398131c7d3906329866b13ea38fe11d801b00fa010c024808105762a1c33d82a70d4212ac5398783219611dc7524a83808e012469c4675808e01245418e3f0dde19d42fc4e3f9506463c4629181003601fc03e808101062a1cb1b8daf9b5e26ca33ac7410476011c02486751a731bbc2fb4a83a31e23148c0801b00fe01f4024808101064c7454189b3038647fc69c4e3d8cf6486a6e7c0470092373a541c3a100360f04332918f0dca232c914881315064b0c0f192ec9c770124545931d1545348e0278d229c7319ec90d8e35a4225a4a719c7050e4938b61508c6c9c2726dc0e1945124b22a62700c67b0cae5322527ca4f12ad37fe114867304e937f64ec83ad12b937c61da830c9bdb013c9944deba7960b4c91c81f90e26234a6d7c1c328a234e692c8a8294f7175494e4a5d8486417a527d2c7150d2936329865d0cae5d3c54349ad88ee4cca485c44928d9006e6d7801b11f923c67f890470bce40da00dc01b121626b497288f0935b1c0c3bd89ad273e23c24d6c6951a721d94478807d010208cc8c496a29217006c4d68ded0d2a528c48549ad80fe01f434a801b294606ac38180831172491c969853b149a37ac53d89ad149e1b8cbad4a4d80fe020437683b506da1ca200dc01d003637c4972817d00fe01f452685ab03565c92526cdf125ca22e4381873b003a00846fe8a5d1356273c95e84cd149a37fc25e8a6f0dc618926fecdf10aba37f26ffc01d003e1bb428b86f5259d37f697288b90e061cec00e801f0042242c48e92bd0dda145c37a84cd259d37c63be890b1bdb1dd46f5c5631239379e17b87489bc708ccbef4dcf8dde4de26d7c07f00fa020404189229b370e4cb6c4d7587524b626b1c70d27ed13be20d84ee9a8b275468f89da9a1f26cc68f89b8875b0eb46874d3980fa006c4b3c59b019d24161d292d89203025406989672bc923e6219852091eb4ed41cb979a8387070c048857122ea241449188f50d2e11942cb9451004215c421a849491eb23e447e85851202130c2be890b0ae223d448e854b0c7a34aa47ac56711e934ae3c198049a531c5437882cb2de53496200918c920b070c048890511fa156c47a4d1f8de65f9268ac8292cc5344e1db8d0e9a231e0cc434d0f845219ccaa041c38ae245d40e189228fe3016402a864f0c8a0a7a0e1c1c30fe232f6481858511f51fc602d80570ae21c5429084c30fd723ec2c189068387016c02a80570ae246a423281c3120e15dcb24890e8387240c2c089068173037412081c30fe21fac41f87ab2e4e004c05c4c2fa056093a5dcd1fd274d1b4e0ca819704de031218ac3152292120c8a14315890e12148a0406b80d6356c06486490dae192c36c86390d8e0c540c58185032235fc3a785511b360e2c5dc8da501b211cc69886d3023a32f461783711a8932f66cd839f17af2f1c2ae8bc4977301ac18a8d5b03162eda18ac06b1ab603245eb81810312350c26f8bb71ab6366c6a1806b01920ffc36c85dd0bc61b1c9ee8d91062a2ee25ebc06b1ab61b5c36c810f0da62f5c035950318df1b5c324855118ad2f5e69880d91b492ee6175951717ad2ede6ca80e51b491b4e02185e30bc22ee2035cc6f00d61b4c06e80d301be356c06880c90db21b1c6d28d751a7237ac72782831ba646e4701940d063e06ac0aa8d5706220c4c26e8dbd05d22eda637c6d301be356c6d2815d00d6378a630c15d1bc52fce06483ff0bce36bca7a831f1ac501ae369806b01be356c6d285c71ca901ae36980df1ab61b3436b806b0a362fcc6d2406b80d61b4c06f8d751c8a393c2748e4f019211ec26b8c6080d716ac36980d301be01ac06485df0bc210e46ba8d391c9e394c2488e5109ce373c6c6861f1aae137465e46d39a4e03646878d1f1a4a1b4c68885ab1ab6345c0358c6f0b8e34ba637c0c907fe34ac68986cd0dae34a428d84e71a5a373c68a861f18de32f26e7c4e70192177407d951f168e100458a4d11819254146948d2708e632c626b8b128da7356c68b86490dae1b4c0bf8cb08da7347c69285df0bc21b4c6958d111bce10e2688c0c907fe347c69286d31a5654146378d111b9e344a6f3c4911a4e03646874dcf89c603dc03394228da7347c6928d131ab6345c03580d10d9a1b5c2b886d32eae146a369cd1101ee03241ff86cd0db21b4c2ef86c7262e114c6378d290a53139c2944d1f9a26373c68f84ed1a2203dc06483ef1ba212046934d1f9b9e03241f78d131ab6345c03383ff1a56379c6878d2701ca34741418d1b1a3e)) (q (ReplayFast.packedGroup 6 0x5234a2993652b725caa407c67d109e128c9ab46a988b219f4244449f8152127a161ccd105820b0c1cb822519a206fc330823b126e24ec4078803049259dc1508cd50cd61a2c354493b8582334437482df05de4ffc1a98c0f0dda1c24a2887270f02620a49bccd10cc208ec66b836f148e33741cb8225058206fc3748661119a232c46292b1100620348d3918d049260fc69f82f306f2112410681431b410b0e3748397044a23d496583d5058524c60a89347300d24ae19983170de2601a494c03f27a124760c1814f020a04b43d480a901d25894067859702f9241609f812691fb08d406680b091db12ac2518c329023006c93987268eab1a44b5e94d92d651b06334943a8d0b0514273852b254a22ca08cc505023200cc21a4675863a552a2f4c04108ee11149a244d58c6e191c13c44d18e061df49564327acc606fc8d3921c862b42f4752824520c5070e37493a081030c547878f1109023c3203fd5b70dba0bdc97a407d8d121634a5940498dda1e0c3a54047a54e0692022c4792189010e3aa87fc80730ebc010c66b0dda1e043a4401f8df615eca64401d8d0a594a00dc8fd0036011401c80470092007c16f92c1003a08ec963937b120a0084973804313722a8c54589db0dfa5a4c33d8655058a236446b88db2562221c409879707625b4c1868a0505420d4c9ce92670d420fa419283270c2e12bc09d98488087007c00e8905258e4b0437888fd00361b8c526804313b259cc4db4043803a007c00d92c1120a4b9c024937b11fa010c46291812d26266c4d983950762011402396d3061a0a841a98bac80871b8cc298567072a270a010cd13003b070c00f92c111fa006c00e86e70dc6343c01080431a8a35d41668e3b30960d4c2694043803e008400d92c11a1e0f04bd3968f0cf61a0c4548e3b1506390450d8a870f024aea010c38f07264b646a2401d8386007c960801b09aa0af416685e925ce00741c9899b00425a4c408402191fa347c00f82cd13aa270c20086610baa006c960899b0dfa011c022838f061a0d4c15e807f0086012446c88d711aa4ac440984d12d2e4e7419389cf048a08fc0918e9b2e5a49940ce401d8386135436081c309aa0af400f82cd0bd20074960807d0092020433a82bb11da0a9c4c3891d1a1e008485985e7217524762f4801f0036011402384d306a637c2476c01f0cea4b0400d88112f4e26da360c2bd003e0b342f492c111fa006c33d86830cfe2044c2b86c1135226dc4d192fd13692046166867513b11b0600d86fd0d0619ec15e801f059a17a447e92c930ae1b0493184bf11b6227c2b888ed0cea204452b48ed803619fc33d801f15321e04c2848118db64b0433a8a21232a29aa33ac6d10de21e043358de7251917a600e801f258223f400d89b913b630041c997a730ae19ec341867f14b62a8c51292fd153513560e1801d003e1bc447e801b2ee20e3c01086fd07824b6c1da89db044a5024bd382c5235e19fcc2b84bf1536296c9c88a6e89a70f0415392752d25008600f92c1076a26e200ec01d003e4b04476401dae32008400e44d191fa006c39982bd059a22dc25e89cc8043007c47e97450ace270a00ec4d10742199400f92c10de2006c00e802113561bf41e097192cc25d8c91489cf14d61a0c533873f059a284c2ef87050dba4bf426644d18aba23f20e1c8fd038627d21d6c6fd072a5db20e1c01b003e4b0449586fd11fa1ccc02280490e82347c6ba89571262175437382c510222574b4988d711aa22dcb4b84bd129625142cb89371276100425184d31ef1020e93a8758803f19d400f84d50cba23f4373801b00fe01f404080830ace25c41cf8743118a46041d68a012d26267c0e19451131d0eb6963893685c319ec34f401f89aa134448e86ed0e720b8438286910bbe1354408867511fa01fc00e801f0092020404194510c0e0db4979872b0f0614ec27c86dd05ba0dbc1d68dfd125624dc4a88355080212ac87542e189aa0b844ac8d1315350b8626a82e109a324a4689899085c313544af82e1072224c468989da85c3257c00d86f909aa204447e86750dce0b8455189db0caa183c1df82c10d8252ac43f84d10bd10b8600d867f09aa19d447e807f00fa010c023808101060b840e1925911b24ac444389830caa183c933869f054237fc49b49839a262572170c01b0cfe1be426a88fd0cea1b9c2ea807f0086011c040836d05c2183c4ae89b7045219cc716827485c323f400d8733008a011c02489831e9e3dec7b184d106aa0b8445b899b077e52aa4c1c8fd0092260c1aa8d131255260e26f90ec92bf1354408867511fa01fc022804901020dbc4af836d13f60eb46fe8983125527ee0228049154626e44c1c60f06aa5b14876495f803619d447e807f00fa020404181c324b2236495897591546183c9338a0490234b1cc0a895e89ab19d447e801b00fe01f40408083130606fc40884d5038647fcc0a89fb1536496446c92b10cbe28124fdd1ff010201fc03e8083038623f400d918f0ace23148c0898fa4b227ea26ac67513060e7440881bf11fa1b9c2ea807f01020db426a899f11fa011c02484010ace41e43c089b889ab23f400d8733008a011c02484d49023260c1ce8675037e261c47e86e70baa006c399807f00fa011402380490102020c4c781c306da26dc26ac6fd06aa20447a384d520c9) (q (ReplayFast.packedGroup 6 0xbce17988e70ace239217aca0909d627fa179d0b31e9e05dc2f7856712de24d43718177007600fc020803d0cca4f8c46688cb1006216c4068247049a0bcc17a862f0d7e1aec1a983d509c25d8c291881b2c6215342c78a088bdf00fc49f89790dca463c465880d27964ffc4d245ed871e0e841ca839f0bda159c51788e71d3627222f6c9eb0bde17b446f8e9b125d17be4708e9b12d917b6b8989c089d71c0c3bf447d922611f448d4043877e010c126447d88fa17b401f8041007a34ac31e86730cd619bc4ad893512aa1b9c2ad865f0c1e2524441888b2f5249c48c0888f10ba25944a1925909d622ba2f6c47d0f06468449f447d911a60542f789e3302e28ec01d803f054e091c40087fd100a21fc42685ed08fa460433c8a1909a22a44b498ca913625d644e945efb02a17bc33089ff054e201c446c38f0091201e3c1803b007e0104123880110fe46a49a189f28cc3156c024803b007e0e3c33089e90cbe22344038247054e29a4474905f13ad27a63c198050c7e4d0c53097df13a519861c786670f0600ec01f8225049a20043fe880510fe469c426865f25924d0c3c18a61150a26c423e93ad231117be2f78661302a28ea330c783235e4d0c51a45ef8a62148c01f8041007a472437386610bde222c426885d09c212ec25e84bf13d2292cc0a919714aa11f450751c9b02e5d44c0a878300822a1415390cb238b00ec01f804120f2597475d51bd8cd24ba28ddc66d0f0a4aea8d7c5ed110a52ba2f6c6550bd946a6373949088fb00ec02084590cb2128c23e48919186224490a51a3af82591a27ad1eb2d610c8642f84bd2e720c8427a519b8e0e5bc2275c4e509d613828cac03f007a0e64bcc5189930a286416096ed2e0117b601f80410c1e17b2359c67313f5188e11282c1007600fc01e985f077e20944118803101a093417986b30c45197632e92ef255200fc02086e10bdd460e18f970492570544495517faa8a0bac3f687c30bd1006e00d9560a2fb006cb19517b80365e52659c01b1965451600d985ca287006cb9d50ed803657ea418c01b106142ce00d970ca0cb006cc05505f80365d7282ec01b2ddd40ae00d96869fd7006cb7e4fc780364c4a7b1c01b27253d3e00d97109e8f006cb9e4f4580365be2216c01b085905ee00d817a9e23006c9864f0d80365a2274dc01b26ed396600d967e85a3006c1684e4d803649ca724c01b2711391e00d94c49c87006ca5c44c580361312651c01b1945390600d93149c7f006c9884e3b80364be2716c01b2599384e00d92a29bff006c94748ad803622b26fec01b22f937c600d917e9bd7006c8bd4de7803648826e7c01b2455370600d92169193006c4644aa18036472201bc01b006d024600d8090870705fc1c14045954211ec0224aa19d3e11cc74d438383062a8407680f101d24efc3458dc1079a597c1c192b705324764b7a91b69b832a84078877b0d5d2a863788aa10ef6493438187270e4a170c8dc4aa18036060c9df868b00421bc40cf83cd256e2a8410d81812372597c3c28dc10e4a4a8c35380270cd2076a6e0c785079a05dc1a987050e360eec35785c9054215c46d78dc12e620fa433f91830eb137065908b590ab62cfa6d7cb55163a156c59d4da19d6209048394d75815e11b245ac5d50dd20afc45a4d738dae1b3c36a86c92f4535be90298528f1b00f43c64d638e0e600a518c05314611a1622586849a8b1cd49ad499781b6265a682c0531a0934fe1c997e09a731b6cb4f4d37807e6122642c5ab1909347e01891a2950701445414179815a05e2354c4a30d51344e39f936e91eb089447a4d0f8cba501266ec39725c533463a88d369867178cc344c0f8de246f22f4c1390bd1107621e841c91fb119c47e411988a60462600c3c51bd52eb60ff9600954716646b144c785ae131a08fc6f1023d2a86378938095371bc49b44a998de2524a545c6f129350c3e378830e950f1664c3a46c58d8a1b1c36486c306112a0e0d796de94e71bc48dd4a6f85825f52535c65b2951299e1d896ca8def1bdc2fa4a6387825a3a326c6490c99296e02095a494af0e4c95a4a4f8de252b2526d5990b6e5c1a2f4c0f70229000e23b80030f5602dc00380130bd1291e19b933e9463038c6e04a25827203dc27687b92a491a162d9868494435b3c1ca83a11561286e81383d721c518a63c991910582522c314837294270f2c34a93a6940b1becc264a0186a20d2408496908473006c0bb94c5047127ee376874e93eb27d42ac928a93eb28c42b18a7093b701d401183b70189276631b863d0931275648788f70ac223fa4e7c4df01ee04e4a2e49cd8d861b2428e49c38aca23da4dcc25d03b126de337944a936b3f1c2418fca936701dc03a81aa935716e482249a995822ad420d8ab882f3006c11b8178867f0cfc36e43138de20c4a4d1c5012705267e38f87192905266e5828afb0aca2c324c8c0e92371144e0a89577287204b40998513290515d623f8d372ece15d45ad479180a21e440f5498f807635ca4c3c0d51b89211e06a8d6e8f731ee44239650930700ec06f879c92e300ec069878e92bf115438d840d07ea0c224aec15d0b8614ec38d95f709ee0c224adcaa10ce6256a4acc7090e55255e367872492a316145a1494b8e321c7ca2140bb848a02ea4a2c0db2ba924ee222844d228924de1b186f105a6) (ReplayFast.packedGroup 6 0x3e042d887349eab0f5c7aa4f4188f2571a764cec930ce3d02796c14702763cb279ac5bd0b62434a766c05501ce024243dcf351eae3b3443d8f58a51f035478e528ba7de4fac77b41a7834e06a404852898b7a435a753cf611d4e3bfc7568faea5070a84941460d8d221832941d30f203b0f7c1ed901ca50343d41f090489f2f05047cb527d81ae3baa939cfaf07c23e52915c05b08a20242910cb9b236e46fa7f2cfe529c23e0a90ec0f30121485e0a89216a39b01648e65217866e04c2902c241157d3b760268edc9d17183c56047c59d1603743e2520181ee04a23e2cff51f323a2c10382410f8a348a8fac4431a45473e12187b49d5b025475651cd85a200dc0d891be9f2f051409c8f969e6304ec0a48f30a393178c31c86d9271e0c4a6dfc0531b7d46be2248d228393185c0e451a987b640828cac10502614626ac6812e815b02b414c41358a2204d28afcf431a463e628a2c671256543de74087aa91a3013c01e878f0f92234429d50ef82ba5772321c73b0c8618ec39c86ab0f0d43ae4eb8575166109ee222827aa167114c29d508f867e04b2843c25f2d9924ae94f892aa107421c841820f0402423a841d0872106081485650878406084410690869fef08141088ff69fff3ffc101901a9f8f0ccca5d4d738a2a35ca7d3c6510a8e5b5276dc04d090610fcb274e8184224ef273ec0db00a6263a73dc2d31f8d39d685590f10d3643da19fc4fb067d223e73e8e671cea3a0473d8139063e080c1749200802f3b6c2418fa6801f33b426e800f002e223a75dc43f09022892756d81f01693a4e7538eff21e243bc8758e931ec13a8675389011dfd3a4e21e8a949d231dd437697770e8e19cc15d4a95890e2a526d7cdaf08f211cc75d4e6b8eea1bb43818e6b0e8e18dc3b585c30e4939ae3ba8c8502b606ac37a808711720db26d7d14d08f63b026d0c3fd05a134fe77e848321a13376c3c848509023c5a668d3432ea1269637689a4993f1db431b8746990b1dd437687030e4d32062228002862b0c547498da08f3308941c992c90f3229aa627c39b044a1994c2c837298831decc174c3584521774338865085fb1bc417e4a9581a628920e3c5e90f861eb43f681c9038e01a454a4c2588e6111406f84b310aa214c41c9291239a56aa473c0fb0896239a611c211007a050ca2b4c218c92190424c47bb8906565c3dd841e983700f4a974c1189d204fc029803b01be57c2604c43d07de120cac8841f10961ec24cbc0e308f2265c3ee87df0f924a44a1395129803520ca634bdd82ba14ea502c2c107221b945024891a93e1a6c4484bb58d225af232fc1bf26024b1432f4bb385420b82530c02d14c12e6e0db81fa973340dc23d8e8695234c5c4f18434950b1bf437c86fb18212226255888894f703ac0484a6f94de39cc06e8f5694df037c0728e6a948715cc5218b6494d329a473980e31ccd29a606f80db1e79298601582dc94bb183c64045f993c65a6c20685f894ab06d40ef4a4b85820c9e1cb832693af16ac4eb4a43af0a2d4251dcead147608fc1228ea094772974748488989462e6a0e1c1c31112463251bc245146b179c55f4a2f89ce239a50cc8ed186a313a476c8ed1852129c6124a0f9fb63f9c34d8fe885872f745d182c3188115ce5078b5b0ae62d3a507c57b0aee2d0a504cf1d183a3b024ffc63f0c6e49da192c6fd064917e60da85f893e71c14bf749e9a9e215f42bd8b268fd71fac14e49d3993e274a4f1c033006a0b724ebccd10aee2ca24e9cbb5190a33ba4e4c5e708924f921d4c6f1059a0ea4b1549c18dca0e64c1b496da8a647644b649b18de20d8c39349a583061d2a4cec2c107220dca4bcc469228525be9c294d0810b02141b6496d85960d8c1894965984230242558c1a92b72ecc9ef8b9888e319ec11282a7077e0e4c65486bb281622a423849558dd60b04c2b49498d2208cc1e281f92796300492a80a9053d1e361608a7a8eef0efc906919327991c4e115962682071c543899222801b154408181208017087410d8270801319ac34387770d4d001e006800b0012001c3c69432928703dcaa6493f80760374927493581d255aa497c13f088213a429549138b76052451b48e98cb2221c238863491cf04fc61148e581be5752314c3990c51237e3ba8ca4911f576c23b9468911b03ec0b4488b80b206c4786487f8bba1bbc36e485da7961be40bb8dae909b19c4a1d4807807a0504070878e8fa30804a3287b7018e003c00887d0900b0564aee473581a65c1c60e46f784320c3a35fc6ef0e4d1aee112867b054e5de41254669814a0312331c6e9037e34fc66e8a6f07b25dbc40546618cd21aaa2f6c7352fe911f638b84f4849b089412642f388fa17b4179465d8cfe4b52317c7030e5117b62af85ec8bdf00ec01f82a7048d17b62ae89e285eb086c1b642f388fa17b41798a2f0ace27aa179c91305e617bc317865d05ea1aec37186e511ce290c33091450efa5fac0e886f685eb197435d88050d7e47dc3309195101a232ca45915f0cc60bd2402c03b007e1994112935d2cda093235fc93f0ace24d235dca350ace27ca330c9790ace25ba317c6f90cfe0efc32e922711aa18a43179841306e5d8cbda8663133a0af449a896f13e60d8c996462fa44e235431491910cba1adc371837312f228d411291f7127d17be4e485671381)))) (q (q (ReplayFast.packedGroup 6 0x10dc5578f3d10f649cc1f08e751dfe3f742d8929a955f23c45578fb10ace3e42834ce6104b61cec137865104c6602414d848f28213a4e7308269109a5d4254aca9524e60f847494f5da35a5d5a30bd1ad0c2d3d5614082872dba3cda129c26504a53a1e743906920ae082c8564f3d9e7a3b2c4864f3d9d9624ea730d1ad0e3a1cec1d8847d0c2f5d5c0ca448ba696122a258c2fd1cc1129625284b11655184e309861716cd3ce622a9751081a21341f9825697c7054c79c48f191e240ec79e90451f2a13b45f14f419e821b64320973f06fa60227a0c73b0dba47d41bf96af301139e673c83e107be3d72610d50518410d3e1a791a89ccf3d047334a959eaa434c7ab8ef71d3e433454a8fa8a0fb08545cd42798c72192c13c43719e820dc2655c25504ce194262ecc5d195631742518c7ea0db18e432582769e731cec09793830e1e520a796c63d270d34c631b978c87ef4d2c1fb4c099e5a3ce2577c8ed077a2bba21bc453086d095e12b937e941703245058d311b4a368c6048d1687ef1cecb6e975307ee4772806d00d07aa0f84818500da1820f5c80645ff8cf617fa628d5b32b5e05f25c4cb7b07223144b0d8b88a0cf1a5414c4fada0b242941748f5298330f1c9e94809aea60cf427e8808981730642538c0a95df3b2c577426d9f5a437c191908a84b309b412c50618c7a5c5a823c43107f22a4243dcfd71dee027443d8fd7219a3ea485490d30286342a81fc39520da44642f39106a02f2ac41cc8ac4890f43148668ef721a63a7c243963c9fe33d04a5f4f618892110c8a04eb392023aca7a0cf4121ca0f4c8704e73a97e39cc1f083d921c93d367a68f611ed60ba48364f83a1e641f41748f829ebf065413181969e7b3fc479e4ec79ebe3b1a7a6cf6105ce0b947a64ff1a02e0ba47f850378dca614a7b0d0671ec20bac870501ba806086412e93510db9403e01692c49feb16c475e4e71807a010401d8e709cc3579ca1f92c08f8b39843e24fa1a2b610f48a54f4187ae0f7487e4edd80a63b7279ccf411e5604f479c4a3f863228fc7d04fb19d962c627d1c88917053e6ebfc837897871a645e884a717853d0e2cc817c9ccf40b480b83cf2041266e733899a9d0f41a48304e678276051c7d1869b1f6139860708e608f8b398407280dd1d0d072673387c50d36072480b490b92163e6a3e2cff52036403c7a182e90f89402601796d09fab16c478c4fc18b7a16c48b44efb87c243c2751d0c91df63a8a19ed6dd238606dc19e82dc9e6f125c229928a9daf545cc4c8abe9cff3b5c8004e67a3c242d48048e671cfd2abe8d7903f1e6d23d65648af315c62abc578860f11e93e867d090e51f820c7c84b4fa19faa3ebc18d8fa09fab0c74191908c950740dc7758f95202e3f5481090471fe240ec7fd809d01f60b942f383ef15054b16018817c9ef300f40208f78a577155c2b28b58933704ec0a38fae86e33f54810902d06e2266a254c4b109522c62548c5e12dfd1d7e39d82972dba1d7c54852a981c6013c09d95ff2bd54a9e1538abc8fdb1fb485a4ed9809e3b621a7c34f21c20f7c85447eda3a247843f692a6a35340248d49016a5171a4c24d849708c610d249dc0e3034a1f843f1879f146224ea7cfc04f1f3d39a67348fa8a4fb038494550b5a16a3cf28d7d1af25153d7e1f083d91ebd3cb60a08f2ca3eb1cec3af837b0db940fe81f903b1f2a3cf48fa9046a07f1a6c81f51af81ca49f2834c20f040e083441d9068a2bf40e47c7c69b206d3beeb1e8efa9daf39fc8038f8f201e3b5c773803b027a11249544f55a5763d5279bcf37200e3e3c8d7900ea0c320ec830503fa2be10fc81f4e6781be399a52aca5503be4b062f186dc907707f441d9082a577111422690c8a0c308241089060a56f2c6c2558b5ca16b3cdc34d8f428fdb457c34d8e66869f0f741f090b4839340248f08f951e7a411c7f882e92c821f0c15582a70fda07241a743f787ee10c27cdc1471f3541de01f85e7089253f27cdcf9b1e9a3a3c83b907d009e03dc06d844904221e82485c2e912154ad622188d0a55b0ba48c152a98f3e02543d595aaa54f47446918f949f3f014c0288f9e9db301440268ed894bb297463f52a58fd2071276bc04f1dad4a8e02c821501214a860748d08a53f4f0c7ed528f8956129c4f040ad815a05f275bceb712023c3a204d221053d000e23b95db00061eac30c883908113b5e0268ed6a0ab082c10290549fff037c0698f1c9fef00f4a964f919d962d8a7a8c0e3251d3d060a1814102723e4276fcff71ffd1ed676087b51e3902d6aa780b5012a3c5273ccf5107ba3d4a485c14702361f0c3d68e79016a025478d8f0f1dbe08444854e799d7e3adc7a08e7894f7015453d529dab5e03127aad0d5089243127a0c211235d122e24597529d93037c7644f3387ba42ba768c31f06b93b3e767916d08864572767c44d087e458a764c0d31da1398673080db01c63a7a730ce7f01be402272fce611cbe3b22765c4ab094e2c4272fc0df01b2397a764ce8701a63baa730c0db01c603547304ec79eaa3d42739d0a907ae42fa736c53f0ad139a6aa490a9063a42fa4d8c7091361399e804900f1f1e11346914e659cca399c7648f3c9ccb39947688ec71d9e3b2c2de831f15dd39967968e731cca16f439a8aef1cda0c7c7344e659cca3d047994e739ce6) (ReplayFast.packedGroup 6 0x572414c49879dee3d5c7eb90c509be261a4ccc99918320a9c55d855b156530667ad84df21952f8e19e8b858b1e315a4cccb2509462c4a19ec081235a1c0c4cc93c92f1e1a4c5c28e6b0dda60141db83b5075e065431e86d327f21264017802b3052133419e4b85810226649e48492955f1b7439382f725e5266634c91ad28ce3d744cc8f5f057526a6577847c933302042d08f5d0a7a0dc4507819528222bbc78e809d1f0a03e464b8998911f4aec5908559162d209e74f804528323bda3aec0eb10211c5e32280ef0cd111f694090d686e3414c8084081904e56e40ac837101021a644d480ff024211f43be81590d2614ecc3984650e2d11f6378888f0d26166c2ca87650eba14ec38594670e464d2c22982bb08fa606c326849888fb1bc4349847c9353209c1b889a92e6e1c5e0ac86930e761df438b871d0a761c2cc39864908c6119c8f584f505a24fd2413c82713520dc434987170e3a60249cf8e7f15060a3cb6e9829092a11943264a83a9be193424d48278efa0dc434989a90102223cbab819527f2209c062447d8e7645f40b78c1904660a5c0fd8b9b08f926a61b885950eea2aba447c77d23591d8e23c8e7686e31df41b84617854e2ada1b8d467235a0dc4391869901020aec30b818b03222e1230bc70b235a1dd4447861717c6033a30bd4670e1646b41b8815901224d2c87688050e461a6404082bb111e06ac5778487054e36844d4903a815b0a64056864b28850dc604091ad0d32519c15d87230eea185c5418db92eae1d8c38e87170e16223c990873b033a0df473f83b92b7e330c8e48607288645d41b880ad053208c47244db9814603126d0c2a707c23a821fbd1af07ed302e76385bd007a57b230bc081235a1dd4385888f0c2e03145f1c02d18152a0e4479496921716f4b9148f19966151c478488f8b8246b4bab80810d32519c15d87230eca39cc2e08aee891705dc2d0447d8dba00d426644378ac62ba21b8d1b717360c4a12ac3d52005043e07e97b68103043c040873b0d321df439187170e3a1dd48d694670e1610dc0ac8805030a43b40c58371292e1d8c2459411170a56e4b2e825504ce0a045778a831b7211f48f586511e8a124a245c15921da1c7438b8495092e18f432480a708c60a1c23e91eb26c600da1b8c77d0eea2abc040810f086e06143b283890efa1dd40c5872315de0dc221bc77d0e161c7438b8723021e020439d8437292e1d8c44791451eba2f8c2458f550e76377ca218da1051e48ecb6e890a9b43126c79b863d289e373cb6e936323e12f8e040877d17c5328e7d682eb05ce415a245c081021e1df439187750d3210dc38e94970e761d8c44791451eba2e14b2e830d24762bbc7a68ad915be40fc56544378efa1dd438e87170e46043c040873b0eca1d8421b934b2ea65b742458bdd19463fc4249859b15dd328e12a826723b910de5f18aaf01461cec447870b086e16842a3854519660ff436e8e49045606dc92a4be39eba065a485ce7f2efe60a4a59488faea20994a0f410f8efa223c34a9809021e056429d807b0eea242c1408be301fe0484b418c0b9e1a124a5f1c10f02b246b40d580810331242e040888f235a519c34a9809021e0564876890b0e4606ac5c2c34f15df3b2c7d884a316552a5618f87d0944b3d740ce490b892e60b41438f2c911f02042e087650ec246b43918775111e1b64325906d2aaa4dac93b91d702b22a640d58dc1154e124c0ba88fd281a242c5778e192ac63692485ce0d2ac63672447c5c1111e056429d807b28ce46b4876871d0e7611f43ae91eb100a1dd439180810356124c7a2819911e305d42a28da10db9223e2e0810fa35a0204bab819c81031df4040888f0102043c2e09373031262ca087c77d0102043c447d3731709043e04093730b82043c0ac853b00f621ee6598492821f1704a338081021e054cacd83b119461fb69328194821f170439194670eca02049b986410c96543c93b85e10b82178c0878e490925043e3258641053e1b5c36c810f1b82033465985a08ee70a3c24d475f809e3b72258c93b1ec257b21fbd0b50fda137c81c8f8f200d099622a96b681031df404041c9a1063e7c3cf408190f6062439d887b28ce1c7438b8be30d2a08a49cf8f390102451425881c904ca5ba4b6a41c98e2e1a543b9939f22ea08a438e906130e6126cc16828f07621d7a040cbe30e2e21ec8d693210306397c34a877307761c7439d944322ea47b49cf8229030e0584a3387750e460e3c11d8f39228a12c40e482a104ca0a0432896d507ee3b642a4843707621b7473282bd111e23c404084df12163a9a040d1411f8a02048a48f0f2296110c51248f1991a1a6450c8bc318ba0dd437491a7269a20b4b8d8c0a911f30248e888f11dbe223c23c91ca839346b499081830e3a1c5c391873b07623a1c0e48a9508a6411a54ace7118123cf454a4e7fad0a4022258c26b04ae12c42a496d49cc3054c8ca4be390f61c7438b87750eca1d845f182290e76510c2cd8e61274e09941d58fa69cc30eacc0d4be38e7608a48d69321274e0994328854709252abe2cd849283931f1485a81c91cfe137c8af487b8d2a1c745f18e6104b61cec13786511d261dd4834876510f62abca08487b831e098c134884d04de096c3ba871d0e460ec40c88e8710f62abe232849290f730247a5875107ee)) (q (ReplayFast.packedGroup 6 0x433495a90d49cd3145c39c8998904f209c73882a7157e3adc30785e7172611ec74744cd9eae13347344ea1836e087a53ec2a714fa0f547504a7d9d663c224fac9f514f93e7e9af95e10a413e5622a96109f234c9ca248e0c9f1f1c1c9464f838c6e18fc14c4f81a1863eac18e90ae9ec318242194f59836e1822775c4971d0e451a54acffb1f2a2a547754e878c92190424d483b90763a1a7aac73f27292e8e5d3855517453cde8aa8f372195223604e888c9e8b4dd43c34bf78b7a2fda799c3b50f0d3bb6b8080ab0a9d2ea61db8cd11b5e2c4c5d48ab29b97037c6e54ebfa2d6516c86d4eb99dda4184c234e759cea3ae474483d51d7d3c96bcb8fea9e33113430e47359f023af478c81410e693c6e80690ab21ce0f6480c4def9ca237bc34d8e5a9e1f43c484f8f8120f64ab47e54ef7832a05742e395cc85c3483c90882e09ddb418413a864709293b7e2f085df0c921904c154e699cd23d5a638cc8718e616046384eb9a26244ec8604e899d123ae42398ebc9d1311e423d9148973318dc31f8296869353649a883488ed31da45cc42b19dda3abc74442af85620abc0484ebfa19e42ac7ec8f59218e050cac44eaf9d5e025460e94212b5658248a44eaf81b2034c75e4e939e323be434d8f2497ff05dc2d1438187020f324b2c965077e0f045ff496592ca0ef46184e858d32286462e8bc30cc63e8c636895a91131a6450c8c5d1786183cb3d8889172539c675f8f1b2c7a452a0e9c1d31099383642681d304d2487266ed4890d4111f61b88dcf141e3b7c706847c862b0c54a9f4c8999ba61ecc3c4c5181b2039477e4ba9854e30625c2c0dd01be435a478d10d08ee3aba245c6572426614a1bec6bf2d7d02f657790d6810302f404092fa867b3e0c7f242b99b5e43d47c2915d229a050cac341c9957e183c5d440bd867a02f40c2833d017a03fc04081c90572166c972981a8573187c38180ff0e76122c972858f3035072605e833d01fe056409086f10e06020439d81c90d26166c2ca9467235a43b461084992d423b120e4c08106fa178c2ef80bd067a03fc0ac81210e0617747878369039251aca82966705711da623c84731d090df619e80bd0e760204381837d170a122e07f8f33091639e4184437d830e58ba15ccdaf313a0ae4644434f91724cda0fdcaef22d9072645c81fa817b0cf4040834f0b1e170c05e81c90e761c0c29b80a302fa0df4012872111e10df629c853703120df40778f11055e31421becef706e102f61a78595067a163c0e480bd0e4214e438180810e762f8c3b48d7506fa1bd428b80ad288639e4adb4d75a6463d521becb85069d02b69799337042e02b20e4c08125c902f634a834f0b86067419e834f0b2a163cb3c837d20123a4c37796bf1aea39c4adf86ed0de21b1c2e1959b1812020439d83b90476094c6d787c51b9e02f43d58ecf03920164147875f01e6472c0fe8e129d271c0c04087269d23057c29d40d581aa036c7314e8b9d162afa1bfc37f1ec139e62a2969899472cdc5b18567163128966d79881156523c6a218e1918f50d3e19e8a2501463d7438180810e7606243859467235a3a4c6dc8f450ed23e3c2cd8547196605c412c88f10de21c841a7827d04ce47521a7c371261e39e41a7901d19462f0a478ccb30a8a1c9c748815f21da23c27c7ca2501020cf40c48f8dac5e124a7b0c2f7077128965128f450ed20cf439d837d1ec215142a38f8d0d8e1bc437683b904a63d1419e837d1ec215142cd91ad26423e3437686f1077208ec0408dcf15de240478e4f8da8ce1c2c38180810e7632cc03fc07f0e4d3d867a2833d06fa020438191ad28ce1da439d85a11ec21bb42494f618e4e19340af90ed09320a1c7aad81b18f6510a7a2c70301023cf634a876c9e732bbc73944cd89be4312258c93b2bda12c47d043f587ea133279bc69b22990e6e56f8aad07362b2a799d6b11e1f1bc43934edd9dba437277bd30f25063cca76fc13b028e3eca76ed0890bf64342763c69b227d3b0693e91ae9ccb080c849433d9cca0cf42c7804918ad399619e80810d32519c8d68e6505763b0437693b89d830cf48d697571cca1a5404088b92706065c0ac853b08761c0c3b68281050e3a4c249853d0b363b02762c72723d60c22760c699238a2bbc8248fe71f9a42848b68f1d1ea204ec07d8aa9013a1f5c0b44e65867a0204b178e649d4f2aec55e8e9f8aaa2ada732d1ad2eae02041b8833d0926166c5778e649d27115420a853b0dde4a12748c7272b6e4bca53ec9f114fa157c52f4e7780f22042732d11b07be435a70cc0ef102138366d785bd2be9373e7528ec50d363b026d0c5bd2bd913d627a8f5a992f03e4b1f44f59f1a1a6c7c2433d81021cec381833d1b422e1427a4be38d2a59e227ac0810e060cf427a9467235a3a4464b818d032247ec912869509261db4143853d0b36397c5778be289eb0cf438180810e7613d42c78c571b43145c4cc42ff82b2330c20a935f006621fc17f812089eb0cf438180810e7631ec4cc818d0926166c57784f5192f1bc4181872689eb435c63d84f50e424a025f1c3b904763f9c7e68ec101f650524ccc6ed076a13d219ec70301020cf42c785950b8614dc5f18999032a276e37680ef13b620424ccd8050c6e19cc31f86ed302e14e42d586f50e0646640ca9411133241244c392811172) (q (ReplayFast.packedGroup 6 0x34e2054c0ad130e02a43918c7b015a1c8438385350a6605f439e84c32de6072476289d509ea03cc1b880b9028250440c48ec102da2bbc05e84fd1f9a0aa476788d081e7130c39e87070356060c0438551155e11ac234883081731c8c3908c7b0e7a3b141b8819506fe05d405c80cf2b5203ca0efcec7226503ce57780bd07b244ca05ccdcf01e607ec7068aa115de02f48cc95a321423cdc6d780b920fd072639085351ac60cbcc03417d892602b605487210e461c1c28b9805268618f43399199015a130c2cb96f30aa2568c0c48aef144902b638380a90e421c8c9a19199300a18f431b8e690a2e1ce429980ad031e3acc0c481c90a2613dc27e987f07fa181c4ec82f703c20ebc369876c815b02a439198050ce618dc3838e690a2e1ce4390853502fa087c1da83af1cd61dac3b6819509ee56dc6ba80ac82fb02a439198050c7a18dc0be95cf13b213f424d417d8e46601431e86370e0e39a428b87390e4205f424a81df093505f638387231cd2601428b87390e4213dc27e817d13b1087e2d28ebf2ece16bc4eb8ba3054e435a05fc70710622aba054c7070a6602a40c3818d017e087c39e816d0a02064417f847c843f1c1c05480bf1cd2315a05fc0a9031a061c34c80bf0f0e087c26185990a99087e054818d092602fe05486430e0e26643ba819126e6599c0c392530dae177c2f0871d0a66554c3e283b523f620ec4cd81e108fe138c0f884fd017e37ba0f8c0c9008254d4a8884b10f1e541c420841c83c3169447c40bf929e03242d8847b254e3472054c0a9031207840b68493017e3e3a0e4c3711d7e283c2d895d0817f02a40c481e102da124c0f080a9017e13e40f880a9031e02fc27d8c0909f214d40f0871d0e0e14cca08875f1d824dd41da8f9f15de4c9c1fb883b1ef239c42588fc126a60a9c74540bf83c202a40e48505017e07c67598496817f02a40c7871d0a6a1dd43a281c92822275432187070a664dd41da83af1d1e4c9c52a8f3903e20f3404884c7067e02fc6e041c98eea27543a280a9031e0784321871d0e0e14cc2908c091d663e7c760932707ee07242148e87076a0ebc41d821f1ce612a46058f1b0b62243210fc3cd0d2e029441841c99d663b047cf83f715de4dd41da83af14aa3ce41e6945103910786054818f03c2087c2cb89a8843f0784383928d092507860f086990f0e166424941e18c861c74054818f0eea07840c4859713aa13dc2a89253014e11a4418905f079a3ce20f0c5350a0213f427b80a90e0e14cc3ba87450e3a063c604838f1d661d7c0f09375076a0ebc74783f71076188a0f0c18f1d663b043a2871d18124dd41da8e8f10763a9c1538e7081531a6405484c30b2e078410f854d015e060c4d440af89861c1cb42963b0a96450c2a680af0c921cf4299871d0f0e510c7aa88311012587c8f1421f83c202a42cb84c30d32166427e8787043e060c2a8826515de3f9c7c280f90571087e34c878713510786383928d03c21bb4054859709861cf4383853313aa087c2a596850c8a1924057914310621b74a218f551a720b747ac9308843f14d40f081830eea27543a286ed0152165c261873d0e0e14cc1c7857109fa14042a39375076a05d465986dd043e4c84043935124125d441fe883107023ce210fc6ed0e7a32cc36e82bd26ea417c3e281610d3203cc0488349082a0cf410f920911420d1c47681bb07760dd441292631006236cc1c967512b50d26376873d19661b749ba932707fa29547508e48843f07f420a833d11420c646048e71043e0f8454a421f9dfe3ebc3e8908c83c31bb405484c30e7a1c1c29a855124a61534327864508d611a42cc84fd13aa20c430381950356573cbef8087079a4cc2054c0a90925077e27c817d832a510c7aa981a81532ea434c81e1015205f4957878682fb0ebc054c4930a6a078453086430e3a1c1c2998745076a0d2410f8183201e40243e2840d2d3620ec0ef8487015205f408286132885121e38386971505087e29a926108fe190c3838ef7032a125c77581ab2bc2021c9a8821e881f0f3447e883086930ed43a281e114c2190c38e85350e0e14cc28083490306403c804840d2d3620ec0ef87c50c2626021a4c50109ee275429a926108fe190c3838ef7032a39040d5808726a24824ba8821fa4123a9c41392b7054e0114751860f163907860f083af092507862498a610c861c7429a87070a661dd43a289d50b4a0ed40f08183201e4024206969b03be0d2427d8505020a05f405480f3081e02446f79437043d0d2680781df201216944ea8349015205f426294430a42177c219434981e6024479c81f183e20f320f0c7750b4a275432185350e0e14cc77b81950356021c0f08505099a0d2473a840f8b4a2bbc24390eb254d0d262078415300e0d2490444cd879a131c71f833e83c3169438385331f3e4c9c0f08aef0b4a29fc53e84cc94ff0f34a2888270aea3a4c7578ebc94c30edc24949d1a76e601a4c3c5970925184eb3385dd1dae17742ef94f71d1662ac60485dd0bbe53dc90186131a9223446b349818d2e5b524a7cb17164615dc58c46d389ee13fcadb95a914c21b4a49dc32d0529188e2de893b13a229fc4a7862313010cf6548840c83933adc19e8987054e072275bc5b11df63cd2759c3b727f13a3e39c840f082a1b742fa8f912b2a4d42738cfa91eae) (ReplayFast.packedGroup 6 0xad415b8090815303ac376801b05622ddc1c79375076a165c05440eb80362cf41c7801b015e2dd429a853301d61b8c0b88b0b306e2bd448c8d29107505c600d8b76815f02bc0b883270d0e1dec9238c1e864f02bc13fc01b16c102be13f83af015d09fe0b8873b0e0e02bc3ba86ed04fe10bc34392b929ce0eec27f82bd15fe570c33586ed16725e4c1db8ad1064e2ada217c27f00362cf213fc171015e1dd45f880af302a006c13f40af911e05c42cc924d24d21914057924682e305c4c0a842f166e2cfc24ac5651625119e57f8b3f15d2343c59c442f82e26054651834f8ac60d3a207c56515f50e162b28b10869f158459041f18abe2c4a0dbc369012105c600d8171075e044a0b8c01b071e05c438e8f331e8a07c42cb8b7716c202a658583bf163e2b7456180a9165905c6383801b02261ce437682b109865bcc3a393430c7a5d444ea92690aa213f40b8817507fa00dc41881b7079a2e62158c01b054b2d5c5b08557163d0a7e5ba8565163d07c600d81f116c209fe2aa8b5683e333546628c3d173e2f641df985f24c6236c913923716de498464c411396ea2cf42b18b6081d72dd42ae856319d502feab686be815b2c7c2508b2c815315f43418667044a598c9d992630d724c7a00dc0ad01521a6441383b500364dcc8b98775069e625200dc0ad01521a6441383b5075e0324c4f85dd0bbe02fc391801b08fe0aa42cb82831d660a1c70492bf0fa2044c0f8818723f603ac2398a5d12ca16f46ce41f18fa2044c14192bf01920ffc27188d1303a01ac60482a504fe13f40f8427f853e09fa152c0c91a2e350c26f847c853f03242ee85df0b7a11cc52e427f9b5634b46bd89971cb5044e7018da507ae38ba00dc0ad017e1c8c29980a90d32209c9b99173076a0ebc064989f0c82192c2ef85e10866006c0778bfb03224a8c14f83bb0226394c6e98e031b7a29146ab89bd0bce1f9a089c5dd0bbe2f0c44494fe803702b42f085df0a6610cc41381a3017e1c8c33d80a926e60ed41d780c907fe627c2ee82a1071e006c0c6818723f65ac4a0680f5054a044c62e8e852a2d044e95f80c9008236347228dd31a4e36f4522809707de06bc3c840eb81920ffca9a8dab1ca634b46c795f91af5006e05685e10bbe14cc2198827017e1c8c0549373075e03ac00d8501264650341e683848037060c32480c907fe1b3436b92690a42006c15840eb8d3245cc3f640bf815202b4c4f8e5501920ffc36685dd0d8e14cc3ae82a9313a3172056c82701520ebc39c87070dda266405f8745015a1a5c2cb80eb0fa25b5446840eb904e02fc056859701520edc34b87450e721c1c4cc86ed075e03ac27e84990fa25b5423396cd032903ae0548827017e02b493086970eea1ce438386ed075e125c775849b00b613e4214864f08ce20c483e8ce4815b02a441380bf0e8a1ce405680eb015609fa056c6990152209c1db917324ca02a441383b7017e1dd439187450e721c1c4cc86ed076a0ebc15089d5015a13dc28084fd09fe169480d97b32412044ca2181750a8e09f4ba883fd10622bbc51f88f4822716940ca87172c5102b641380bf0eea275439c870713321bb42998113081e0624a218f9f056202b4b79440f8226209c05f869901520edc3ba872322e61ce438389990a6606540b680ef2cba121c9518aef1e1d044e41380bf01520edc3ba89d50e461ce438389990dda14cc1da83af09f61414ac6849520361b740568113031239fc66182b1890e2bbc1588e89081e1cd2089c699032a5ff40fe8487085e044c8188ff32ab1044e25280e30b7a2cdc5958ad70952044c769442fa26241141eb90f0881f3fd47ea93332842307205fc0a9104e1ce438386ed0a660ebc4ed875d0f8a1a5c46f840f09ee13f424c864f08ce118c03f9277053e085405f440f8d2e14cc383875d092e3bac541849b00b613e4217842911fa193c408840f20ba021c5cd829e8ebb01543ae47c58152209c299870713b61ce44cc84e3101214046688daf1f621f12404c6990152209c1db85330e0e1bb447689db101233446d78b1891db03c473b982080ff1bb439c928d043a01fa413c987104d1256283849491a33d7cb7148a18c1223e2413c0a90d32124c26188270e3a1e1c3868599150e3d04299853524d225e441dc2af0771209e24984c30a7a02a43e884e315de412441385011f9a04ec41d80eb264602ac2a8483b9f9a3c74bee8fe70312061c3e2482781521f444048ca28fa3057493240b98fa202e42538c5e9013202482485b122d520262d785bd20a109f613e82890ca11f4625580b88f8b3e145048bfd1f99127621f849c8f7710fc3dd46d387de10f421046438b6e0692311d5c51df9184e3ee87df0f924a44a1381268aeb4a444a244cd81f6544a254c9090951131e4929835122912a648695ec892b054ca41908e890f15d4bb389d7166111f606f8c8088e3038c526441d8cf635ba1fbc6db14010dfeb33895e86ef037c4ef4375866624aa003c0db000d0dc633594cc869319642384347809a25c219fc58312a10cf61d38d1e85ff0e541bb42b9827251da154cc211d0d087e09c920083f7050479841e18a62466a0e4c7071a21006e02a801a837b0e9c7b1417d808206f20bdc3c502f503ce06d898e817b1cf47f540b9995e128c64340ad89861cf42a58f0d2d0a191461981b71ec2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eda4d5c6e30dc230ea4d4c68f2d79266e36088f90e59266623584690fe200da4cbd1211f7e139c892498f858a5f641924987883662124c0d2ef0e86199455f47a5897a1e924b8c7050dde1caa4b6c701058a22da4b2c95f0aa10b661df94f90eb108de11b82d90371257e31e86450d4d23c6478911892b71bc48eb86d10e4d256636486cf0e4d23b647690b092af120c8ed41df83be430a4a8c1fb1f2e3cfa4a7c0d501a63bc2495d17307724f2c99b4925967a2adc59d8ad12d562ce248ace470aa124360868e78921300f401d8e6e91f3086c0ec47c58f8a0e541cf8aca815b3b2c05648f5986a08a4a7948eda5ae41ac9028ea89113025c04e8e6290df2a84acf439b8c7a19143554397872e0e6a42dc9c31482270c2b08a0690771c2423645e78752179a3c6cd3128610f3e31f86470d5509561e7901f04aa404a3b9c7190e3e0544ae043a3b0ca42f41e990c282035bdc08094d2872f405c1cb83a316191d6e27284410a551d5e07b951e8e9f442426b84db1ecd104e20a8413011e5602359cf75225118d626f8f88869f3ff481e40b981720d3a316c2d50a831c2443f445b88b616e42dd902c8983110c8ab44958136026431a446d8de25262133c2671be1117e542875688b744bc2de902e8753158c24a400d801a1b1c31c874f092632cc006c46d001a1e3442d875b0d6600844fd883b0c7e18f431b94d70c5a0ea4b16816117fe0eec5218b613072236446a888710de38f45a8845b0a821304bd28cb688b7116c22f8a5d18b61c143b986088c5b20eca6b87390c5a0e2c0cb86d10db60b6c18497208c5b05845ff8a4316c219ec1538b510c5a337c5f0839d037e42e495590708c5b130431692d50ffa235443785410c66116c63f8bc9073a4c023adc6b300421d6c42dccef199e156c643475b9076216c1c9875b02c222240cc80b30d7522266758c830ab6332a42dcc451852156c61c483b974a2e742ad8b9090231becc3087568eb70efc9b8926311b61d6c1a48c7130711d6e670875b19d51e3674d800d08da1acc0108b0516c22d942d1cb1906922af2006c00d0b461292006ce9b001915ce39b878c801b11b4a6b89fb0ce600342b9471d961e0e4c56345738b4612642b988110cc623d438e481190220e4c1ce8aca90233a7c55d471d879a40c42dd9134801b11b4408800d169e27ec33984e196022d2c58a8349157100364fd867329ae00342708663161e2b1c47a83930e39198ec35881e89c30b0c29284e1161e2db45708663158d1386444883b204500362bd86fb13f619cc31e94d7001a23d43ab88ed11ae058442d81970aa2209c08895b90976207c38e839315fe2c1c46885250dce138238ec3cd0e3a407a47ac3bb2ab625b4adc948c91db15ec37d875711aa4644413937115fe158457d4827956e1584559481f85960d8c9d587092f3900362bd86fb13f619cc31e94d7103e05840cb8551001a055ca47481f904e23441df9359103d234657f8b0708022bea444cc5317822e2c62a81bf073a0a9c7f692ab200520ee1c883931701209e41388a50eae20c61df8b0a904f236446a92b12322207c5658b07231a2ac240fc3bf26e24f345564811804211b62368ca29013195c33d881e8fdb02e4680446d89263a6c23644a997420e4c61f446d89521e1c2f3846d072a103a3e2cb0d07222b7a254c4931d3612a229ac665103d12a62548b050f8a14d42548493157a2d945b18665077e207c3418b2b2e6e0584bba8b368f8b12a458285710a6a12a45b18abd16ca2d141df8791a48a235438bd1910f26313a29ac7170952124c3e28f0d045614d43c88b0516ca0efc4f491008f2308ac1e6868b05661e44b2f47c58e2e12a424985710b4e2d8c3e2866d08ca1a246f8816110422d923e2cc390ace30a23c8d4112d3906de1b581b68a431b244ab44a989263a6c3c844a58a4212a224cc4a509311e4625087178e2e2882250c4a10b7616f488b476d8416272238bc4930e7a1c5c34582b30452597cb38944f0a6a504444582988e2f124c39e87168e8b08ac01b4735841e493a38ec5bb2ab643fa38bd7a10b4d1afea1c8958879f1afc1e883cf20011afe80a83db20091ae68b3904f0b724122254c4a91356412a2f3cb210ac22cfa29ac73d245914862d685b10b5e410a254c5bb0b7a4592252c5ad0b62408a250d0230b72408224cd0250b764472236d1210b76409a233c8471e0d10be064907714b636ea1a7cc95094232d2193d7ff1dd50bf6064847b08e6349a0b8d16122e217ec85140af8192112421e8e4a80ff01fc0578170854b23dc483855b11fd05c60b8801b302a0a9215accfb0802320a158ca3314ea10044f8417180fe124c057c9d5196501fe03f870702e202bc29982b50dda1e0448782b0856b01fc651427f80aa016c24b417180fe09fa054c281037101fe03f80af0a6a14cc15a82b713aa024203fc07f075e02a2089c77525c902a600d811280ff02bc054807f02e21cec3bd86870cd6491c3838ca5257214d429982b5056e09f404895af005211b20b8c0a900fe1dec05785350d0e491c29982b5056e27d4048407f815205c43ba80af0e0e1a5497d876d09ee01fa0b8c01b053d02a6054981502e10ac615b881082e302a405782b3015205c438383b909261cf42618d2905fa1b041a7846682e302a405785350a660ad415b892281d7) (ReplayFast.packedGroup 6 0xad60be82b10db217742f182b5237e4f740ce442f819217747138e5d1a5e28dc6e142b58562003c0af9337280605f439196250c721b1c3a480c907fe17747138d5f1b8662745de82eb17e90ac600782b102fa1c8c6ef42b182fa24946d6429f88e629120d0c13b1af905f6007807f02fa06848d694670e1621ec131d373302a0aea0d0c1a1001e192436b87830b820e2a0d0c00f00fe068432086390d4e05f4c4a8353001e14dc2ef82630d9a1b1c3ae8639300a01fc150838f0c82192c2e782a90ae20a7c93b8a03077602042ff808303450a7e65985a9010229a2131c5370d9a1b1c1318e1900465b320d0c70b0c72601443d417d82fa003c03f82b50e460ac4b6186390c821aac06483ff2a6a177c2f098290bba178ca33829f030e4dcc5e7938f16de064417e8ed7085e16f4a8381a11cfa349a217c5dd0bbe297464142b1801e0ad439196c30c721904355861101920ffc0be85df0bc201fcc1485dd0bc6519c15882fd1b020a7c9b9938f1dae187c4ca84df13ca10ba14fc78701020a7a158c00f00fe05f4a3382b50e465b0c31c86410d5603241ff85e30312494c24993730eea3acc9c781a30552167c4e982b12a2a2a9215ac6390c821aac0be980518f60a7e14f82b5199505f631c86410d561844007817d030e494c2d585df0bc201fcc1486ad0e461df42e096c303463b7c0c88d81154a2a24aa98a091b512a967018ddb1c0a1a6c5044a89828e0f8454480531bd12a2606483ff008212c2534c2fd148b31acbf48c9282fb003c35685c10e46177c2f0807f305203245228da51a86365c6ca95531b4636a48f0814302f9291600786ad0e465b0c06487850bba177c4ca84df148a0bf46358c670c1e31a2522c00f0d5a1c8c06489950c2216ac0c48c97179d1ab631c98050c821ab463d8ba1140703242ee8a3d14061004544407f8a6201fa15ac0c90bba0ad2158c6d906260ac230fc141028e352a28bc7230c9618e413a80c907fe1774588400f801e49e2158cda51cae2912007c517001e03242ee86390c3e061ca8089fb0561187e28b800f0bba177c30f950124a60664181849305fa4dccc0a8d708c3f145c007863924a6064430f42b1856221ea492cdf507be389a28bc00f0192540428b892505fa2a046324925819217741588cb30c72062430fc9fb0925145e007925309261b1c28b87810c724dd4a25861e914f1444099461f8bba177c5b08b5d16be249458c8679254e326a308cd5b176d0e2e2a58c5683cb0c0cbd640a3914e240a007d279173e16ac2ef85e30146055ca9481e5001e03fc30f8e5f02420d8ca6e938b257e34cc1c5400f801e06640f2c00f03ca028c0c28c6e87172d8c5ce40a38146003c0ce40a394d22e7c2d585df0bc60e2c308806b0146557ca6e8db116a1028e1c58611260e1e0c0078b9f0b561b648df80a3043a2a943e2806b01920ffc7118d4f1b6e35b43a7820b1a452a9636c917b2c4a01dc8e040a38146192c31c82731b7201d4ba4917b01ea2a945d4438ba60e1df43c287830192003c5cf85ab0c961b641c58ba317822a945c08da71a86548c6bf4b8194d2356c5c483d317012e26077821d057608ec14082871b6234cc5d24aa58db246fc32585dd0c7209cc5bd8bbf09522e241ef8aa49783190432585dd0bbe178caaf93dd29ba4a525d4c0c91c3a33b46a74ba5819201043cd95ed0fd2350c6c995451b212e8e0648e1d1a9e548c6c34b6f96de62a41038db2801f003c2e98783030e31ba5a8cb5117392d8e6bb8b62973b032402095ed249e369c4348b9c801f003c93c4b9f819211142238e4e973b135c666400f94d203241ff85d30efa068c3c1838f0b56177c2f183532a6a172c2b88b9f032a003c5d194dd174a0a84c4f8b9d30760f0493a4ba58c82192c9b6829697470c64aaf8b9d00b22e866598c56973f174c3c1818918dd2e7606483ff2a6a4afc5cf8b9c94d3550caa8400f8192356c5348da71b4a003c68b4b9f80a20324020879b0f3a4a443fc81e9175a00446de95db1a312e760648d1b1baa374c0078d46954b03241ff8aa4970303247188d532a4636225b7d8a91bb515fe2bf833f1a752d8e6d3813f1ac12d46028804f1ac92cae34b91a2963b113cb2b4b11b13a628455f4aaf955e365c09e8d60955f04ec0a38d6894771f3c4824a33890628ca056c0ad14752a569ea82b883bb34c41388f2d240e0772541c73f04661a943284a7fa24216e488d46038d96180cad14a7d8d861b3cbd7874694eb482499381d9006a103251dcaef16c1006e00d8080946b08146df431b807a01047be426d863609b47da831f21210c761088e64863709b418e831b1f3928662df901e92a300f43cf4711a24641c48858a3b1469146e0a581431ed910ce28c851b0e2210ca137c1fb12a1096e12d826f0ca102e650c83bf017125467cb8951027e3caa530c69b0971296e773869b1ddd02a6b2e80a8845b4dcc11647ed842e47f205cc0b90fd929165228bd0845b08b43398d311e5a1942526d11d09d23ef2522c5ab17862f4a042c087010928fe0a28f2e89df1bfc27743718f020dc2519c43f24f5289627284ed1f75282650485830b023282504cca70b0a336a500c691053527d67c584df22a5277e165831293b70544a4249d79c261c924e4c8c523024964466888711261be42fe84812f9926f6889911109ce)) (q (ReplayFast.packedGroup 6 0x92633287432cda09222cfd7210b3e4cfa4f7d5e11f3e14cc28c4973966e25cc3ba8703160a27941da83b715ae2af44f78a2587763cf24f7c6ed14964d0c5ae49e58eea58ba4b9d19d180503ce1a480f2905313dc04047558e0e21ea28fc3a109a50ece1538ab28247048c1d7804916320ecc279c55516250ece0918de3162d048e57d8123162a13cc25e8755076a1ce41d9944b136e19ac6458b950baa1b9cb7d8c07023e2e5458a84bd19161b9c2ea96fb144a301a279c755076a0084635412395f61d545408b150df6483c46c88d511b6200c44391910f2e048c27989e501e60ecc5c644f38eaa2a0458a84f307661bec90788db0f2e23548c888d9110e200c28f881f8f061bd228fcb9113de03ca279cb15097a1bec540920f11b61e5c46a919111ae217c46c888710061d542bd8525235613cc20b80f30766512c4db8637157e594c3078b9282472c5437d8a81241e235446b885f11b2221c57d8755076a1ccc71e83b3171a12f40248b910af6147c09189b7103e2afc5c185d50dce60c23aaca81162a1bec3aa9815179a483c46c88870dda25cc71e882892e71d5458a8a81302a2f3437686fb241e236c3cb88d523222364443880312e603cc414d37516f903ce33d865b0726089415a82a726e229ac1f186a107ce0824226814701e51d565408b150dda0e444aa9375302a2e343aa8c6b2cf6319a3aacb8d0eaa617c4148c6895030f041df8afb2eb22b923d2c3af00911bfe2eb86ff0f4a230a53bc16105b129a61df8c7c8e8719943a14a45948a2dda3a2c3a126ba0a9c91a422f845e1d123dcc0d909061ee2530c13f01ee22cc26d942a94bb257cc394a4fab72064a526c58115a529165228b4a90c321842774a458b022d5a51bc7030edd289638486f1133e207a501c7090de2267ca46433fa6be21fa14ec29d14060a7419f8581164d282e0a095ec94131b94568499b877e0e444aa41cb8d82266c981872d03961c245498a74937b26f45128a4c94070cfc59449f18b062cba007c00f1505096e007825a93b7003c4ed4773801e1dca41dc00f1075275e007980c93a7003c655446d801e11b24e8c00f29a50406007810084fb003c13e49bf801e27424cfc00f2b81094e0078252932b003c7624259801e096212bc00f04ad262e0078d7292d7003c8c44375801e0dd24aec00f180119a600786689263003c4984513801e144a4a5c00f1295253e007899e924b003c6894251801e094248ac00f2871244e007895c918f003c6944899801e61fa43dc00f2de5208600798068fd7003c91f476d801e58e23a4c00f2ec11c9e00796e88e03003cb3846dd801e2a6a052c00f01491b660079442891b003c24646d7801e5632183c00f060d1b3600795b68613003c18446c7801e57da35fc00f2c31145600785148d77003ca4146ad801e293a355c00f1515194600793b68c97003c6f54649801e47aa284c00f0a1113fe00784fe8c8f003c3284641801e1b7231cc3ef0841187e31f86470d4d184634597d68bff00bc01a8469119117e65a6858116b1178e5aa894915d917861df8b028bbf514458445dd88ca511a2cfc00f0d7d15fe40d8cc08a2f1b8cbb4442f8df62d221fbc81b16810e2e542920c864311345304311922a231a0bdc6cf02f50c3e059894e85fb0e5441040af827a02ba15ac3930d750ac636783f6814f029cb6442a99a823c92001c445000509ee36585f8837b1bc40de4279887e3042131c7010641011e0a480468347036476d41a1807a09ea0bec03f0ed905ee265817a8193179c65140af84063b42051c4d7122501aea08926c801f003c05180af0b8e01aa057c0af00d7028c035807500f6003c36686d717ba34f4c3740af819201ac02a80a30552016c00786410c921b5c29885c30a964bc43f581a31ca215fc23989e0814701ac00789b3260e01ac54f805b00ae003c2e280a280d701ac6598cd280d701ac03f800f02ba1b3436380af0e4e171c8d681aa815f01ac00786cd0c721b1c3918899300a063c659851701e208744eb849280d701ac36686c70e56087400780f1260e098c0be406b801e063432586390d9a1b1c39588990c821aac03582750bba177c0d083b505fa02bc6338c69178a2e34b558c6a83434c1c0bec87b001e192436b87830b8a0e2a057ca81019101ae0c7800f8562068436c817d056a0c3ca74823b0bba178c9ee800f00b209e402d80af01920104025805700d62abc3cd879f0fc24a4402a8a0b137e0bf49d189f10b7a349a15ac17d05620684007805904f2016c05780c90082012c02b806b155e1e6c3df97ad2aba016c02c80570db217742ef8311062654ec4b5898b131a2fcc6838e071c46250c6ae400f82fa18e44fd8cb3001e124a13cc279042208146e342799c0e080c6eb400f801e0684158817d0a7214dc13c82b5055e53a215ac6d9061e5ac401580ff03320abcb664279855e3c420d0c00f0e4606842cf800f0e460ad4a94817d0d8e0ac4366842f001e1c8c0be86390d8e1d2432086a703420ad4a9482b1043a192404482bb04f2061413384928b3f36b432086390d4e397472a85bd14ed10be70c842e8343003c39180c907fe0ad4a9480410bbe178c2f085ab0a6260a45d7859f06c6537408792bf1b5a01ac0d084b08b3f003c29b82b50e460ac40be86cd0d8e5ac4bd680ff1c320662217c279085d) (q (ReplayFast.packedGroup 6 0x3f6cacd808b0b9d07be045901100d243640008fab0b56435c2e78b110a023a940f7847f02a604bca0880332b7e34fa0f7c08b2022435c5fb87dd0f6616ac5888ea501c6173c0b0806921b200047d58df927da3bf40739575154e59640cb825b27f1022e03490d921ae170c86d80011f56022c28290d1090210fc029852f00ae16ac0f7853f1fb605fc1ff8f5b2c4600f477e8c510ad212ccb5a885303fa4a44a1496091d4907be03490d900023eac045850509c607ba1ffc91d092d07be86b85c321b64344240843f00023eac0a985ab0237161c43c88332c0e578c66190ca811701a486c85c321b600047d5815300ae1ea47ed853f01163d6c07c94c7026600c4786809980023eac08490d71bf22e74752818f217a026456a86f1122a2a6204cc39d073e2aec8d08b5881170004adc8faa80d300047d580691eb60ffc0bf8fdb0a4616acadc84e30d7e435c225818b0a4e3a944328479170a5832034c5230ba6148c2e480011f5602640a8803d0b56435c225811b1fb64fa4abd87bd0f7e022c27187f31d4a04cc18c8337211201a455490dc80d342240348c512be63b740f7411ba1ae00047d5809909b6618c3da85910fc9026626d90af01324fa47ed811b07fd1f96b118c508237046c173818321791ed60008fab0f52138c0a781050b56585c2c890d72c4634fc6bc856988f215a21ffc5230ba5026685784db0b561f1c435840321b9022e3e3886b0f861eb429180011f5616ac86b85d3089611e40a78abd11ca138c94f40018002022c7ad83ff170a02621ffc5ab07fe1ed486c808b1eb6435c7ed87e521a221c40c58ea5012e02dc3d58867125d21c623c80988fcb16ac1ff87b521b217240458f5b000621c486b844b17123f6a001d0d7089604fc7ed84e309d243440c58ea5170a025c23c80b70f4e1ec43d988590fca12e486584d7000643723dac08b1eb60ffc7ed80fb21ae170c86d853f173a02660c58ea481170ffc7ed90d70116136c86c85c321b60264868848109da580c9f088b28133022c08895e11831022e1ff8fdb027203ec86b85ab022e1ef43e187b30f5a026486c85c90896338c27184e921a21f94865847311ca3a9407695f318a2022c3da47e5aace4d3c77e8c512bf9026609c83ff1fb603ec08b87c710ea435c2d585c321b6509473684ed08e602621ffc3ff0c2705fc7ad43ffa1ae0ffc77e87e5027203dc30943ff8fca435c2d581812c463a9423f817f170a3d6c09c80f707fe434421f847909665d0408b43ff87fe21c6af090ca8fcb0ffc865817f1eb6136c86c85c308aa1f94b1186972c211f960bf8f5b09b643642e190db21ae3bf46288ebb21a20ffc865817f1eb6136c86c85c307e21f9427196132b7d1f960bf8f5b1dfa435c45987cb252258242b443ff87fe05fc60c817f1eb603dc09c90d70b561f940c08c251d491f9623f96231dfa184e2b4856da85e58222b4c1811d49000600085d28133432caf090d08003404409d90d70b9e2fdc3ee87df0f924a443df80011fb6026477e96091d4a06140c48f5b217a03dc2f4954b2a9a0b7c1758319215e418c0af82f4813304ec5fb87e310ae1f7c439929101c616ac6fb8df317222e7ca088ea508f20ddc30980b70fca12e4271809b0132020433e865b114621c42d488d5118a14f40bb92150ad215b4bc18b0e973f2e4409d8bf70fc6215c07185ab08fe163424784b308f23a940c293f91eb64e9466495bc8003404409d90d70b9e16ac0b08b1100023a9429e929b1dfa039c9fc94112aea4e9462b4001a02204ec86b8bf70fba1f542d58fdb01c62c4475287e30b9e013c44680011dfa01540738b91249e07f471d4b9d970a025c493c479282602da35fd0d909ae432c35f89272bc21462493c6bf1f564364271859121ae174c225892702fe43447ed80fb120a1f2c3e792910f723bf4bbe941101263a945c295d68d7f37e407e814d23f61bc42e4938b05961afa493d0d7089614447d584e30b561d5c7ad817f124e3f6c8658b8989ae35523abc4db0ead249e22890d7089614447d5813f009e016c271817f1fb603ec48287c90316069c75281fd28dd188e75281490b76036c0d287df124e432c3118fab271656e438a850b1711249e22384d7124d188e0a48ea501b606943f08867125e43443ee87b308a20fc45ce84e3269e55c423f8622972743642dd90db17263eac2738a611eb606145cecea501b6011c22790dc972743642dd8df9020a2e4c7ad8185271656e40a68ea50e2a138c06d804708824344286846d02412e4e0cf85cd21b22e362dd8b8c9723112c21f844521b24344865849109fa4d3a5c6c4db166d2e266fc938b08da47ea362c0e321ad0cbe6fc8149028e04ec0a090d9215e3eac7ad938b01fa56e419d832f0d8a13ec320408b80ee022c04681a68f6b04e407b8d23022e07f43e3922b10d6333486540b59ffe1ed47ff80b4936b26d47704b8385b605bc99e4b8180f651225bec74118ad2dbe2988785039217242c58c5696c7159c59a4b5f871a060ca524b5d91fe15744834b5180fe6092588c4792be92af626d8526955f1ecc3f98d83018d2a968db81b123fa594a54fc6970d2247ca3b1c7631f712a6e77a831f1dc52a564e996cc8d271a4c9e49855304d2a2e35d91ec951314c40404a83a5ee267a540c64928d617d23a1c0f709be045a332ca951165) (ReplayFast.packedGroup 6 0x4a478082f902720354778838f00b63c5c03c80610bca4e6c79482050bf6110c49f861b0002071e34c9820816b015c77180591dea398c1728ef300ea009c03c81c705be02d411d824303b6000498e82ba838f015c77180591dea0b9477981c71efd02d602b8ee31cc617a43e187ad01690b96122917e838f015c771802700f217940e38ef3228a076206ac38f033e035417297ad03390b9606a82e51de601e401381d904be0f7c00042e581aa015c771813b00b63c5c02c8ef5007e07fcbd68ed5061a1f0c5188f1c81ab016477a80571dc601dc03a807900f612b476a82e501aa0384000856d1de645fc2bac23b253915b6011908685cb0b7c02b8ee3095a3b542f487c3007a04ec17244ad9ea2016477a81291e020c1477981ff0dea12b22b4c43f1b4112b602b8ee30276016c78b802900f6103442d85691e290c3e02b8ee302720b9602d8f1700b23bd410fca351e5104a602c80571dc62a6c256821f025215b476a412985ca398c01d805b1e2e04a4778830f0aea110c7944575895a016402b8ef51dc604f419780fb07ba3b940c38f068253398c256805900ae2a6c77a82031dc604f402d8f1700ee01840c6817f1e0e3b942c380fb1e4e04a43e483db000249942e18f1d1e46112ca3742e5831606442ba8ef0843f009c03c82df05ca3bcc0ec821f04d2097c78382e787b6000210fc07905be009c1728ef303b212b402c805715363bd41018ee3027a016c78b8e630076168476a821f05ce1f3c783825d000203746df8f288b430b7cbd6457587ba3c1a172c4ad00ae3b8c09e82e905ca3b54783818d0322061c7788e6301aa3b944449297099a1f643e585570ae912b625682df00ae3b8c02d8f1709da3c9c2748f2309c60d4c03b802700f201ec29d97ad0b863b5477882e905ce539477989b91e0d12b62d080571dc6016477a84ad103202ba256c05b1e2e3c7421f805900ae2a6c4718ee309da3c9c2748f231dea080c09e80611462493c77885c3135e12b44d045a19e3a016c78b805700b20d4c77184ed1e4e13a47918ef5040604f438480af069a206416588e114623bc42e189b28adb4f5c10f432f84060c7c6f6430d85d617a20e3c24505d6071a08dc07f2359024e18294d881170e741cf8ac4800701449974001865e40440458fab061a436409f811b00063d6c30390db0c2613a486884db00023f6c0c089351d4a3bf42b690d680030cbc808808b1f560c3486c813f0236000c7ad84db022e1ef43ea87b30c2613a486884e30c0e436c00086bf0b4214f40b4888d01265df477e46bf89221afa309c0031eb60cbc808830d21b2022c5308faa8c0f000c7ad830d21b20cbc808808b1f56139c5304003a1ae0cbc808817f1fb60c3486c808b1f5616e430988e70006436a186c607065e40440008871061a435c2d790db08f21b4427e88671dfa34fca0c4867865e404400095ce8da30cbc8088607000246e400091ac8c0f42bc36890bd065e40440458fab0002181c7ad82e712865c148c187c31f0242243d690d710ce3a94439c0ed2ead219eb04828f1df9181e1979011023642bc303808b1f5604f4186815d0002062c0bf8ea51fb6025c43385570a76138c09387cb25222e1405b486780020cbc808818b1d4a05fc7ed80970236022c7d5813d0fb205a427187db100a1eb486595db21ad181e197901101163eac09e830d08aa114c08d90d72196437486884730422273c7ad818b02fe3a947ed860708f91b46197901101163eac857813d061a0cbc8088001031a063cae78f5b1d4a046c0c190d71dfa15b47ed86078aaa2e72186d0d700020cbc808815d01163eac43990af114642f443380ed03163d6c173970523062b5c18c9089061a475c8db821323f21b44876860690cf000443348a3865e4044000818f10cf219c752487380020cbc8088b1908f221c675280ed23710cbe000832f1d4a435c944886788f22c62197c867065e436443893432ea230640c8962e90e30004064486780024a2459b46c582b256e49c580fd23f6479c27d846c865f0cbc0008623ac5e0322197c6c50c460cbc4338fdb03223d6c2dd8dc48c470cbc0c884db1eb50cbe433832f033e188c0ca48678002061c5c68f5a865f436c2da832f10ce138c27290d10d8a06943ef87bf09ce3eacadc8f5b0a462e4c7ed88712b39219e29190db0b6a00044338b4490e35784c004867a1b600045c9816d2ba23f6a3f2c1512b951ed609d93f08d7f3bf423f93ed18a2435a309c4e70b66239a2c3c0971a1515a60298041087a57b21ffc149089e16d4af6411b81163eac07d80f70c263f6a04cc07f17b9022e00092a11dfa053c00081ab01a203b486b8ea5012a5164b04406984e234c479688f4800300047d58069013243640a28f5b01fa052c85781492022022c09b812128d6062c0c686f505f609c4b0a90bd070e288204cc06900023eac6fc80992022051c0a090af1eb603f41ff8069013240440a390af00023eac0a08f5b01fa3f1c8fd8303074502660458fdb0b86436c29f90d700d201bc09b80011f5616ac04c84e30a0a4344240811a8133022c7ed90db0a7e01a409b80011f5604bc09980f50212153404c408b8ad2022c8084569865e01a21ffc50703df13ec184408b80d200047d5817f123a06047ad8efd1d4a051486c959b21b6619c86b406980023eac03490d903de)))) (q (q (ReplayFast.packedGroup 6 0x3d2c2778fc3226642648968f7720ea44ac06c843f01ee04e40d781ff07de1e84039879b14661e2c425846f080211d404f841f230e2a5a277c49725d619ac02d80550fe21facbe989c7077e28aa24bc05500b6028c51343b780aa026402d8057076d0a96004801705490edec0c8fc8854b015404c805b04c64bac03b807500f201ec49187f113fe1fac1df88f284c744cc241912c8013005c02d8055001215c424b8c89249a28ac1318a170aee15ec2b642638ae249345158b6f1979002613182a5076e13bc2838009144d141e00b94eb002e098c1db84ef0d0e608c02d805519121d9c1dd8507140e27e449c866b2f2600e4376897514962712283c07700ea01ec03c929d0052104400b8dae89df605455543b784c601dc03a807900f6248c00b868730460edc48886e1117253ac477971911d50ede1e488f2869f015404c805b00b2427424190a0863f5e4c013802923661bcc1db969a861f120c2fd90a084c7098c152c05500b65f4c23282a484c7098cc0a8a07002e4a1c014807b0d5e257c187840d1b5d0aae538855b1481098e00b826316de00a403d840d00b600741dd82ab11ae217c94380590d5e257c1878daf162a27f44f089e72136135c277430f80ea008c062828913a50aae92c9237143d098e4e180d481471fc4be9401793aa0c3c28c85070b8a17043c187851232248432b857124b223543c988d9110e224c958867f00aa01ec00b88af11765f3434f8e3d087e0a8413188c32dca120c20c82ab063e47dc20a8f1314b6028c790431f9282251c2c58586855751544ba426385560a84a2a805b00b2015c13192ef2d160f7c69b8f99027e0d3a131c05b00b201545958262802f15c492c88d50f26515403b807500f201ec307801704c6163430385a10de2015402d89d9005201ec206919e802f183c2b8925911aa1e4ca2a805b00ae005c18f89cd0b1660941a985a30a3e181e4ba855f12fd147eb9491f70a3d168e03b807500f201ec2d0ca390aba299228fc587134e147c4a045878dc615749ae894c84c751544bb8a1d23ee2834131893c863f51544be8a5323ee28b44a382638dc64d7200bc60f24b223543c9945511b2213c20d86a912ea5ca400b91f713f1005e92c88d911261a0420d88d50f26235c1318017134e250418f851e84c71b8c131935d1259141e3be85068a33146448b4583995222a471e401780ea016c02a805700f2250415d82a7002e3ea2187c30f124215d647f856711ed15b6508963b14290c3e187877500ee01d403c807b12451466382860c861f1e0c02a805b092e015c1878a0d142e1e0451185750a3215b42928a108aeb2834385963b142a156c4f0456d80aa016c24b80570a3228442bd928f22c90c3e3c086ed0ada0c3c2ba963b26ea25044a6855b127115d602a805b00ae26d403b807b0a763c7c2ba8583094e45642749375128d15d69ba8952861f15b403a805b00ae01e411d82bb061e15d429185190b0e0a9c53c4587854e160e52c8525147915d603a807904760aec2b6830f00b6015478f870b054e58ec53c8a3d0aaa29b22b6c57d0b0a160c528963b14bd0c3e02d8055061e433a283c81b149112b66988f2d09350e7e33e97d087131c0c3ba93c486db130c39e870710fd0c3e77c848321a50c361de949c85a31bc4168864085cb1bacb70421f811a07ba035c229056601acb2f40a5814a23f20f7c1970336079607681aa83b70a3c05841d78eea1dc20c3ca8b0a0e4e0a0b3d19301e5035665180d5302a2d8206acca301aa25cc5b240f38cf60efc079921a81ab035458285a3194604a6376937481ab243c064905f183d02ee082937c816b03f4098965b03dd026603c80571dc604a478080b51e0e026405d8ef101aa3b546488191030e0c6477287b5111203ec0b340d581763bc47a880d4817704a478080752372016c78b80b51e0e063c73181831dca015c771818d1daa04e42c38f270b56170c78e8f23087e13a4abd4099816a3c1c0eb818f1cc6015c771818d1daa04e40cf81291e0201dc03c809906320db405d83b101ba295c475409980b63c5c05a8f07031e398c0c18ee500ae3b8c0c68ed50272161c793807b2a92136c79185c30131075e05a8f0702523c047788f5101aa079476a40d580ae3b8c07b803d027602ec18c8125061e1f3a05dc03d02523c0402d8f1700b23bd402b8ee300ee01e41b682df0bd2087c3e140b583ae0e540eb80bb01aa3bc405a818103b65a044e285671395076e0eb83a10176035477880b503024e6449941d781aa3bc405a80bb0dea06040eb939913b9075e1c980d51de202d40c58ed500ae3b8c05d86f500b23bd4014807b22fe258c77981d7151e10445038f150802290205dc0d51de202d40c0818b1daa0e3c0948f0100b23bd402b8ee300ee009c03c80bb22fe3bcc0ec8f7f2342076c17288bf13b90b961c4933d06560bd20edc0d51de202d40c58ed500b23bd402b8ee3017645fc7798079004e07648d0839f132625d42b3897a817702d403b807500f201ec2ba40b5816a5eb473180d51de202d45c08f1508f605fc772888902523c0402c8ef505be0c1405d8ef2816b398c1c781291e02016c78b80591dea015c77180771daa0b9477980b503b63dfc8d98f290bf60bd4b75898d073e2a720edc02900f6104476a80571dc60b7c2f487c31102016477a82e51de6) (ReplayFast.packedGroup 6 0x642ed85d705be033c6e4881503d9033e686834508da13ecadc406f80ba01b66fd82111c41019e1eb8e0a80c7038c321405d86660cdca2991fa8033176c2eb806d003236640a08147027635346fd8d6b00ba0c6419b91fb1b92506c082405d8032366409d8d6b028235340a38dfb0292386c09b8d0d0169006600c805d017635ac09c817f1a99017600c805d1bf6050c09e8d4d271635aa02ecd8500ce353409c8d6b028a386c07c806300ba01b409b85db0bb201bc44a87f30f12027469a87710ef23722037ce2100de01b42eb85d50c39019e00c806700c601742ed85d90316348404b938b1ad603ec3c487a7019d04162ed85d502090066033806d0bb6175c18c80191c36051409f814b1a9a35ac6fd817f066e36146e481ed0fea4a4419c410585be0c1408243398316348404b80cf816e11e470b40198632018c02e806d0bb617642eb80cf1ad604e46a680191b9207b43fa817f0fb100660678d6b027a37ec09c8d4d00ce018c02e8d0d0bb617642ea8339042e05fc0c58d851a4203ec04b878900321e9c3ed953f2b5602dc0b4823b1c22157c2ad809308aa0dfc59f8b390d5a29d23eccd8501f61e2c3d6c0970677062c69041eb813a04ae0bf8d84820b07146da40cf8632018c02e806d0bb617642eb80cf1a6a04ac07a810501fa36146a6809d02861e2c6fd87f5066e07b46e4412b863201bc03681371a1a176c2ec85d7298e51e48f384e309f63854236842110921fe40f6812a819f01bc03681371a1a17642eb80e9019e531ca3c91e709c613ec70a846d084221243fc87790257372419b8dfb23f6050c6a640cf80de01b409b85db0bb2175c019802b025603f40678d4d08fe050c6fd8337067637240f587fb1096107c70a845310dd1de62ed85d703d51dc60748217066e51ec87693d929ba1fb4a53476bb06643e23b3c77b29d51d2636e846d0799147626194bd0a26147200dc7751cd6279400d86b889e357b40a4813b09e11c2e38391d28de714c42e5400581c6120400246d181c6242a35fc09701be249a354c0fb145d1a7e26580368d3b2b840df8ac68d1b0ef41aa972e8cb3196466b468780fe1c9232fd7351626197c2af8cd68cbf5cd42f2853d0cb3183409482c28c97089416084011a4a197c0e1888307aa5dba309cb350a3e2cda306cb350a3e1e9459b4607949a2b522b6c56d16a517fe261978b0011167634a859d294603542e0c56115fd168e3718afe8b43528c06a459d9606156c57f4595a472290a2c3c6c32c39160e03b81928aef2bb471a97ce8aeb192436c81928adb15dc06a451f8aae2c4a28cc2cb0de256e44cf833b23ad141e38a846c89df192409044cd8b261c343bc876b0c6e6012262c3cb25d512d633d8582892f0754a1d44758d2a0f2cb3c446fa2ea171445c4437ad4e563c26597c4883301fc0a9896a85a31924ba3400980120b42117c009045d104600485fe8623002418842678012099a1f7c00923bd06de00481b6801b002400640eb801203aa157c009055d0aa600482a8876f002470c41a78012069a0bcc00902f108e60048238869f0024a14432f801225e218fc0092d750c3e00490648557002482e42a5801240aa05ec009017909fe0048e7a837b00240de420180123d3a0ffc0091e8d05ee004817a83cf002478641d980123a6a0d7c0091cb105960048e4c82c7002472440a38012390a04fc009098902660048e3a81230024716407b8012384a03cc0091bfd01de00488ac80eb00246fe405b8012192a02cc0091bcd015e00488c8806f002401b405580120242025c04b15ee134406a87030eea48c4576855715c9012e268843701a900a633d8cdc804f195434e4025af2222aa011c6f10e49005e09e832e8013275400b8009004a15d4011891900aa026402d8059009646845038659004e0a848e38b2b052a2a7451383bb244e128c46c915d110e0c3cb7240278cf6016c02a8027144e3224920857111524604a589259137645e454e4027804e0aaa011c91900ea008c014807900f60aec0628001054e0ecc4b19343082236ba025c04b23422aaa025c07500f20aec4b482a70001009e2c6827e804b002400b8025004e246497d80571366012a02bc59d11f5012e04086b901a9009600b8009004e01dc48c805500b632244d99041076e0d3c346804b004a008c06a84a722ba237448b88f3083610644818a871e8622e44838fe711de05940b181e70999009e01388fb1232015c02d80550102174c73589211912163c5ae405780b6015c2c9964880ef0f243f889ff0e91009e2ca827e80130024152802725d6016c02a80a314561fc44ff87eb077e271a013c2a500121a6400b805b0052015403d8099226644b421f80271eee027c239840d2255009e01382df0012005c899805b225a10fc02a809901b2015c7e18077054a1a642f487c310ae12dc2b284b4804f002400b913300b644b421f80550132036402c909900ae3f0c03b82a50d32012c01380792f5a3ddc01e8139035e12d45198853040207fc948800120ea4ccc0ec825f1d6906be02d912d087e015404c80d90d3206bc42a8565096d06be02b8fc3027200f402c9099000644fa04fc0d9096a214442987b325224fb49998fe3030a3ad203bc2a500121a6400b807700b6016402580250052015402b807b0132125c335979325d60c7c0908f7f0822)) (q (ReplayFast.packedGroup 6 0x35ac70f88b300da1f4c70a882b07e2580c23f95bf23e613e42818a9f03e6228205fc0671c2211540238d6b09c62f742e385c31c3e13b470a83f129c64614ad380be80e7019c708804d1c3611540238d6b00e6138c5ee85c31c3e13b410a4073808e35ac0338e1102fe353470b821500db17642eb849c809b01b46cc8e17009a35340238d6b00e603ec09540739c2e01b46cc804d1a9a033c69a8073026e05fc3d68d8480e7011c6b584e700e6387a09bc0471ad6013c2ed85d9120a1f2c09b878a819f385c0368d99009a35340678133026f00ec19d413381b2019c70880471ad6013c00c85db0bb21e2c09987cb08fe120c0938e1509c64d3a067c04d03d63532026c0671c22011c6b5804f007a03dc0678e1f009a138c27480731c2a34d49a780d908fe04cc04a809d1a4206046c241338bb61764995404d808e35ac22588b30fa621ac2dc804c819f011c3428d6a80e7019c70880471ad6138c27495671c2901b670b85bf01c6112c0338e11008e35ac00c81a50fba210410a85d90bae13a421040678bb217540338e21089201b4202406f8e0e14ea036c4731c2d019e06780671b3213ec020883f008e35ac027801900e601b40498ddc80db006402088371c2e01b469a8e2115520412036c06d1c3604cc6a6815910721eac41a8841008204d470a806f01de26b469041358bb2175c0f64133808220fc0368e1b106a1f2442080471ad6013c00c85db0bb2175c07b8789026a01cc09980931a6a377404a8d2101de04dc6fd81651c2e114c70a81ed8906107a09bc0471ad6080c33a8dc90502382a09ac06709f63662099c0471ad6013c00c80730126377409982871c1504ce0238d6b2a960c8c082c2831b91024e1078e2080db019c6cc883710ca006426b85bb1999019e41a804100da024c70d84dd00ce3532049c0cf10721eac41f88350082011c6b5804f0032176c2ec8e17020a034407880e901da01cc6ee8d351a4204dc10682072b2202546e48dfb1b6a08ec3c4809301ee3532082ce1702ba033c41a88410082011c6b5806f1c2a56ec69e8e1e80df20fc41e80471ad6013c00c85d70baa43b40fe80731bb23882036c83f0f8e011c6b5806d28823532036c8350082019e0238d6b009e176c2ec818b02fe34846c2809701f61e22023c06d03da01b403380bb1b0a03e40238e110032175c9ec84e300de210c3698e150a0a386c26e9461068901be02381051c21019e6cc806d2716019c70d9573032d019e099806d271635340238e110032111c26e806f106e20fc43287c70a4e56742718066826701b49c58d4d008e38442eb81331c36111c2da84dd00de387c41a883f10821f1cace96691b0a03d4917813509c618e470a413380da343409991ec808f01b470b825f008e36642df85b71c36268c70f40479c4201b49ec84e3029e097c9c58d4d007a011c6ee8e1701ca17642eb85d5041e113434d86ad0c36386c44a85b31082387c21088a71c29097e70b80471bba175c2ea825f11023884107844d0d36186a12fce2110d201b412f93d909c64e2c6a6803d008e377470b80e50032083c22686ad0a56386a12fc0471bba34346cc83d907c2382c6fd8e25129e585210ad5e11c2907b69c58d4c82671b5c7124067a45e3612026c0190a55011e0998215009a138c6cc8e171c3616fc22580e31c36011c6cc404d80ce34d4026806d021e353401e81331b32385c10a8e1b0b7e038c0f68dfb003251c4b228e2080cf04cc6cc81ed1bf60a1c0334215826636640f68dfb1c2e1154710815301c601b400c85db0bb2084422682151b6a086402a8a7b01de34d4690804d007651bc04a86ad0f1203d40984215842201b401f86ad1cc2043c6c28d4d185e0d02099c1ed1bf601b42eb85d50266386c22a80790ee2388418e82191b9236d410a810f1a9a0ba43f34215807e175c2ea83390d5a3764424413381e2053c0f68dfb1c2e176c2eb8133254601546e481fd1c42097ca2288948267112c0a7806d0bb2175c2288e211c2a097c44a88410842138c09941ed80da343410e893080db08546e4813700da386c0f6844f1c4107b618c85db0bae08546e481ed0baa1fec44e861d1c410d16223806e8683176c2ea82e90389097e2eb85d50422113c30e42158686382c19b8dfb068201b470d83190032175c2ea8e210422113c30e8897113a21f441b881d06ba0f5c1ea82df1b3237748fd814f01e208546a6805505d236d4313825f1a4201bc70884511c2a385c029898280df17642ea84dd080d01b603783451b920cdc0364345826e01be321834500de1de6ac781968c870c642ed85d70c8637240f687fb10961de21a2c3190bb6175c3218dc903da1fec42583450ef30ce471043458632176c2eb86431b9207b43fa87bf00de35343d48d852d4e0d1401984df19863842321c337068637ec70586431b321de43d48d8502a617642eb83d51bba389407882150b8e43b49508e151c2e1eec69a47d989be37323bcc6431b320d0c70583371bf601bc6a685d90bae138c2828e150ef2384421e84211086041641b84df02091de622a877107aa37723b8c21500f11ab62828e1500a6006419c84432bdd190e1a18e0b066e0f5c6fd44fb81c6385a1a2c01928590ce62ec85d709c6141470a8443084104de1028e20820b17642ea8407019f1124710406fa3f601bc02e8dfb0632) (q (ReplayFast.packedGroup 6 0x4a440638fe10302247475896091e0d031e0b08f711fc24484892816102da031a092c0bf2242017489287a91fc2531cadc81091ee21534063c4db1b9902fe02e9125017e1ea47f0853f2706531cadc8033020e04247b8854d1c562cd426f910f0a825afa05fc53100e502be887809d87da330a039c05d224a03542d7911a80cb38ac362405d80ba027487180731fc201942e18501154e3dc40a1931b222a014c88d80cf015e21cc75840af834243bc887406580ca02bc0498eb0815f017404e90e300e6062c7f08f712242136c9f487c710d629fc201912680cb448402e80651d62062c7b884db00e63f847b880f9013a438c0a580af222a014c220812c815f01cc7f080f9013a438c0a595f3024a018405f87a080cb02748719121029601cc7f0805d029e031c88a8511024a585cadc80f51ee2446c069806508ee443c057812d819e1e82069d5e12ec9031e0398fe1007602748719121029601740a795771c56014c22080d31a0a493c3ce87ab0f8621f4a9f823b018e04b47b89765049e5c0c83982df0826536489385e5212a17ec30e412dab7204cc9c540c7813a438c890814b088200ec02980d3249e1f0c0398fe1285a3dc4adc84e3018d034e04e80ce818f448422080530076438c0a593c680e70274871805d0f52566c0bf84e30a22448428d8f71222a0604758891d1e0e034c26d9121223629fc23c80731af1027602e814f1c56031c04e9094818f144c3618337042e291c45380312bd102760968f07025e3f8404e814d00c204d406387b7026e0c644d1938b22423dc48938145089e254209bc12d1e0e04bc7f0805d029a04d47158513026e3ac40c58f71155e1ef49f487212241053606c911a826f1bc44808c1d04761edc3fb8bad20e623e40d69127040a07a2097c12d1e0e018402e87a90176566c0bf81810a220c6419b91211ee23ac488a9095028a136c220812f026b0814893412f81a60d1c3d087f328c504b602e80e92aea38ac28986f1123a3f8409694c72b724f64018802b1ee20c6419b977d0d2e425409785c3033644849f487bd0fe62eb4839825911f104be950805c825b0174950805d123a38ac28986c3029e55dc2c894112efa066c015830880bb409c02e812d0b764482096d59b025a2a9cac2802b025e438c8138e2b03265044b2c848f07c22a5485e412f9c561c84289412dab363f840a9812d204e04147838135222a05347b8803d028203e409793e7220a0f6485e911b087e565c3db87c1022a0b7c99b8337224e000c84a412fa04e04d488a814d1ee2050401e959b1fc23c1c0308153025a04148718a1b220a04bc4d18033068642546618203221e10f488d8cfd0f1d04d60a9805d0b5604b4859405f88a61c6c4ed8337122a0fe4acf405d825a409c09b911500be618c7f0813502be3c1c42381411ee201740874135a04e04b402f98631fc204dc88a91210292119c2489411149d017e09b9115025a409c08290e3028e0594890812503d61244ab394112b72443cbb2911b1d6204d402f847c83d705948908125204e04b408280612b7204d20b2d02721c6051c09b9115025a566c7f0846702bf114cab880332b0904de09b959b1fc205347b89027028200f408281a50fba1f8c3d9911b224e565c5188a35041e3c1c84a82832179053609695b8826f04b4adc91210882409c0a48053025a04147b8813530c63f840d287df0f7e4fa209ac0cf22423dc401e9027029257b2096c12d1ee214048908511222a110481384e3020a4a62096c14d01fa142c715812d0267141c8fd41258896446a082c0e32235040e7df902721c6051c1aa8124819f438c05fc211224d02be02980612ace445200bc13d009e082401f81bb02fe062c7f08eb101f6024c00b879b212a4a443b883148127037c88d407982fe05b47c6407388fe120cb118f0680db11348934067828a00f42258bf880cb372ca16404d82065682023c21900f1006600c85d70baa385c0368d99008e01945fb87e1108a3c6471040478126348405f80731c2e01b46cc80671c22013470d80471ad6006468681330b5611e45fb87e1033a205c07f96b106fe0b7c0678dfb015e04146ee413380da366470b812b8b7a0352067ce1700da366407187e310ae0c8471040939c2e01b46cc807300ce384405f81851a9a011c6b5801917ee1f743e4954b0126085205fc06d1b3234d470b80671c2200645fb87dd1082085421f813480e7385c0238d6b1b0a03ec0398d35013a04ca039c06d1b32011c6b58d851c2e038c0338e11003218ac3188073012e348405f87d70b7a4a5c5fb957d09c61f7443b80931c2a559c9a78e1f08fe14fc2c494b702d5024e70b806d1b32006407180671c22013470d8455008e35ac027856903fa024c7668ddd02be0a1c141826c817f01b46cc80471ad603ec70b80e3009a386c0338e11009e00643ef87cb2a261ed427180631c3e559c7128e150e4610fc6fd83590f3501ce0238d6b01f6013c2ed85d90f161f7c0368d991c2e00645fb406d80ce38440268e1b08aa385c0238d6b009e00642ed85d902ba01cc6c280fb00da348401d80df012e1e2c05f8d3501d201540fe879b087e085205fc0471ad603ec099406d80da062c6a6406d80ce38440268e1b08aa0d3c0398d8504ca5d44aca935f29ae19c42a88493017e170c0338e11009a386c22a8e17008e) (ReplayFast.packedGroup 6 0x17488a8441002e3dc400980030eae3efa02ec005002e004c069804780063efc00b94251ee1004e002912100063efc00b8f7101ee013c00980472b26446a023c0031f7e005c7b880f70272004c08b87c710d6001489080710a59004e002912100063efc274911509c6005c0639764800b000c7df80171ee203dc09c8e29003201042d58013204e041400291ef034a1f743ef87c90f7e22ccaa585e9097a1bac15f83570f46202c177820b224d00160208013204e04142d580031f7e005c7b88139007a013c00295ec802701042e191252236000c7df80171ee204e401e804f00261ef43e187c90faa21dc459954b09da445422981a703fa011c0c08eb101be0172023c319224a16ac00b80031f7e3f840cd853f111a05ac783836f282211fc1de8589220a1d441e640138082170c892911b02ba000c7df80171ee203dc09c87430352443c22a805503fa011c7f095e1222a10fc685848109da004c6e891b4808f01042e191252236060475898671e0e588c34b8f948083000c7df80171ee203dc09c8041022e446c031912500063efc06a85b7204e019400b8f710f7a1f0c3e488b309da15e42bd911508a6017c0238acf24922b82032c0031f7e018c89280412236005c7b882df057219943e184ed222a114c02f895a80c7018c03290270256446a032c0652b9e3c1c02080171ee2000c7df87d12eae000407682a31d5a3ac2032d11b01c63184813406380c63184020911b00063efc00b8f7101ee04e402787a1087e4c6c88a4063a236409c071804100063efc00b8f7101ee013c03697ec8083005c7b8804108aa137c8874041a236000c7df80171ee203dc09c804117ba138c09387cf00be011ca0e405f80063efc00b8f71027200f402780770002449c072844d0e69011e0018fbf002e3dc409c803d009e438c970804700020394106805d80da493a020d11b00063efc00b8f7101ee04e48138bf70fba1f7c3e487bf116617a42718e91020500ce21f87b8802f446c01980031f7e01cc7f080fb002e017402085c303162014758910f1b5e025caed87a70faa035427981688083000c7df80731fc203ec02e91250a7e062c35f8eb08067018c890844b1d62037c23c8a7f00e63f84aea87b110b212cc23f80031f7e1eac3e680fb002e50d488a934f1962443a00bc05d02fe000c7df8fe101f6005c019910f09c60104890844700063efc53f951e8083005c890803309ae443a00bc53300ba05fc7f08033221e010427180031f7e013c715818b1d6211ec03291251226017c04990e3002e575409e90730f561e7c023820d0001019604b80fb0a7e562a019c4e300ba01940bf8fe10066170c88d912500de140c88a84812c0621e4419809d2c0901be02e806508aa00cc2e180031f3d00ce715805d00ca11540aa806f00f213dc66180332d621bc44ca407382fe0172032c0031f7e01740bf8fe101f6018c758912109c624143e59291012e576488d40638316017202fc447087a448427e911480bb0174890902700be16ec06a405f8ba6017681381590c46446c02f910f00ca04142d580031f7e04ec0d287e3009e38ac893844d125241cc02e837d12b200cc031812080cb000c7df813b009e1c1438d912705e6033c36840638de238ac4ca405f8c46446c2229027020a16ac0018fbf0276069495487e300063efc0278e2b224e084449490e320e60176363946a800b449c226911a800701cc0319383000a000c02e8537166d017600280630156409c715805d066e02443908363212a449c068805f23f6014410291151ee2110c01e8a0a80bb1c24002800300c602ac81390e3028e0f8485e805d0de247ec7b8810523de03e4ac78fe080bb02ac813805d224a1d741db911b1e0e3ac404a8470800b02ac813805d0b624492001c0ab204e017489285b1000a44840559027020a000c05a89b123f63dc40a081a50fbe1efca3c80ab204e3dc40a089b10e12114c0318e2b006603d408381092b3e045443f8065015d02d60a980630156409c715810f1cc204c4c3881191ee23f84019802b020e042434787051352538443f9487001202be8f892e0800744540559027020a001489091270886000c0a080b51ee226c48fd4003800a448403180ab204e06943f08003021e39840924003a24e26c48fd8f71007a308c00190e3066e4252002c0ab204e05242918063017e017489280af2eca031c88a844109ca1d6c43188691082215c21180052235031e9a79223230a536c4d440af821e4eb48fd400581c6001425b8615224d018e055902700ba4494063806280cb1c8448a818680c70354055902700ca3dc40a0805d0ba2141488a911b09c602fc055902700ba449403187dd1082581c05795d280cb017405580650ba102d60a980ab204e38ac0a3814121c602d47b84073815601cc02e85cc817f02fc03980ab00ba449488d85d10902141488a40bf80e602ac02e85cd017e02ac3bc41258156065a063c5b7223502fe055902700ba449471580bf0b6a1b1489040bfa23656e4055805d224a120488a85050ba20352055c05d224a02fc8908125223616cc063817f025a11fc2408485222a3c1c28680e90156154c9c588b90b925d9a096c0c702fe3f8405f91212236112c02e91250b66062c758847901be4a4caea40c7817e44847b881452236112c02e91250b660494271852b10ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4a41d78abf054a2c1a14fd34316d20a7c13c82a596360d245b642a386aa0c3214fd343160d0a0e3ba823b05be0a9c00088b922e64cdc64242798eea60549a18b690092006a131c26314a909de38386ed0e7209dc904850909fa06d447c897084ef182ca6c9208839704a402480210f024c740e5807f28ce115453a426d878659948c9889e84cb175c33f85ec84bf183c9338885004d09660918c3083930e7415383ea8243185c59e4119877e5272024c049099a0724040878302521bd402497e70dda1c0cc0a87a5193e0eec08c962f071e04820e4c389009104665e68c2d1916292c5ca40d9823218d48a84049b02e012440f825901b207240914259903e012429e98170f061d04011855b300a183432c867302b32cf457f8349156d048613b8adc809304a409098170f061bd402487a5071e2cd456a8abb16062c5c3258b528243605412c812104be162c0ac425f8f064c2c0c188c082b31e0c4d28123302e1e0c12f818f02b21d1c31e855118c636ba0acc6c904da1542090c2590f0604840ac81950ba61e0c12f838f261615c4a5a812314fa378cc0b812904ca138413b86fb0cf61d4c29b86ed1a56235c1db863d0002154415384bb157e15cc5584277967a2b0c5b4864b16150566c0b825902b2162c3c181230ba65d44b1781891b5d05663c185ce82431e0c37a873902b25b6c0908a7d0dda1922136d6c11b5d05660ac85d284cb378c3c186f515961e0c37a8129302a34ac31e927102462ab41a48adc84c7533c4ac42618c1e1bfa12fc74b2f621d3212cc7832c5e0e3c12c8b2302521e0c37a8de3302e0b0c5638b0f0c962b8212cd81716d9094635384152caa1aba127c81b0efa2d02116c2a70cf6236446d88870f2e482cb8e8e3c821752d42c5810b040508661a48122842b0984bd981f7085907160e2824684270efc68a421196b227c45bc420d918e02ea0b4c0bb0b1e05a2085c6db05aa042c15242098412453c26f8f868413136c10440bb81765cb2104c4d71ef502ee2c594b5017655cc2e542038e2a21ea0f9c4a9072a0e845c341f186a60e3c1ee825483db095480a83d307b24292053c0a704b507ae225965683d3172c39185ce83bb1bc417b8640835b1a449b096bd084e07dc01b41a18d2a556a05fc0bf16a903fe07f8308830f231c28c417b88d600da052c697014905a604085cc82bf04e40af40998d5e0b349b38177059a05a49d782b70132124a06bc0d7239d05ae1e8902282d3087437b416586be0d8402a415f809e00f451441579eee0bac83a415382f619420a7c1e7005a08c4bc481f50c8a49c4158854a829b112c354414b8eca58a467f4143a4ae0f3209ec33f082904dea6a81dc826b0a54b2c829680d308a413b863b00d1027604e96c70252315a099d83d053e454a098c55d03e104be0ad82f4813b060404e820118ad034e0698b2281ef03dc294412d82ae5b6a087d86d16ed03ae2fc8b7881b3197c64740d3962a160458b407d88725e02011c0d30f0a2c4c03e92ed003a5784011872d0a7214dc075810f2545008e03e80eb056e1e1497682170e0a01ec04c802300ee47fc549407d80fa034cc0a8b3e80fb1e1435780d900fa1e140698b130abe2cd4c0a94eb13625dac1dc8b7b0005049e22b81a680fb034c589855f166a1e14357821d0c3e257c03e868b056e026403d81a70a422a4c2a8838302ea060c0bf922124a9043e0778dae81b30364396407d8f0a2dbc344858d00fa043cb428a5d0869034e06980ea821315140b1936d05aa1902075c7850d5d034e06980d98a6e14e407540d381a61e1406c895f0d5e60549d6928702120f141dc866d04f904260699625302a1e1406980d90d5e257c9d6928704fa000c336839681b3034c3c287090e4a1b2c30f9815021e174c9d68b6f25722d7c06c85a92376041a06cc78501a604b41b3861f0e121c9436585d3302a043c5af895f0a424eb40938b6f0b561a648cb81092c4215443e283512c4606040c191f112121d3caf080d9025e3dbc7b58f2f1ed23d247378f6d041609e2097c4db1f763c148379111223e445c09c820b12ad036606c84db1d9239ba06ccf0501b2445a095d0ff09b63d9208cc4db2fc5034e3c285c9302a034c2c68c5681a7049cc0a812d01a61e145b785a902321bc4719812a82336054549841502320e3c0ec87c482332a4c3c29349302a1484a7581190e9e0ee40bb89648233055c1f796db023104ae3c2868b0de20da4ba283cd0256174c30f962302fe060c204412d8f0a1cb2095c78502561b3c4b2412b8f0a1c92093c785237904961318f0a82335ef42a841178c1e0b82087c7850b9104262e9895f02fe1542083c3b9072e000a082c6b90ba60352081cacd0ace2b4207dc4c907f9034e62b858f0191034639e851c819f1cdc4b640c78e7a17fa05fc595090d02d638389ee815f0f0c4b7406f8dfa01ba052c76d014902ae1098aa4813b1cfc11640478daa011a049c075117901e65c1833c80e709c4388407184e223b2037c3c3131d01b634189c880cb094447a406389fe0c9a02fc73d0551017639f89be808f1b244c5401782e600da009c12915610016383807f0e51000e00980d1000a44840018fbf008e265c274911500ba3c1cab595f3002d01760a68012802f005c0cd4013800a29fc0094047808e0014890801709b63dc2009c0052242) (ReplayFast.packedGroup 6 0x17cc99388b904f604f20acc80102475fec535410f80262d6a082c013020a0ebc8d9877516b504160098c4b0b3a309a05cc01316ad02b62b08b34813f071404f80ad0026155c59a40ad89c6048a04fc4e30ac2048a014d00b07b205aa013c6e90d61009612a81ed03e20f5c1f090b0803705040a2902e8027004c3ba86f500261c0c3ba86ed0092035401498151bc604a400d934315862c2c56e8a4b16d1006611283930e6e19f425382a72416196c45588b123221ffc35e879726e20dcc125845908ba11841f382c9058e5ccc4a2401380320ed46f181290052004c3769815004a009c57e8b2d156a041456740278092035400980290252378c00c83b5004a0e3c2be923711aa464404f84a7004d027e5618b0b15ba0b04a4a40278052004c0948de300320ed4012804901aa15f491b88d9110e5eec9058826804b012406a8b31158e2c3c5bb8ae10cfa129c012920a8033378c02480d5004227ec31e80190a96130c0878049025203540ac81228033004c02489fb0c7a58a40b086530c6e008405694d71bc604a401485710b4e027c38382bd00325eec3ac88d911aa221c8c880b9156a2acc5618abf101e009c56040b9a4164dc4585401996622b1c587871d16ee2c8c11280192a41027e37687548053012406a8167002608642d381f903921bb43aa82bd0e720eecaad8715028e02e41c781292c5260540b08029077e2ddc5988ac70cfa129c1128f9b241500a602480d50b4e15c45878afd16162ac415384a70cb600a437c8b0904ee027a10cc3bb0dda1dd43818c9e83f30ebc05cc0b91bc627940e441d78b3a2bea0e4c167002601242d388c72ab502e605c8013009227944fd863d2c5102e60948de302ea02e44f295588173059ca6b83bb0026012437689e5004227ec2d3955b017218dc31f87552d5a49541968e6702fe3d320b3c1670776004c6f181c92ab6079c4fd802d03ea08c431b925483930eec0eb41a183425d7a0b3c73900260eec376804903ae0ebcaad8709028e03540b383bf15fa15f42a584c30562514458081e3130e2c220b3c04901aa1bb439c83bb03ae0ebcaad87090026051c5a0854b1662130c1589451169e078c5b985790a4a218434041478c9e191423584692f120aac4cc84cb0c81033eaad948d2ab102f625e86e7019d004e0a380130b2e012406a8de30b820962009cde3017a051c00981672895071602480d482cf012406a866b02522b1c55981598ac20562009c0bd002604a455640bd828e60542cb8049017a086408bc0d5021f2d042b08b22817b004c2cb83930252012456e8b77021e26dc1da826d0cc62bd2009c049002604a46f18597302a051c5858b77021e2d2c56188311021004e0a384650b2e004c34b811705820e4439b8129158e2d3c153822505462be45a081672cc60de41dd81610aa202f4158866f03f22db4b558b7282cf2b1c16f88251046200c172930116e627cc5b64117825208641df83911572255455b40138026378c09481171716051e3ba8692822f378c34c8283161d004e2cb80490026035432d82a71bc62c042bd86fb005212ac09140139bc6004a06fc7090e7a1bc44638a83291902de37c8116813f0ebc05b80df013d026e153865b0cf6089415a84b50692503ca5094b72cf6026c30c83e30f5e0f9a06fc38f0cf6514406f8225296e59ec1da8ac881bf2b8cb1b83b5159502de1d7875128a2556a04fc0df016e0d2404f9625160d037e05b82a70cb619ec57896372d261bf41e088d911ae0b8440188871026482c22684af02ce0e84b3080df0bde134c35b822308f20d6c1ac97c9048d02de0a38af102ce196c15386fd07820b8433d969311b2221c905844d11b61e5c46b8813100658dc1d0966101be17bc26983e70d6e089c111835b06b2038cbe4879b25221fa405b81c482cf04645b54147813e5894a288c2b023219ec29a83bf044a32a41c9940f151a340c91387fd1152059a08cc2a70cb619ec08c83bf044a0ad425a8ca906920e4ca0794a107ce0f8c454809b01b6051c905803b016e27dc87b411982325d6458341198cf62bc4b4988d9110e482c08c81c9009212ac6268b371bc6156c67341c9809230ac63f8b132e8a155463a4119ad262364443963700920a9c33d8bef2f9e2f2a082c2a7023208641a98b50813f0a94154838f054e196c33d8809013e0b7c06f8af1020a122ca618249089a082c0e4923324521d1430e8147113a20741ae41c98de20eec583836316a224da082c6e31671037e153865b0cf61ccc71c84d32d261bf41e0835b11b2235c9aa8803110e204c35a86b70bde092c90597c901be23a424a8e8128bd027e1c7809f056e2bc204fc23b0e820ee4154838f054e2b6481b86e5118a09248c081bb020a19440e4835324660eec11c8b5327965a34bcf8173013e2d1a082c38f15b240dc467879704761d041dc82d3020a07261c782a705522b6481b88cd1006092c4629181112608ec3a0867b0dca122c1dc82d30cb60f149e5894927fa05dc5b381e316a6099492c97870cba1564ada41058d921cfc1a989d10e4207240cf8104856f19ecb1b9693078226144c488d911b608b444387972dae16f490542478f364a9412342a9844a2c1c15482a5854a2daa154c3a7071e2b64b1b903715e223149e589492302060c0bb885d114a2d4c2b885810ada1bcc5a342a58ea2)) (q (ReplayFast.packedGroup 6 0x56c415581e70ce20d9c20585c515025d2c02a402b8026024c00780650f0e16ac38c873d0e3e1b6410d81d90f8a1c8c4e8887b09921514a358773111600ac0ac88d328a20bcc0b3843b02f6013421c85cb0e9e17740c08287162623c43b18e89008a083c02781bd24fe03dc53741bda22e11e4755417b80261c8c007821b00ca1e1c049873d13a2151438c871f03b21f1443d84c90ee6222c0b38163137a15fc22b84e10e26104a0bcc9d102d715142e54167834e172a0acca932ab60f34acf90ff1eca136c0b3406581261cf410d81590a8a151c3b2806482b3004c39181d90f8a1df40ac849901a905668ba812e8127003c38c871f012605ac0ac858f02db065c0ad81ee82d71cf4324946a82b3004c3c385c5032d024e38c816d0a9a153cb9b86db0996046431e864508d651ac0d8860922ee024c0ac81cf25664d7c04498b082b3004c0078787043607643e2873d0e321c8c209874f02b21dcc0b3c013137a0d442bf8cbf17aa30dc4e08c0c82b3004c1dd8317137a15fc65f8cb9193a32ea049c0132e6e153c0b687190c8a153408c81b10c1245dc265946b0c7a1b6c10d81d90f8a1c8c3be925d062e26f4049871308261d3c5994093a99e4acc10f935e80cb1d844e8806526a101ce009859b232e1e1a015c02b1f7604e47b6402b827e28fa007c0130056003c3c2877b0e3e1c8c9fd807301aa024c3e284a081a31094068409385a61944a528387099205e2039d3fb06560562015c0130e3e1c643c2800f079e0e6cb37802b00e603543e28093132249b2049c723094101ce1b3873d06621a2c380829909de4fe44c88192806713a4019402b80261c8c3bd8785001e0f3cb3787c506ce1cf40ba802b237207944c8817f01121e3404984c3121a4d7cb26931d0e9e533c16189e900e5024e38f89d10d9a0cb4925402b8e321cf438f86d90f0a1dec391800d094203442618c33085a165c8f981010e9e2cda007c7850ef61c8c015800f02ee0e6c0494059889a113c260400f95264cdc351800f00ee054402c846908ca151c2a48433001900ae04287850e7a1c6438f8167005646e42ba402b810a1cf401586a30d4a0acc334402b805602141cd873d0e0203120b3c0850d1605ac01681672fae03120b3c1bd02d61a2c0b38a930f0a1dec39e872302f64cdc3528077037e054432387270a8e152400697b90e5d05eeb2f868b0cc251fc14b94cf042e2e6c0bd41bf952602141f78582837b1dec1e6417b8f0a1dec38c871f0e4621ec0dc95c902b600320b5c01302ce1a2c3e28a930ef61cf438c82dd13a204f42648119263a00dc32394ef0d4a0f3493680a12ab601c20b3c013079e2a4c03b87c50f0a1dec39e87230c9e18fc13e80d52ab643f450c90fe82b3080c0064129ad1a079a039c01304e201ccb84839682470b2c9d895b92dcd04661fd84cb02f5044e16a970e821f004c5ba41078e1a1df42c9876e820b1df495e40ff8332067448680fe81731be42f140338066520451d40ad802607ca04fc013020d026e1e694512d1a07d41a6829906ca024415d81cf00f901e600984928093012403c8e99047e3a3203cc2450486416a024d06b2162090475440398d765a9a010c01316f100660448434802700640098129156d004e00c8129002602b455d40198032004c0248612803302b404f8013009200e400c866b00421e04bc9838f039601e46398c4517ca192c67340798f02004c33597930252072c128802106e22b541c786ed00f2026c3258b150e0e1a1a04dc01304f233d41098cf080f31bb409480130e72309c6218c4708021c1c0df826320f1006605680b9015a00e40098b03015a00e403c809f0032026c0098393021e1dd446f828300060ed45ef409b80262c5461388df044a0e4c63e8a690cf632a404d87fd024631d200cc0ad007201e4009856113d627b46138c59072600640828a68821f0d240874079802601246398c4519d60d244b98cee8073044c05680392eb2027c009810f02322c5463c8c050e0e58dcb498bc711b207fc0ac8079110e05cc63a8215295e31da08cc09f015a5d6401c810f002601240b38cd919d6304c38396372d262f9446c81ff02b201e4443817302320854a578ce882cf02b4bac8039021e004c5ab80130cf60a9c2bb41598cde06f208ec3bf15f504163ba81290766321445c800300020ed499c40ad8092155406a409f838a027c0568555038a027c28f80ad820a004c3ba80ad18f904160ac811d020a138c094801302ce2cd429281c9157e33cc5f3816b03d90726009811d02b204140b38b350a4a1bb4381919909c607240f88bc717d21004040915083e302e40f6c6ed0e06466404091512e9a23420e4c01302b22cd40948561178e2e3c0b5c3b50726000a0b3c01330a22b520acd815002604a408e8abb0e061bb40098279050648946248a251495047608280130dea2fb40098cf518fa04a45d382df037e047467c84ab054e0004955907e823b004c0948ba7073a0b7c67a80391896192c16141058252004c2f2810506de047416f815902ce2e9c0e5829e82cf179413c41598eea0b041c887370252004c5d382250f0233e40b58159182e514467b82e516690476271810506de059c09480130e721e043ba8cf9174e2fb41da816b182e4efc41d811d07ea4c9a0b5d7fb0f31059e337812900261ce4bc98bed0e06) (q (ReplayFast.packedGroup 6 0x1c7c391835307ee5eec04181210eb2019446a88db1a820a549a787930f2e078c05593610ebe0f942fa82f300b2073cc2d810a805b1c8c38c800f00e208343c28369005a5ff42e580a38e7a5d0c07f830303ba15140ca402d8e4601c4016858d0b9500b6016800f06d60abc21d91f705421c8c38f871900e20d8c39e820d13b61e141a980a305161fb4144869126ca0bcc0f383b101fe15c4b2e807d0992274408082bd04de1df4aad8ed90b560fdc0bd8733150a117c46c88d711b6221c3cb812707d2038caf6816b20aa44da0b5c4db09b2133c6a888b6814700b400787230e3201c4106877d0b960d8c01893650e7a0ec407f81af13a500c639e83cd0e920e94051402d801e0dac15791f70e321cf4106872300e200d401680312d0600240d68285031a274c129816b033105ee3be817a831b119403e417baab60fdcbdd838b11b2221c0bd8b0b15ea2da4687810e82f705ec350412796262c949208b3c80e3024c38c800f00e20cbc18f96c10996130c2358465024e49ac0d69176824f0da4391812680e31cf4007836b06c61c7c38c872303da00d4016800903de5d140d981ab24ca2644044840d031a01c40e885f6831b5d1401a873d005a0024aad80ad0a8a0682056d55b0a9e1d8402f4071806a0dac0d5808903ca103493280ad03e20634138819b00e107c603281c9166d02b61808305039a02b20d9c00f03da07bc1b5836928ea00d401680310f0a17140d4854f030605fc60791cd039a06ccc1096a8815b318c03280ac83df07b4007836b06d251d41b19745079a1df43b2823124ca26442a790670362303a0f6c0930b8a079a056cb13015a46920e7c6e31301004e009821081d7004c0754133802604ca0e5c0130e15022e009808a8393004c2f341c580261f120dfc013072d06f6009888e8373004c5cb41b58026315a0cdc013144105ee0098c8c82f3004c97f41758026247a0b6c0131235059e009878682b3004c60a414b80262d320a3c013165d04f60098af68257004c5ac412980262cfa08ec0131619042e0098b708213004c65640fb8026258207bc01315bd03be0098bea8193004c5bf409b80262c82047c013158902360098baa80eb004c5b5407380262f6a02dc013187d00ce74a85fb1d3900ae06e8cc6801f004c39e805b13a20af4007802b07720e3c38f803305aa1b3419682d700ba01cc3b0873d04522664129829680e7004c039879513321e1c93883f700ea0efc08e8567161901ce009807316821e54c444073802615c40398aff161a1b8c20e8795161501ce2b88795133201cc2a897bb14ed017616a81e680671c7c38c873d05a200ac3918a930136556c1e6803300ca004c57f8ae915a22cfc4e08b40806700cc206405b8026016c1b3815b011a1c7c38c873d05a21324261800f00560ee4391840d00ba023c3be80d5094a150c3b0825a811f556c1e6806500ea2d02032c6b309ae136c7b9405d832a1514047405b80261324007802b0772132c117871f0e321cf416884c30ee61b6c391805b00ba019204dc77d0127004c064406585ea57240dc405d802600b41dc86db2d1a07d412e826b04d20d444eb83cb00ba01940c1808f8b96015203ac01315fe2b4459f8a05166501960ca854f2efa1914bdf405d89921cf40848543029617140ca405b8992132c11781630232079c01b80c1032a02c42e2899080571cf438f802b0ee60544261805c805705dc0154055894a0352015c00f0e7a1c8c9e58233010a2a4c015877b247a016c55190a707921a542cd863d00aa0a6c14b8967042e2e6c017843126c101560098253125500ae009800f27962a4c38f87190e7a0b441c7872306a601543c383f72e5a5c0401597bb07760dec4e8926b26c20bcc1c588d911aa236c44987930f2e131c1f183e503f6019459e8ad1206e2cfa032c00f00560dec549871f0e321cf416897010e7a274493585ab0e321c8c032405981c201648d8406581c204f4104820f096101560098785019100ae03a886d06220e34234846b05b600da007c02b001e1df402a80652372079cb46808480cb004c02a96850e3e1c6439e82d1001e1df40ec87c50e46126459b874f081a45d4549405580261c7c007873d0b361d9438c82d10efa07643e2872302da15144e8804d02b6588c93291b912760212026c4a101a900ce39e84c91521003e009871f0e321cf4168800f0f0e00ac0ec8723006652d4b80819b032e03b42e2815b12ba3bb4208854d0a9e079c36d864f0c8a06e404d81472b9100ce009800f0f0e00ac0ec87c50e7a1c7c3918161025a00cc044808f15260c640858773009a067409485710a8a151c2c6932113a21b3415e832d00aa514414a82bb109a274c33b80130f0e0fdc16c873310622c245838b0d15fe2c0457e89ab04c101567b28fb502565522026c5c5025100ce009800f0f0e00ac0ec87c50e3e00cc2e28e7f030206a403b840d012217dcaad83cd00e100ce096819d0026003c3c3873d0e4605e4009800f0f0e1c8c2e580130e46076400787c50e7a1e1c36d91970e3e1c6436c859f2e5a0134a0881750a8e015415584310702556c01940558db6465c4f1956901f50136a08871f0db610344f186cd01220cb40778294806743fc7da90fb21fa00cc781402b80260764007873d0e321c7c10d80930db201943c38175005606d49a895a30c06) (ReplayFast.packedGroup 6 0xa61c781bf1a625efa010c077132201840008f8b22e23c9c0148d09012204bc0104029841e00f404380ed06ea45ac7618fcf089a02541218139005500867c58fcf21020baca0e401b817a023200ac1870041004608f808e800f001c1ec83d30022000c012801521761f94842820500a23a5c06d803b1bc21c8c01483ff00e2530200ac00707a60f647d290bb0276001c1e983d91d2e036c0088015034a1f8c3f0803b000600943918029163a55fc1029059210a01a4a6c401587a6000c1ec80250b761c8c85b4011800e0f4c1ec8e9701b600ec00180250e4642ec014844f029200447d285bb009e0b7c0d295ed0fbe082c3df90590bd20c147a94011800e0f4c01283d906d20d8c6f08930800f001c0128199025a0672003c007217e3a6423c90b1017a026a003c01b004a0f7c00180071f6a030c09d804f07be038400880c900290046754804920d6081c008400780360f7c0018ea91c1e038437882df004a032404b804920d6030c0038f6501fa0bec39190ff0292004469b8053212243ec28a9216800f038416f8141000e004204bc02500360f7c00180c90de20be404b80c3002b0f7c1828f6502823aa4070801504760042064c20f2205030e3919103089e43fa00ac3df002a000a04bce0f00a6014487d90910a2a0cdc0d894dd0c0a276a00ac0e105be0c147b2815f1f6a050475486f11fee201c49f87f30f86045407a80150e4643fc3b595e1220643eca39909123b20cdc0d894dd242e17c4bd5401180760b7c015879d183600443f78f6503820c14835401b804a367c7419005203e090c05e90350e4640cc817820f003603ec064836306d2025c4988f92812f0b7c06e8243007640a409f80c300561e747f787ef1135006e802901f206a0094819820f0e4640bc0068e8301ba090c01d90291b3e002c138801b1f26013c09f802b012e02547e98ee91296030c09b981a818740a416f830502be3cea00dc02500161c7c00687230e32367c061802500164014819820f1d0600ec81481370fca3fe402881511e76064c00d981d00560254774415182a2367c27740c9a06a1c7c38c82431b3e02f40df80c929aa23e47f782eb05a23cea0abc1570005061e094809b030e158406a41878d2a528c0da418581aa1554094417b846208d4004416b89d604ac094855b0135051e05e98528173051c05c838501a902e60a3816b15ce05ec57e80b9166206141d640b982d605ec0a38be30a1e528c05c8b2882f72c940b58ae7028e02f40118b2d0dc6614c46291812d26017c598416b828e02f40118b2d0cae05ac0bd8b312f7625249e5885d164a02b437194c902ee0a720c2c6e3164905ee1e38be282d705ac23a8b3082d72bf41df8155165205ec0b58ace82f7008c5968147017a083459386fb0a2e2c920b5c147140a2c9c056c093015a02ec0da40ad815a055629e81b48173157459240ad815a2cd437180b90bc2024c05e8b6f28a22d5c5aa86f92ed1049ea288b54815b024c0f095e12e5a08348fd853109861cf405c80ad0ae202f40f3862d296a05840aa81270e9d055657f82ff167102b60498155296a058417e80ac82ab024c05e8b350bc21b8c20e817a81730c64049815502d62cd437180b902f72dbc5ab40b9817a19ec32b80b9299105aeb85809282ab024c2b893cb2c4a049e0c186f2824325245a4411f9566159c55b41018792020a04cc785013247a41198383267503fe0988b6317ad02f605e81b481c705bcb3e40bd817a0e3c0ec40d1823e280a063c73d023e061a061c363126102f61ca80ad95f6159c57f40a98baa02f2051c62911aa0e649f9925f2315020e5f1809280fb01f48b78fd11aaa3fa203ed16324a245ba038c71f0a25017e381877d24490166395800d0e4901563088166809b3b0c8b58479048606e201ac035035246b201ad7570a6e171c0aa80350d921b5436784ef036e256201ad7570b8605fc2a681b4805b0a7434b80d31f2a36ba007c2d3070d003638f8719001e0d8c02c8035005a01c439e87232e2600343b287610b32166c051941100aa192418481850a86099c056804c80ab00b402c87230e3e1c640078071006a00342cd8599014650443b0876507621cf40cb854700bd00361d8800d00aa1d540ce8197059e030c0b180d1036d017e4e993a680b300d4038800f00b21dec1b4836b0762079c018947504560734b4191bf00be0664054925c80bf061414084d53011016601a802d00e2003c38c872307625a14063800c806b003cba2803480ab1cf418186490612130c0064035801e00d43bd8363079a1c8c0078071005a00d43bd83632ab6013622d80d4806b1c8c016800f02ce1cf41b583630e3e1c64038882115460da402a87650ec2166c05197fd2822017c0c48065009900c60f39475039a513c8df8a670a9d00b60078059005a1c8c38c807106c608343be83690b96163401880a32822030c06081b700fa00d45dc829480fb1df42e580310b1a47dc106800900fa08ac50040098e7a1a7c0044065ae8a066a02cc00f2e8a066c00783630e4601c42e5858d0e32083438f80a328221df4ba2955b079a15c439e89db0f0a16ac1a983f72f761d6446d879707ca016418181851f6a3c0c94d8fde80b301c438f8719001e0d8c39e820d13b61c8c2e580a30efa5d141e6955b0b1a50442b8802d04de1e143be85ab06c6)))) (q (q (ReplayFast.packedGroup 6 0x483c46d879702ea236440188d52322221c079801111ae204c16283cd000601a40038051065200942d585c70b8a43fc87e814d2201008600e8187002a04f437e83c10016483c46d8797023a05d446c880311aa464444380f30022235c40982c5079a0e3c1ed80690649007609e800b023a00740e28129002a1bf41e0920f11b61e5c0ba88d9100623548c8888701e6004446b867b058a47dc03a85d50caa00f437380a90d42042cb4b814b025608349308aee803b061c00a86fd0782483c46d879702ea236440188d52322221c079801111ae19ec1f18c6d06a603dc37891f7010a01d40a580a90251002e09e811d030e0f3400a83c10016298c416802107c60d5407b804f00460354020801c809f04f40c38015023a002c531882d078200841f1835501ee0f34085867f2f4e0044020c041076242c2010c015027a0474162818700160f041e682a1009e042c33f92272f4e52dc00882210092019c01091b706aa09cc1d880f6809f005401180d50112007604797a704da1a0c2bd80b924c2052a005c13d023a0b140c383cd002a0f041c7819b003a0a841ed806900160c94027881301aa235cbe1889f244e02e42bd810b00be052a00ec19b00920e3c0c383cd027a00541e0822900ce014c035804104e637948db848d003901a60f182a104522e6409a93a8800f0b14006812b06a600541e086fd14c652aca04806f105a078c1f183e505422e640488007060201a40088229012b04d413a406986a60f04531882d07c60a9c034826c800f0a8414a819f000e04d407380a104520312048c0f71a8a04a2034c02302f1003e082877d001e040451b858f00d22cd40488353010218bc36f8101012a159c602409586aa2f7cbad8bba80d304c40c3400f8e0601a45be800e812303bc1aa8158801f05ac00740218042003a035c06b001d023604c800e8113184400740238046003a043c4c5001d021634c81ca80ff1d9c007407d8cc2003a03dcb6f001d01de34c921e80e71b04007401d803a003a038cc41001d01a63bf800e80cf1e5400740638fd6003a030d1ff001d017e97e800e80b74bb40074053a4de003a028c69902cd013e3c2800e809b1a2c00740498cda003a023c69922e50106159800e807f05dc0808b5b2e6a2d0201ec655016d00ee05e9228806b0e9c07140318efa05a2016c6db008d00ae1c8868c804f1754013402982de005a007c00f1679006e1b18122801f043c2b38b1e801700a41c783a3206a003c75a80010486006c2d5800101ba002c89c913308f20ddc22587b110b2077c25c401b8002003c75a80dd007600a41c783a3206a002c89c815b237203a489980611e16035c3d587a725221ecc00d95c5024a00ac03381eb1eee3f0c07e96168057083c89f401b9e1644cc000800f1d6a090c014838f074640d40059139017a44f42d98485003612b4084400f80520e3c1d1903502b6079400786f105be0e3c1d190350052000405e85ab01da002c89c815b1c6e062c7bb8181028a3f8cb8184db01f21f1c43a802b0ade44f42898fc32266013c072844b08e6564c89581fd041e48ac03e400f80520e3c1d19035001644e405e800f03163ddc26d8072801f00a41c783a3206a002c89c80bd0722062c0ab8f77030204bc00784db00b500ae2d6853f0ad500a617390e880430f0446b88db10261e5c19283e303c60a84925400b804206a401e80210056057401480410a6e08a40d481a7154204d400540298052010401080490b8e07140014029805601040108049005a00fc2e394eb079a0cd419983310352170c0ae819f0de20d7c0b280310a5e115401a831b00520a4c6ac977d30e619340268a45026500a601a815d035243b42e185c7061e0a74014403f807e0082024c041005600842e1803f0139010601583ab0042171c29b80770a621c6c390802d0056170c0d481a7031e060c048955b079a086c0e990610a9e46646d780d3227900b6010802d0b8e170c02f8365146d00b6020802080570084015821b008100ae0158531004100ae016802b0042170c2e380490042057429b81a91542170c11b81e70369013627a8f371d7e1f645074049946e0f32016c02b078a00840d4803500560cac02485c30b8e027cb468a7302ca079c22a802c809311bc010402b809200aa016cdaf005a27d4589404980420d94020c537034d00ae010802b007f03c401ec21d00f500ae0108023004200d42e3802b20ea3ddc0008207007e44cc0728e3706a61c8438d89db03be44fc7e1844d009e04e40af93e502fa0ab41ce82e3038500ae0108be30b86171c0ae819f2ab64e5c11992431526572409a8b990e364c1401684151d7e04ca010cf5d0e460574932802103ca06acae7802b272e350408d80412752066a015c15d03561c8c01080850e4201fc015827f294900ae0e2804080431c8c010804100fe3d72010c72302ba00840d54029a1463c9c7e78f8b22e205c48b59161040a04e40d1402180420d8c07880ed0e3600a4826876f0e760e3c015830704e2066a015c4f71eb900a607880ed0de20e3c4c883cd0e7e1b74ba29399059a08cc0bf86d902e6303c014829901560fe48e6402980020e3c69886970b4a121c02640218e460084bab80f100010086150838f13220574bab808901da0214390871b06560cc4014873f27763d7427182031132018c27784870041) (q (ReplayFast.packedGroup 6 0x9c5f183a901a9009e0038013004202f4c1b8027169e189425e8b40804f00840038013017a60dc01380bb022d009e0108007002602f4c1b9730804300740038ac900422be45028025815a2baa010c36f00422bac083809280430074564800709c60084a2a804b119a231405c884f234e19f4041869507762674319800f01aa15e42538489082e106cb298af2801f001c32b80bd00260b049a6816128aa233c3cb88cb101a020439d801d001600442d5800f0efa0f941f182f10006067c070811101f200c40ca91ef014e0362010c00b00fe004200ec01d15d2001c2b38ae4803b001c00980bd306e002c00883b10006093c0494019800e005e3718a08802b001c37186e123ee2ce2009c0070dc61b94370800b00222ce48fb8ad08017004c003800b01aa0054056950c802b004c003800b01aa158c0038b4116660efc2bd879080270054009800b01aa005c00c8ae90d5645d441497288033001c11280bd2e32496c3cc8d9b0dc220940dd8b39110e5acc2de8b3b0cf2482a00bc007010e01c4574862116710056003800b0ac60352009c00b00262b4406a8563000d004e003918f118a469cb3183bb0105002e011800b17c60eec3be823b06de001c05e82a71172027c38b81070de220bc04083e306a618ba005c00700462024127823b06de001c04f8b410dc65c644d88af88013001c056824e800f06d4004814b000e49c40494007801600240a581b5000e1194234846b0172026c15584a302520db403a825f28a2042a005c009029601ec0494009801203dc00a80170015002600981b50e7a001c00480df291a1064b9440098012001c38481b50e7a11b42648363118e1bc40b1968d022600e4b944009836a001c384873d08da13240bd82cb06c6231c0098019003a0c4cb4695b9023200240ed834c803b1cf423684c902f6132c16588c706160654a63834d02260a3c08c80b10011006600580130762023c112800706c60e3c00a80b303220ad44ef80610376042c04d867f0cce010a009c00b036a1cf40038709002a004c07b88c706c60b2c23680c727560d3426491e50376044c0b1800907760464091810b05220a3c14692270c8e02c446c8653016603044018065049a023a009c00b002a0efc0094017933604a2009c007036a04a416f800b06de00540e2895502965144085867f0df21ddc0b094b50125002e08e81b502ee4f2c003c13d000e002c03a8017025200640a5809b097a004c00e80f68033026c0038019025200762ad9745025500660948017001601d4003813d01ee004c25f80190255004e00a86fd0e6622d401388d5002201240094017825204f40058075002a1bf41e0920f11aa1ccc00b80f7116a0afc46b85d5000e351425e812b02960066b8580d50ac2026a00bc015027a1bf41e0920f11b24ac400580750252006400b810a8033183c933809a802f001c9cc873f0e0a1bc436c82cd0c821a449b096bd07f207dc00b400b803a002c04780150cf604f437e83c1241e236444380072c6e03dc4498021021600640f191b70c0250ec20b809b302202e44ec828f272d006609e80150dfa0f0400e920f11b2002c0478887004a006409e80150dfa0f0400e920f0016023c010810b054e196c17080291656061c04782a7000201442d585d711b2005433d873302ea05b404d93f9006623a411e822c8053002c00e808f054e04f400a963701ee1bc40038233003200a439f802b13b2591c2fa8497014a0fcc0e881c7006e005409e801d0016023cb1b80f7006a001a015c287272d00a634b92b30bee026c4ec807700510066003813d002a1bf41e0801d241e2364005808f0042042c11982a70cb60b8430a867b110e482c226963701ee1bc446b885f02ea05b40128697003200bc23183f1085224942fb814b01360754be784af01aa00a4b668077038e592c2b8858d0ed213c4095402980560a6200cc13d002a1bf41e0801d241e2364005808f0042221cb1b80f7054e009434b8007059a1cfc01486dd0e0e488c959801901363e0c015d3f9008900a609e80150dfa0f0400e920f11b2002c0478021110e58dc07b82a7004a1a5c0038233059a1cfc367802d0052577c00cc6f1256617dc31e807703aa126c6c58509003100a634b8299019a124406580c50136011405a95a0804b02e4c08809a80430074005808f002a04f4003963701ee0b3439f93610e0a21fc1fc8bb5002a04f400e800b011e58dc07b800703ee00a49cc401d801604f400e80f7000e5d141d3812b011a0612009c01529621a0c05c806308ca004a00ec2df01160074a6c80728027061c00a83c1113e489c075801324c2042a00ec04d002a016c085867f18da0a8403e400b8016001c0ec81b480170eac003c187027a00541e086fd02ea04741e6800b241e236446a88db1006221c8c8879701e6004400e8021000e01d433891f7002a19ec08e94b70c661bf41e0920f11b61e5c0ba88d9100623548c8888701e6004411482a111ae204c40682c501ee0d549e092c303c651f414b813502161a5c015827501721bac0dd8891284a0bb2003c0070042061c00a813d0dfa0f04005920f11b61e5c08e817511b2200c46a9191110e03cc008801d04520a8446b8813101a0b141e683b101ee0d5496186e905de078c0dd8b990129001e0c3800b027a047400a8021015e007415086fd0782) (ReplayFast.packedGroup 5 0x2b42005c009001e001c1e08ac928a202b456d86070c1e054c3778ad88013001c32b800f001202f456586e5002603540058b0f0cf6007c00d4013800e003c0048acb28aa23148c0801315c65a4c00e4013800e003c0048acb28aa23148c086e5017a1c240098537151214c457f8b0f1602157437d9215301e2c0cbb480b90ae25cdc02e968507761a5c8cb810d11a651440fa849f006d004e0048475161e19ec3848007001e2b2ca2a88c52302004c58386ef000e002402c8b0325aa006a009c007001e00245659455119a221c0098011295e177a009c00908ea2c3c003800f1596515446688870cae00843078bb30025008600485de802708a433d800728aa23148c088cd11264ac437286570df249643079219007617f42b885eb00da078c1dd8417037602e409a8eb8801f00240078013003b075c58740138ea2004c0078009000e02f400e8ae32ab6168cb30401d8012003c00a8b010df61d4400982df000e02f457f86e30ac61574bb48e0101aa2c0c1dd8585019e02e421b97288027003c009401b815a2c02009c00700460354004840e801f5d140da400d82422baa005c1d7001305540058013001e003400380bd16b60efc0048b3516861b8c37d97690045002e0078013001601540084013801e00343be8078801f003c45c8012802b02b40034013802a004c006800f001600440118007017a000c1d880ff000e0efc05e86570dca0b04051803b269a14fc0934015800e0034b984013801a003c00380d5002600542ac8b5a802b035400380bd077e156456a86e50582028ca0386f9017d004e00380bd0006002c1d88010801b003ca28801501aa003400380130036515446291a7001e00742cb8020803b001ca2a88cb0cae0b04372801d004f001c3988b73169e0b945a040218b1652d40a7816107764f3200ec3bf140a00ec5a44015800e02f400d800d0b560144001800b002208a4009873d001e0dbc00a80b908ca1a5c12982572d1a00748bc96a50856050c2488163019a015a00ec0070cae1b9400e856530862c8a00ec00716e628142cb8b48802b0054003400d800e004c00d9455119a221c32b800f0016004438788b92ee60f2c3be800d0102513406a80b915de0e7c1508059142639cc95085868037002c0448010802b54341df857d0145004e00580110112002c00880070126006c00988d50f2600540a3401b8206001a009c00f0016004400380bd118e0ec400980030776093c00d920f244e10ba009c73d118e0ec4068400f805606f4015836f0052143c0138007002600841de801d01aa041c2688023001e2b54bf88ad280570dbc014850f004e07242d04029800e))) (q (ReplayFast.packedGroup 3 0x530c00988c500224604b4982010041003692c980f0019004e0058007001219eca618bb10021002e0048007017a002c00a83c100261b9470086fb0df202b40064013802a0f040058009000e003c05e8ac9129221740098e00802b002c0078007017a005c20e400b8012003c00a800b003a006c37d8ad2803b001c32b80bd0dca5da4b30803b0df60032005c015001600240039455118a46041e083bb0ae2007401093cb2c4a00a40c185ca805300241e0800728aa23148c083bb003a0084b1293cb0e120b4c2b8958f0696060c0f4402195d65e7c576401d8ae2490c004401b8cf6001c32b800f017a002c9aa80138dc6) (q (ReplayFast.packedGroup 2 0xafc00183ab00221a741538b6d00021bbcb598047004e4cdc002400d8012002c01f93ca801700240808007017a002c0098319015a0054c2988c5230200342b8971f1485005600780188027003c00c8007017a002c06a867b0cae614c00f88c523025a4c012400b8cf60024003800f017a002c056801930a6) (ReplayFast.packedGroup 1 0x10046024a000c0090202002c000824f00a10006003800f001204040058ae10dca02f4a2a88cb101a003457c93ff0376)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34949 : (runProg 6 (evenMask 217) (s34949,get4 s34949 0) p34949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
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
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h87 h96 h102 h104 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34949 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3530,Z7423,(R u1 Z4 1)⟩,⟨(R u4 Z976 4),(R Z4498 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1729,Z5429,Z1729,Z1729⟩,⟨Z2639,Z6502,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z166 68),Z3763,(R Z7565 u64 64),(R u68 Z166 68)⟩,⟨(R u87 Z1160 87),Z4670,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1982,(R Z5688 u102 102),Z1982,Z1982⟩,⟨(R u53 Z2818 53),Z6782,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4086 u15 15) u79 79),Z7738,(R u65 Z421 65)⟩,⟨Z1325,(R (R Z4970 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2222,Z5849,Z2222,Z2222⟩,⟨(R u57 Z3015 57),(R Z6991 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4285,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1485,Z5087,Z1485,Z1485⟩,⟨Z2413,Z6246,Z2413,Z2413⟩,⟨(R u124 Z3301 124),(R Z7160 u104 104),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3591,(R Z7447 u104 104),(R u65 Z23 65)⟩,⟨Z1023,Z4538,Z1023,Z1023⟩,⟨Z1789,Z5505,Z1789,Z1789⟩,⟨(R Z2692 u60 60),(R Z6561 u116 116),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z202 65),Z3801,(R (R Z7622 u64 64) u104 104),(R u65 Z202 65)⟩,⟨Z1182,Z4713,Z1182,Z1182⟩,⟨Z2032,Z5721,Z2032,Z2032⟩,⟨(R Z2883 u64 64),Z6826,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4116 u15 15) u79 79),(R Z7762 u64 64),(R Z490 u106 106)⟩,⟨Z1355,(R (R (R Z5000 u15 15) u79 79) u102 102),Z1355,Z1355⟩,⟨Z2241,Z5989,Z2241,Z2241⟩,⟨(R u124 Z3094 124),(R Z7029 u116 116),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u32 Z777 32),(R Z4324 u102 102),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1515 32),(R Z5155 u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2449 u79 79),Z6318,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3355,(R Z7221 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3642,(R Z7473 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,(R Z4584 u106 106),Z1088,Z1088⟩,⟨(R u4 Z1827 4),(R Z5550 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),(R Z6622 u116 116),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3866,Z7657,(R u78 Z262 78)⟩,⟨(R u57 Z1242 57),(R (R Z4916 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),(R Z5760 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),(R (R Z6873 u64 64) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4152 u106 106),(R Z7797 u104 104),(R u4 Z557 4)⟩,⟨Z1381,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1381,Z1381⟩,⟨Z2321,(R Z6100 u64 64),Z2321,Z2321⟩,⟨Z3158,Z7079,Z3158,Z3158⟩⟩,⟨⟨Z885,(R Z4373 u102 102),Z885,Z885⟩,⟨(R u32 Z1560 32),Z5339,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2486,(R Z6394 u116 116),Z2486,Z2486⟩,⟨Z3415,(R Z7259 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3721,(R Z7510 u116 116),(R u4 Z147 4)⟩,⟨Z1115,Z4625,Z1115,Z1115⟩,⟨(R u53 Z1887 53),(R (R Z5663 u102 102) u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2760 53),(R Z6725 u104 104),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3910,(R Z7691 u104 104),(R u4 Z351 4)⟩,⟨Z1290,(R (R Z4951 u15 15) u79 79),Z1290,Z1290⟩,⟨Z2160,Z5798,Z2160,Z2160⟩,⟨(R u57 Z2951 57),Z6914,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z599,Z4183,(R Z7831 u64 64),Z599⟩,⟨Z1423,(R (R Z5038 u15 15) u79 79),Z1423,Z1423⟩,⟨(R u46 Z2359 46),Z6174,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3245,(R Z7122 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z916,(R Z4472 u102 102),Z916,Z916⟩,⟨(R u32 Z1623 32),Z5383,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6456,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3471,(R Z7361 u64 64),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R Z7428 u104 104),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R Z4509 u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1738,(R Z5453 u102 102),Z1738,Z1738⟩,⟨(R Z2661 u116 116),(R Z6530 u64 64),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u68 Z170 68),Z3780,(R Z7577 u64 64),(R u68 Z170 68)⟩,⟨(R u87 Z1164 87),Z4680,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1998,(R Z5693 u102 102),Z1998,Z1998⟩,⟨(R u117 Z2835 117),Z6790,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4093 u15 15) u79 79),Z7743,(R u65 Z428 65)⟩,⟨Z1330,(R (R Z4974 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2226,Z5862,Z2226,Z2226⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7003 u104 104),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4291,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1497,Z5113,Z1497,Z1497⟩,⟨(R Z2425 u15 15),Z6258,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3317,(R Z7166 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,Z7453,(R u65 Z27 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4550,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1802,(R Z5525 u102 102),Z1802,Z1802⟩,⟨(R u53 Z2725 53),(R Z6567 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3826,(R Z7637 u104 104),(R u65 Z212 65)⟩,⟨(R u32 Z1200 32),Z4730,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2042,Z5731,Z2042,Z2042⟩,⟨(R Z2907 u116 116),Z6839,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z517,Z4126,Z7771,Z517⟩,⟨Z1367,(R (R Z5004 u15 15) u79 79),Z1367,Z1367⟩,⟨(R Z2266 u60 60),Z6010,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3101 124),(R (R Z7036 u64 64) u116 116),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z799 78),Z4334,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1533,Z5173,Z1533,Z1533⟩,⟨(R Z2453 u79 79),Z6338,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3373,(R Z7232 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3649,(R (R Z7478 u64 64) u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R Z4588 u106 106),Z1098,Z1098⟩,⟨(R u4 Z1834 4),Z5562,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),Z6642,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3875,(R Z7665 u116 116),(R Z303 u15 15)⟩,⟨(R u57 Z1254 57),(R (R Z4937 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2126 121),(R Z5767 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2933 121),Z6886,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4157,(R Z7805 u104 104),(R u4 Z564 4)⟩,⟨Z1389,(R (R Z5024 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2339,Z6122,Z2339,Z2339⟩,⟨Z3206,Z7085,Z3206,Z3206⟩⟩,⟨⟨Z890,(R Z4381 u106 106),Z890,Z890⟩,⟨(R u87 Z1594 87),(R Z5356 u102 102),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6409,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3422,(R Z7277 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3729,(R Z7520 u116 116),(R u4 Z153 4)⟩,⟨Z1119,Z4633,Z1119,Z1119⟩,⟨(R u117 Z1914 117),(R (R Z5667 u102 102) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2780 117),Z6735,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3958,(R Z7704 u64 64),(R u68 Z365 68)⟩,⟨Z1302,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1302,Z1302⟩,⟨Z2198,Z5818,Z2198,Z2198⟩,⟨(R u57 Z2955 57),Z6937,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4188,(R (R Z7840 u104 104) u116 116),(R (R Z621 u14 14) u15 15)⟩,⟨(R u124 Z1435 124),(R (R Z5043 u15 15) u79 79),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u46 (R Z2370 u14 14) 46),Z6190,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3257,Z7130,Z3257,Z3257⟩⟩,⟨⟨(R Z938 u23 23),(R Z4477 u102 102),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5393,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2581,Z6466,Z2581,Z2581⟩,⟨Z3489,(R (R Z7397 u64 64) u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3570,(R Z7433 u64 64),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),Z4520,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1762 u106 106),Z5476,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2669,Z6537,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z174 68),Z3787,Z7588,(R u68 Z174 68)⟩,⟨(R u87 Z1173 87),Z4689,(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2021,(R Z5701 u102 102),Z2021,Z2021⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6803,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z440,(R (R Z4100 u15 15) u79 79),Z7749,Z440⟩,⟨Z1337,(R (R (R Z4991 u15 15) u79 79) u102 102),Z1337,Z1337⟩,⟨Z2233,Z5958,Z2233,Z2233⟩,⟨(R u121 Z3039 121),Z7013,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4306,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1501 32),(R Z5131 u102 102),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2432,Z6294,Z2432,Z2432⟩,⟨Z3325,Z7191,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,Z7458,(R u65 Z31 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4560 u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1813,(R Z5531 u102 102),Z1813,Z1813⟩,⟨(R u53 Z2732 53),Z6582,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z225,Z3832,Z7643,Z225⟩,⟨(R u87 Z1211 87),(R (R Z4907 u15 15) u79 79),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2047,Z5742,Z2047,Z2047⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z6847 u64 64),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z543,Z4134,(R Z7784 u104 104),Z543⟩,⟨Z1372,(R (R Z5011 u15 15) u79 79),Z1372,Z1372⟩,⟨(R u124 Z2274 124),Z6042,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7048,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4345,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u78 Z1543 78),Z5186,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u46 Z2458 46),Z6354,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3380,(R Z7246 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3689,(R Z7487 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,Z4596,Z1103,Z1103⟩,⟨(R u68 Z1848 68),Z5575,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),(R Z6662 u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z334,Z3880,(R Z7672 u64 64),Z334⟩,⟨(R u121 Z1271 121),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2141 46),(R Z5778 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2938 121),(R Z6895 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4162,(R Z7811 u64 64),(R u68 Z580 68)⟩,⟨Z1393,(R (R Z5029 u15 15) u79 79),Z1393,Z1393⟩,⟨(R Z2346 u110 110),Z6133,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3211,Z7107,Z3211,Z3211⟩⟩,⟨⟨Z899,Z4393,Z899,Z899⟩,⟨(R u32 Z1608 32),Z5366,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2505 u104 104),Z6422,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3428,(R (R Z7292 u64 64) u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3739,Z7528,(R u4 Z157 4)⟩,⟨Z1123,Z4644,Z1123,Z1123⟩,⟨Z1928,(R Z5673 u102 102),Z1928,Z1928⟩,⟨(R u117 Z2786 117),Z6740,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4066 u15 15) u79 79),(R Z7720 u104 104),(R u68 Z377 68)⟩,⟨Z1311,(R (R Z4960 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2212,Z5823,Z2212,Z2212⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6945 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4266 u102 102),(R (R Z7852 u64 64) u116 116),(R u78 Z632 78)⟩,⟨Z1450,(R (R Z5049 u15 15) u79 79),Z1450,Z1450⟩,⟨Z2401,Z6202,Z2401,Z2401⟩,⟨Z3261,(R Z7136 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u87 Z948 87),(R Z4488 u102 102),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u65 Z1689 65),Z5399,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,(R Z6486 u116 116),Z2605,Z2605⟩,⟨Z3496,(R Z7405 u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,Z7441,(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),Z4529,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1777,Z5492,Z1777,Z1777⟩,⟨Z2679,(R Z6546 u104 104),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z181 1),Z3795,(R Z7604 u64 64),(R u1 Z181 1)⟩,⟨(R u87 Z1178 87),Z4694,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2026 u104 104),(R Z5713 u106 106),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2859,Z6820,Z2859,Z2859⟩⟩,⟨⟨Z464,(R (R Z4108 u15 15) u79 79),(R (R Z7757 u104 104) u116 116),Z464⟩,⟨Z1341,(R (R (R Z4995 u15 15) u79 79) u102 102),Z1341,Z1341⟩,⟨Z2237,Z5974,Z2237,Z2237⟩,⟨(R u124 Z3085 124),(R Z7024 u104 104),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4312,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1507,(R Z5137 u102 102),Z1507,Z1507⟩,⟨Z2439,Z6309,Z2439,Z2439⟩,⟨Z3341,(R Z7200 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R Z7466 u116 116),Z35⟩,⟨(R u117 Z1069 117),(R Z4568 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1817,(R Z5544 u106 106),Z1817,Z1817⟩,⟨(R u117 Z2738 117),Z6602,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z251,Z3839,Z7649,Z251⟩,⟨Z1224,(R (R Z4912 u15 15) u79 79),Z1224,Z1224⟩,⟨Z2056,(R Z5755 u106 106),Z2056,Z2056⟩,⟨(R u57 Z2920 57),Z6860,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4144 u102 102),(R Z7790 u64 64),(R u4 Z548 4)⟩,⟨Z1376,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1376,Z1376⟩,⟨(R u124 Z2287 124),(R Z6078 u104 104),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7071,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z859,Z4362,Z859,Z859⟩,⟨(R Z1548 u96 96),Z5326,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u46 Z2465 46),Z6370,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3386,(R Z7251 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3696,Z7502,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1108,Z4608,Z1108,Z1108⟩,⟨(R u53 Z1874 53),(R Z5655 u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),(R Z6682 u116 116),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3884,(R Z7681 u64 64),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R (R Z4946 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2148 46),Z5789,(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u121 Z2943 121),Z6904,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4170,(R Z7820 u104 104),(R u68 Z587 68)⟩,⟨(R u32 Z1399 32),(R (R Z5034 u15 15) u79 79),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u46 Z2351 46),Z6150,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3235 u64 64),Z7115,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z911,Z4406,Z911,Z911⟩,⟨(R u32 Z1614 32),(R Z5378 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6446 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3445,Z7340,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3753,(R Z7545 u64 64),(R u68 Z162 68)⟩,⟨Z1127,Z4660,Z1127,Z1127⟩,⟨(R u46 Z1939 46),(R Z5683 u102 102),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2807 53),(R Z6758 u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4078 u15 15) u79 79),Z7733,(R u1 Z392 1)⟩,⟨Z1316,(R (R Z4965 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2217,Z5834,Z2217,Z2217⟩,⟨(R u57 Z3010 57),Z6979,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z644,(R Z4273 u106 106),Z644,Z644⟩,⟨Z1472,(R (R Z5056 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2406,Z6222,Z2406,Z2406⟩,⟨Z3293,(R Z7146 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u87 Z961 87),(R Z4492 u102 102),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u65 Z1700 65),Z5411,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,(R Z6492 u64 64),Z2611,Z2611⟩,⟨Z3505,Z7414,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,Z7424,(R u1 Z5 1)⟩,⟨(R u4 Z978 4),(R Z4500 u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1734,Z5430,Z1734,Z1734⟩,⟨Z2658,(R Z6510 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z167 68),Z3775,Z7567,(R u68 Z167 68)⟩,⟨(R u87 Z1161 87),Z4674,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1984,(R Z5689 u102 102),Z1984,Z1984⟩,⟨(R u53 Z2820 53),Z6784,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4088 u15 15) u79 79),(R Z7739 u116 116),(R u65 Z422 65)⟩,⟨Z1326,(R (R Z4971 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2223,Z5855,Z2223,Z2223⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6992,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z681 78),Z4286,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1487,(R Z5090 u102 102),Z1487,Z1487⟩,⟨Z2415,Z6250,Z2415,Z2415⟩,⟨(R u124 Z3302 124),(R (R Z7161 u104 104) u116 116),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3593,Z7448,(R u65 Z24 65)⟩,⟨(R u53 Z1030 53),Z4540,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1790,Z5508,Z1790,Z1790⟩,⟨(R u53 Z2721 53),(R Z6562 u116 116),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3803,(R Z7631 u64 64),(R u65 Z206 65)⟩,⟨(R u32 Z1193 32),Z4714,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2033,Z5724,Z2033,Z2033⟩,⟨Z2894,(R Z6827 u116 116),Z2894,Z2894⟩⟩,⟨⟨Z493,(R (R Z4118 u15 15) u79 79),(R Z7766 u116 116),Z493⟩,⟨Z1358,(R (R (R Z5001 u15 15) u79 79) u102 102),Z1358,Z1358⟩,⟨Z2242,Z5998,Z2242,Z2242⟩,⟨(R u124 Z3097 124),(R Z7030 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u32 Z778 32),Z4326,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1518,(R Z5156 u106 106),Z1518,Z1518⟩,⟨(R Z2450 u79 79),Z6322,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3357,Z7227,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3644,(R Z7474 u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1090,(R Z4585 u106 106),Z1090,Z1090⟩,⟨(R u4 Z1828 4),Z5551,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),(R Z6626 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3868,(R Z7659 u64 64),(R u78 Z268 78)⟩,⟨(R u57 Z1245 57),(R (R Z4917 u15 15) u79 79),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2121 121),(R Z5761 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2930 121),(R Z6882 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4153,Z7800,(R u4 Z560 4)⟩,⟨Z1384,(R (R Z5021 u15 15) u79 79),Z1384,Z1384⟩,⟨Z2332,Z6110,Z2332,Z2332⟩,⟨(R Z3180 u64 64),(R Z7080 u116 116),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z887,(R Z4374 u102 102),Z887,Z887⟩,⟨Z1566,(R Z5352 u102 102),Z1566,Z1566⟩,⟨Z2487,(R Z6398 u64 64),Z2487,Z2487⟩,⟨Z3417,(R Z7264 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3725,(R Z7511 u64 64),(R u4 Z149 4)⟩,⟨Z1116,Z4626,Z1116,Z1116⟩,⟨(R u117 Z1909 117),(R (R Z5664 u102 102) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2761 53),(R Z6730 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3914,(R Z7696 u64 64),(R u4 Z352 4)⟩,⟨Z1296,(R (R Z4952 u15 15) u79 79),Z1296,Z1296⟩,⟨Z2189,Z5801,Z2189,Z2189⟩,⟨(R u57 Z2952 57),(R Z6916 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z618,Z4184,(R (R Z7832 u64 64) u116 116),Z618⟩,⟨(R u124 Z1424 124),(R (R Z5040 u15 15) u79 79),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u46 Z2360 46),Z6178,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3246,(R Z7126 u116 116),Z3246,Z3246⟩⟩,⟨⟨Z917,(R (R Z4473 u102 102) u106 106),Z917,Z917⟩,⟨(R (R u32 Z1628 32) u64 64),Z5384,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6458,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3472,(R Z7369 u64 64),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3563,Z7429,(R u1 Z10 1)⟩,⟨(R u4 Z986 4),(R Z4510 u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1741,Z5462,Z1741,Z1741⟩,⟨(R Z2663 u116 116),Z6533,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u68 Z171 68),Z3782,Z7578,(R u68 Z171 68)⟩,⟨(R u87 Z1165 87),Z4686,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2014,(R Z5694 u102 102),Z2014,Z2014⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6791 u116 116),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4094 u15 15) u79 79),Z7745,(R u65 Z430 65)⟩,⟨Z1331,(R (R Z4975 u15 15) u79 79),Z1331,Z1331⟩,⟨Z2228,Z5868,Z2228,Z2228⟩,⟨(R u121 Z3036 121),(R Z7008 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4292,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1498,Z5114,Z1498,Z1498⟩,⟨Z2428,Z6262,Z2428,Z2428⟩,⟨Z3319,(R Z7171 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,Z7454,(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),Z4552,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1803,(R Z5526 u102 102),Z1803,Z1803⟩,⟨(R u53 Z2726 53),(R Z6568 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3827,Z7640,(R u65 Z214 65)⟩,⟨(R u32 Z1202 32),Z4732,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2044,Z5732,Z2044,Z2044⟩,⟨(R (R Z2908 u104 104) u116 116),Z6843,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z535,Z4130,(R Z7775 u64 64),Z535⟩,⟨Z1368,(R (R Z5005 u15 15) u79 79),Z1368,Z1368⟩,⟨(R Z2267 u60 60),Z6018,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R Z3102 u116 116) 124),Z7038,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4338,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u78 Z1534 78),Z5176,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2454,(R Z6342 u116 116),Z2454,Z2454⟩,⟨Z3375,(R Z7237 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3651,Z7480,Z88⟩,⟨Z1100,Z4589,Z1100,Z1100⟩,⟨(R u4 Z1836 4),Z5565,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),(R Z6646 u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u87 Z317 87),Z3876,(R Z7666 u64 64),(R u87 Z317 87)⟩,⟨(R u121 Z1265 121),(R (R Z4938 u15 15) u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),(R Z5770 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2934 121),Z6888,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4158,(R (R Z7806 u104 104) u116 116),(R u4 Z566 4)⟩,⟨Z1390,(R (R Z5025 u15 15) u79 79),Z1390,Z1390⟩,⟨(R Z2342 u110 110),Z6126,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3207 u110 110),Z7087,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z894,(R Z4384 u106 106),Z894,Z894⟩,⟨(R u87 Z1597 87),(R Z5357 u102 102),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6410,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3424,(R Z7280 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3732,Z7522,(R u4 Z154 4)⟩,⟨Z1120,Z4634,Z1120,Z1120⟩,⟨(R u117 Z1917 117),(R (R Z5668 u102 102) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2781 117),Z6736,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4052 u15 15) u79 79),(R Z7706 u104 104),(R u68 Z366 68)⟩,⟨Z1305,(R (R Z4957 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2200,Z5819,Z2200,Z2200⟩,⟨(R u57 Z2956 57),(R Z6940 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4256,(R (R Z7841 u64 64) u104 104),(R (R Z622 u14 14) u15 15)⟩,⟨(R u124 Z1436 124),(R (R Z5045 u15 15) u79 79),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u46 (R Z2371 u14 14) 46),Z6193,(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩,⟨Z3258,(R Z7131 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R Z940 u23 23),(R Z4481 u102 102),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5395,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2582,(R Z6470 u104 104),Z2582,Z2582⟩,⟨Z3491,Z7399,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3575,Z7434,(R u1 Z14 1)⟩,⟨(R u68 Z999 68),Z4522,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5481,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2672,Z6538,Z2672,Z2672⟩⟩,⟨⟨Z175,Z3789,(R Z7595 u116 116),Z175⟩,⟨(R u87 Z1175 87),Z4690,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2022,(R Z5703 u102 102),Z2022,Z2022⟩,⟨(R u117 Z2846 117),(R Z6805 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z456,(R (R Z4101 u15 15) u79 79),Z7751,Z456⟩,⟨Z1338,(R (R (R (R Z4992 u15 15) u79 79) u102 102) u106 106),Z1338,Z1338⟩,⟨Z2234,Z5962,Z2234,Z2234⟩,⟨(R u121 Z3040 121),(R Z7014 u116 116),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4308,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1502 32),(R Z5133 u102 102),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2433,Z6298,Z2433,Z2433⟩,⟨Z3331,Z7193,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7459 u116 116),(R u65 Z32 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4564 u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1814,Z5535,Z1814,Z1814⟩,⟨(R u53 Z2735 53),(R Z6594 u116 116),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,Z3833,Z7644,Z228⟩,⟨(R u87 Z1212 87),(R (R (R Z4909 u15 15) u79 79) u102 102),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2052,Z5746,Z2052,Z2052⟩,⟨(R u57 Z2914 57),(R Z6850 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4136,(R (R Z7786 u64 64) u104 104),(R Z544 u79 79)⟩,⟨Z1373,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1373,Z1373⟩,⟨(R u124 Z2276 124),Z6050,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7050,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4346,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1544,Z5189,Z1544,Z1544⟩,⟨Z2459,Z6358,Z2459,Z2459⟩,⟨Z3382,(R Z7247 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3690,(R (R Z7488 u64 64) u116 116),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1104,Z4600,Z1104,Z1104⟩,⟨(R u68 Z1853 68),Z5576,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,(R (R Z6666 u104 104) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z335 4),Z3881,(R Z7675 u104 104),(R u4 Z335 4)⟩,⟨(R u121 Z1274 121),(R (R Z4943 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2143 46),(R Z5782 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2939 121),Z6898,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4164,(R Z7816 u64 64),(R u68 Z581 68)⟩,⟨Z1394,(R (R Z5030 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2347,Z6134,Z2347,Z2347⟩,⟨(R Z3232 u64 64),Z7108,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z903,Z4397,Z903,Z903⟩,⟨(R u32 Z1609 32),Z5369,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6426 u104 104),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3430,Z7298,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3743,(R Z7530 u64 64),(R u4 Z158 4)⟩,⟨Z1124,Z4650,Z1124,Z1124⟩,⟨(R u46 Z1935 46),(R Z5680 u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2788 117),(R Z6742 u104 104),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4068 u15 15) u79 79),(R (R Z7721 u104 104) u116 116),(R Z384 u104 104)⟩,⟨Z1313,(R (R Z4961 u15 15) u79 79),Z1313,Z1313⟩,⟨Z2213,Z5824,Z2213,Z2213⟩,⟨(R u121 Z2977 121),(R Z6958 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4267 u102 102),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1469,(R (R Z5050 u15 15) u79 79),Z1469,Z1469⟩,⟨Z2402,Z6206,Z2402,Z2402⟩,⟨Z3263,Z7137,Z3263,Z3263⟩⟩,⟨⟨(R u87 Z950 87),(R Z4489 u102 102),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u65 Z1692 65),Z5402,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u116 116),(R Z6489 u64 64),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3498,Z7408,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3586,(R Z7442 u116 116),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),Z4530,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1782,Z5493,Z1782,Z1782⟩,⟨Z2689,Z6549,Z2689,Z2689⟩⟩,⟨⟨(R u1 Z182 1),Z3797,(R Z7611 u64 64),(R u1 Z182 1)⟩,⟨(R u87 Z1179 87),Z4702,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2027 u104 104),(R Z5716 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2878,Z6821,Z2878,Z2878⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4113 u15 15) u79 79),(R (R Z7758 u64 64) u104 104),(R Z466 u14 14)⟩,⟨Z1346,(R (R (R Z4996 u15 15) u79 79) u102 102),Z1346,Z1346⟩,⟨Z2238,Z5978,Z2238,Z2238⟩,⟨(R u124 Z3088 124),(R (R Z7025 u104 104) u116 116),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4314,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1509,Z5141,Z1509,Z1509⟩,⟨Z2441,Z6310,Z2441,Z2441⟩,⟨Z3351,(R Z7209 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3637,(R Z7468 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R Z4573 u106 106),Z1076,Z1076⟩,⟨Z1818,(R Z5545 u106 106),Z1818,Z1818⟩,⟨(R u117 Z2739 117),(R Z6606 u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3841,(R Z7650 u116 116),(R Z253 u14 14)⟩,⟨(R Z1234 u96 96),(R (R Z4913 u15 15) u79 79),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2083,(R Z5756 u106 106),Z2083,Z2083⟩,⟨(R u57 Z2922 57),(R Z6862 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4146,(R Z7794 u116 116),(R u4 Z551 4)⟩,⟨Z1377,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1377,Z1377⟩,⟨(R Z2290 u106 106),Z6090,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7073,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z864,Z4364,Z864,Z864⟩,⟨Z1553,Z5332,Z1553,Z1553⟩,⟨(R u46 Z2467 46),Z6374,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3390,Z7252,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3710,Z7503,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1110,Z4614,Z1110,Z1110⟩,⟨(R u53 Z1879 53),(R Z5656 u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2757 53),(R Z6702 u116 116),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3886,(R Z7686 u64 64),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R (R Z4947 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2149 46),Z5792,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2944 121),Z6905,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4173,(R (R Z7821 u104 104) u116 116),(R u68 Z589 68)⟩,⟨(R u32 Z1400 32),(R (R Z5035 u15 15) u79 79),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u46 Z2353 46),Z6158,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3237,(R Z7117 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z913,Z4414,Z913,Z913⟩,⟨(R u32 Z1617 32),(R Z5380 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6450,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3446,(R Z7342 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3754,(R Z7554 u104 104),(R u68 Z163 68)⟩,⟨Z1128,Z4666,Z1128,Z1128⟩,⟨(R u46 Z1942 46),(R Z5685 u102 102),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2808 53),Z6779,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4080 u15 15) u79 79),Z7734,(R u1 Z398 1)⟩,⟨Z1317,(R (R (R Z4967 u15 15) u79 79) u102 102),Z1317,Z1317⟩,⟨Z2219,Z5839,Z2219,Z2219⟩,⟨(R u57 Z3011 57),(R Z6980 u116 116),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z645,(R Z4276 u106 106),Z645,Z645⟩,⟨Z1474,Z5074,Z1474,Z1474⟩,⟨Z2407,(R Z6226 u116 116),Z2407,Z2407⟩,⟨(R u124 Z3295 124),(R Z7150 u116 116),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z967,(R Z4494 u102 102),Z967,Z967⟩,⟨(R u65 Z1703 65),Z5414,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z6493,Z2623,Z2623⟩,⟨Z3506,(R Z7417 u104 104),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3533,Z7425,(R u1 Z7 1)⟩,⟨(R u4 Z980 4),(R Z4506 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1735,(R Z5446 u102 102),Z1735,Z1735⟩,⟨Z2659,Z6522,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z168 68),Z3776,Z7568,(R u68 Z168 68)⟩,⟨(R u87 Z1162 87),Z4677,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1986,(R Z5691 u102 102),Z1986,Z1986⟩,⟨(R u117 Z2833 117),Z6785,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4090 u15 15) u79 79),(R Z7740 u64 64),(R u65 Z424 65)⟩,⟨Z1328,(R (R Z4972 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2224,Z5856,Z2224,Z2224⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6996,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z683 78),Z4289,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1495,Z5101,Z1495,Z1495⟩,⟨Z2418,Z6253,Z2418,Z2418⟩,⟨(R u124 Z3307 124),(R (R Z7162 u64 64) u104 104),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3594,Z7450,(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),Z4546,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1793,(R Z5521 u102 102),Z1793,Z1793⟩,⟨(R u53 Z2722 53),(R Z6565 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3806,Z7633,(R u65 Z207 65)⟩,⟨(R u32 Z1196 32),Z4718,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2036,Z5725,Z2036,Z2036⟩,⟨Z2900,(R Z6828 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4119 u15 15) u79 79),(R Z7767 u64 64),(R Z514 u15 15)⟩,⟨Z1363,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1363,Z1363⟩,⟨Z2243,Z6002,Z2243,Z2243⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z7034 u116 116),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4329 u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1531,Z5165,Z1531,Z1531⟩,⟨(R Z2451 u79 79),(R Z6326 u104 104),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3359,Z7228,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3645,(R Z7476 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1093,(R Z4586 u106 106),Z1093,Z1093⟩,⟨(R u4 Z1831 4),Z5559,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),(R Z6630 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z277 u102 102),Z3873,(R Z7661 u104 104),(R Z277 u102 102)⟩,⟨(R u57 Z1248 57),(R (R Z4919 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R Z5764 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2931 121),(R (R Z6883 u64 64) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4154,(R Z7801 u116 116),(R u4 Z561 4)⟩,⟨Z1387,(R (R Z5022 u15 15) u79 79),Z1387,Z1387⟩,⟨Z2334,Z6114,Z2334,Z2334⟩,⟨Z3199,Z7083,Z3199,Z3199⟩⟩,⟨⟨Z888,(R Z4376 u102 102),Z888,Z888⟩,⟨(R u87 Z1590 87),(R (R Z5353 u102 102) u106 106),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2490,Z6402,Z2490,Z2490⟩,⟨Z3418,(R Z7266 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3726,Z7514,(R u4 Z150 4)⟩,⟨Z1117,Z4628,Z1117,Z1117⟩,⟨(R u117 Z1911 117),(R (R Z5665 u102 102) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2762 53),Z6731,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3926 u102 102),(R Z7699 u104 104),(R u4 Z353 4)⟩,⟨Z1299,(R (R (R Z4954 u15 15) u79 79) u102 102),Z1299,Z1299⟩,⟨Z2194,Z5806,Z2194,Z2194⟩,⟨(R u57 Z2953 57),(R Z6931 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z619,Z4185,(R Z7834 u104 104),Z619⟩,⟨(R u124 Z1429 124),(R (R Z5041 u15 15) u79 79),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u46 Z2362 46),Z6182,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3247,Z7128,Z3247,Z3247⟩⟩,⟨⟨Z926,(R (R Z4475 u102 102) u106 106),Z926,Z926⟩,⟨(R (R u32 Z1629 32) u64 64),Z5390,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2560,Z6460,Z2560,Z2560⟩,⟨Z3475,(R (R Z7386 u104 104) u116 116),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,Z7431,(R u1 Z11 1)⟩,⟨(R u4 Z987 4),(R Z4516 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5464 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2665,Z6534,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z172 68),Z3783,(R Z7582 u104 104),(R u68 Z172 68)⟩,⟨(R u87 Z1166 87),Z4687,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2016,(R Z5696 u102 102),Z2016,Z2016⟩,⟨(R u117 Z2843 117),Z6797,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4095 u15 15) u79 79),(R Z7746 u116 116),(R u65 Z431 65)⟩,⟨Z1335,(R (R Z4977 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2230,Z5914,Z2230,Z2230⟩,⟨(R u121 Z3037 121),Z7009,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4296,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1499,(R (R Z5128 u102 102) u106 106),Z1499,Z1499⟩,⟨Z2429,(R Z6270 u104 104),Z2429,Z2429⟩,⟨Z3321,(R (R Z7172 u64 64) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R Z7455 u104 104),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),(R Z4556 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1805,(R Z5528 u102 102),Z1805,Z1805⟩,⟨(R u53 Z2728 53),Z6570,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3829,(R Z7641 u116 116),(R u65 Z218 65)⟩,⟨(R Z1205 u23 23),(R (R Z4905 u15 15) u79 79),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2045,Z5736,Z2045,Z2045⟩,⟨(R Z2909 u104 104),Z6845,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z540 u79 79),Z4132,(R Z7781 u64 64),(R Z540 u79 79)⟩,⟨Z1369,(R (R Z5008 u15 15) u79 79),Z1369,Z1369⟩,⟨(R Z2268 u60 60),(R Z6022 u116 116),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R Z3103 u116 116) 124),Z7042,(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨Z811,Z4342,Z811,Z811⟩,⟨Z1535,Z5177,Z1535,Z1535⟩,⟨(R u46 Z2455 46),(R Z6346 u64 64),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3376,Z7238,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3677,(R Z7481 u116 116),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,Z4590,Z1101,Z1101⟩,⟨(R u4 Z1837 4),Z5566,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),(R Z6650 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u87 Z323 87),Z3877,(R Z7667 u104 104),(R u87 Z323 87)⟩,⟨(R u121 Z1268 121),(R (R (R Z4940 u15 15) u79 79) u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u106 106),(R Z5772 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2936 121),Z6889,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4160,(R (R Z7807 u64 64) u104 104),(R u68 Z574 68)⟩,⟨Z1391,(R (R Z5027 u15 15) u79 79),Z1391,Z1391⟩,⟨(R Z2344 u110 110),Z6129,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3208 u110 110),(R Z7089 u104 104),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z895,Z4386,Z895,Z895⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5359 u102 102),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2503 u110 110),Z6414,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3425,(R (R Z7282 u64 64) u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3733,(R Z7525 u104 104),(R u4 Z155 4)⟩,⟨Z1121,Z4636,Z1121,Z1121⟩,⟨(R Z1919 u102 102),(R (R Z5670 u102 102) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2783 117),Z6737,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4062 u15 15) u79 79),(R Z7710 u116 116),(R u68 Z371 68)⟩,⟨Z1309,(R (R Z4958 u15 15) u79 79),Z1309,Z1309⟩,⟨Z2207,Z5821,Z2207,Z2207⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6943,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4257,(R (R (R Z7842 u64 64) u104 104) u116 116),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1441 u96 96),(R (R Z5046 u15 15) u79 79),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u46 (R Z2372 u14 14) 46),Z6194,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨Z3259,Z7132,Z3259,Z3259⟩⟩,⟨⟨Z941,(R Z4483 u102 102),Z941,Z941⟩,⟨Z1659,Z5396,Z1659,Z1659⟩,⟨Z2583,Z6474,Z2583,Z2583⟩,⟨Z3493,Z7401,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3581,Z7435,(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),Z4524,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5486,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2673,Z6541,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z176 1),Z3793,(R Z7596 u64 64),(R u1 Z176 1)⟩,⟨(R u87 Z1176 87),Z4691,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2024 u104 104),(R Z5704 u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6806,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4103 u15 15) u79 79),(R Z7753 u64 64),(R Z461 u14 14)⟩,⟨Z1339,(R (R (R Z4993 u15 15) u79 79) u102 102),Z1339,Z1339⟩,⟨Z2235,Z5966,Z2235,Z2235⟩,⟨(R u121 Z3041 121),(R Z7015 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4310,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1504 32),(R Z5134 u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2435,Z6302,Z2435,Z2435⟩,⟨Z3337,(R Z7196 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,(R Z7460 u64 64),(R u65 Z33 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4565 u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1815,Z5538,Z1815,Z1815⟩,⟨(R u53 Z2736 53),(R Z6598 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3835,(R Z7646 u104 104),(R Z249 u14 14)⟩,⟨(R u87 Z1215 87),(R (R Z4910 u15 15) u79 79),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2053,Z5749,Z2053,Z2053⟩,⟨(R u57 Z2916 57),(R Z6855 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4141 u102 102),Z7788,(R Z545 u79 79)⟩,⟨Z1374,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1374,Z1374⟩,⟨(R u124 Z2278 124),Z6061,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7056,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4350,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1545 78),Z5192,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2461,Z6361,Z2461,Z2461⟩,⟨Z3384,Z7248,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,Z7496,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1105,Z4605,Z1105,Z1105⟩,⟨(R u68 Z1859 68),Z5583,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),(R (R Z6670 u64 64) u104 104),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3882,(R (R Z7676 u104 104) u116 116),(R u4 Z339 4)⟩,⟨(R u121 Z1276 121),(R (R Z4944 u15 15) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2145,(R Z5785 u106 106),Z2145,Z2145⟩,⟨(R u121 Z2940 121),(R Z6900 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4165,(R (R Z7817 u64 64) u116 116),(R u68 Z583 68)⟩,⟨(R u32 Z1395 32),(R (R Z5031 u15 15) u79 79),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u46 Z2349 46),Z6138,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R Z3233 u64 64),Z7109,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z905,Z4398,Z905,Z905⟩,⟨(R u32 Z1611 32),(R Z5373 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6430,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3441,(R Z7301 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3749,(R Z7538 u64 64),(R u68 Z160 68)⟩,⟨Z1125,Z4652,Z1125,Z1125⟩,⟨Z1936,(R Z5681 u102 102),Z1936,Z1936⟩,⟨(R Z2805 u102 102),Z6749,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z387,(R (R (R Z4074 u15 15) u79 79) u102 102),(R (R Z7722 u64 64) u104 104),Z387⟩,⟨Z1314,(R (R Z4962 u15 15) u79 79),Z1314,Z1314⟩,⟨Z2215,Z5827,Z2215,Z2215⟩,⟨(R u121 Z2979 121),(R Z6970 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4268 u102 102),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1470,(R (R Z5052 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2403,(R Z6210 u104 104),Z2403,Z2403⟩,⟨(R u124 Z3291 124),Z7140,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u87 Z954 87),(R Z4490 u102 102),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u65 Z1694 65),Z5406,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2608 u116 116),(R Z6490 u64 64),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3500,(R Z7409 u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3587,(R Z7443 u64 64),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),Z4532,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1787,Z5498,Z1787,Z1787⟩,⟨(R Z2690 u60 60),Z6550,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u1 Z186 1),Z3799,(R Z7617 u64 64),(R u1 Z186 1)⟩,⟨(R u87 Z1180 87),Z4704,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2028 u104 104),Z5717,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2880 u64 64),Z6822,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4114 u15 15) u79 79),Z7760,(R u78 Z472 78)⟩,⟨Z1347,(R (R (R Z4997 u15 15) u79 79) u102 102),Z1347,Z1347⟩,⟨Z2239,Z5982,Z2239,Z2239⟩,⟨(R u124 Z3090 124),(R (R Z7026 u64 64) u104 104),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4321 u102 102),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1511 32),(R Z5150 u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2444,Z6314,Z2444,Z2444⟩,⟨Z3352,Z7217,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3639,Z7469,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1084,(R Z4576 u106 106),Z1084,Z1084⟩,⟨(R u4 Z1822 4),(R Z5547 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),Z6610,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3854,(R Z7651 u64 64),(R Z254 u14 14)⟩,⟨Z1235,(R (R Z4914 u15 15) u79 79),Z1235,Z1235⟩,⟨(R u57 Z2086 57),(R Z5757 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2927 57),(R Z6871 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4148,(R Z7795 u64 64),(R u4 Z554 4)⟩,⟨Z1378,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1378,Z1378⟩,⟨Z2295,(R Z6094 u116 116),Z2295,Z2295⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7076 u104 104),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z879,Z4366,Z879,Z879⟩,⟨(R u32 Z1554 32),Z5334,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 Z2469 46),(R Z6378 u104 104),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3412,Z7254,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3713,Z7504,(R u4 Z145 4)⟩,⟨Z1113,Z4622,Z1113,Z1113⟩,⟨(R u53 Z1883 53),(R Z5657 u102 102),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2758 53),(R (R Z6710 u64 64) u116 116),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3898 u15 15) u79 79),(R (R Z7687 u64 64) u116 116),(R u4 Z346 4)⟩,⟨Z1282,(R (R Z4948 u15 15) u79 79),Z1282,Z1282⟩,⟨Z2151,Z5795,Z2151,Z2151⟩,⟨(R u121 Z2945 121),Z6910,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4174,(R (R Z7822 u64 64) u104 104),(R u68 Z590 68)⟩,⟨(R Z1418 u60 60),(R (R Z5036 u15 15) u79 79),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u46 Z2354 46),(R Z6162 u116 116),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3243,Z7118,Z3243,Z3243⟩⟩,⟨⟨Z914,Z4416,Z914,Z914⟩,⟨(R u32 Z1618 32),(R Z5381 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6453,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3469,(R Z7347 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3756,(R (R Z7555 u104 104) u116 116),(R u68 Z164 68)⟩,⟨(R u87 Z1157 87),Z4668,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1947,(R Z5686 u102 102),Z1947,Z1947⟩,⟨(R u53 Z2809 53),Z6780,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z7735 u104 104),(R u65 Z415 65)⟩,⟨Z1319,(R (R Z4968 u15 15) u79 79),Z1319,Z1319⟩,⟨Z2220,Z5842,Z2220,Z2220⟩,⟨(R u57 Z3012 57),(R Z6981 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4280,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1476,(R Z5076 u102 102),Z1476,Z1476⟩,⟨Z2409,(R Z6230 u64 64),Z2409,Z2409⟩,⟨(R u124 Z3296 124),(R Z7151 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z970,(R Z4496 u102 102),Z970,Z970⟩,⟨Z1706,Z5417,Z1706,Z1706⟩,⟨Z2634,Z6494,Z2634,Z2634⟩,⟨Z3527,Z7418,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3534,Z7426,(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R Z4508 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1736,(R Z5450 u102 102),Z1736,Z1736⟩,⟨(R Z2660 u116 116),(R Z6526 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u68 Z169 68),Z3778,(R Z7576 u116 116),(R u68 Z169 68)⟩,⟨(R u87 Z1163 87),Z4678,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1995,(R Z5692 u102 102),Z1995,Z1995⟩,⟨(R u117 Z2834 117),(R Z6787 u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4092 u15 15) u79 79),(R Z7742 u104 104),(R u65 Z427 65)⟩,⟨Z1329,(R (R Z4973 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2225,Z5859,Z2225,Z2225⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7000 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z684 78),Z4290,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1496,(R Z5105 u106 106),Z1496,Z1496⟩,⟨(R Z2423 u15 15),Z6254,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R Z3314 u96 96),(R Z7165 u116 116),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3595,(R Z7452 u64 64),(R u65 Z26 65)⟩,⟨(R u53 Z1033 53),Z4548,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1794,(R Z5524 u102 102),Z1794,Z1794⟩,⟨(R u53 Z2723 53),(R Z6566 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3823,Z7634,(R u65 Z208 65)⟩,⟨(R u32 Z1197 32),Z4720,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2038,Z5728,Z2038,Z2038⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6833 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4120 u15 15) u79 79),(R (R Z7768 u64 64) u116 116),(R Z515 u15 15)⟩,⟨Z1364,(R (R Z5003 u15 15) u79 79),Z1364,Z1364⟩,⟨Z2264,(R Z6006 u104 104),Z2264,Z2264⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z7035 u64 64),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4332 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u78 Z1532 78),Z5171,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2452 u79 79),Z6330,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3372,Z7231,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3647,(R (R Z7477 u104 104) u116 116),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1097,(R Z4587 u106 106),Z1097,Z1097⟩,⟨(R u4 Z1833 4),Z5560,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z6634,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3874,Z7664,(R (R Z302 u15 15) u23 23)⟩,⟨(R u57 Z1253 57),(R (R Z4920 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2125 121),(R Z5766 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),Z6884,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4156,(R Z7802 u64 64),(R u4 Z563 4)⟩,⟨Z1388,(R (R Z5023 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2336,Z6118,Z2336,Z2336⟩,⟨(R Z3205 u110 110),Z7084,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z889,Z4380,Z889,Z889⟩,⟨Z1592,(R Z5355 u102 102),Z1592,Z1592⟩,⟨Z2499,Z6406,Z2499,Z2499⟩,⟨Z3420,Z7275,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3727,(R Z7516 u104 104),(R u4 Z152 4)⟩,⟨Z1118,Z4630,Z1118,Z1118⟩,⟨(R u117 Z1913 117),(R (R Z5666 u102 102) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2763 53),Z6733,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3934 u106 106),Z7702,(R u68 Z361 68)⟩,⟨Z1300,(R (R Z4955 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2196,Z5817,Z2196,Z2196⟩,⟨(R u57 Z2954 57),Z6934,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4186,(R (R Z7836 u64 64) u104 104),(R (R Z620 u14 14) u15 15)⟩,⟨(R u124 Z1430 124),(R (R Z5042 u15 15) u79 79),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u46 Z2365 46),Z6186,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3256,Z7129,Z3256,Z3256⟩⟩,⟨⟨Z932,(R (R Z4476 u102 102) u106 106),Z932,Z932⟩,⟨(R (R u32 Z1630 32) u64 64),Z5391,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2576,Z6462,Z2576,Z2576⟩,⟨Z3488,(R (R Z7387 u64 64) u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3568,(R Z7432 u116 116),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),Z4517,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1761 u102 102),(R Z5472 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2667,Z6536,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z173 68),Z3784,(R Z7586 u116 116),(R u68 Z173 68)⟩,⟨(R u87 Z1172 87),Z4688,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2018,(R Z5697 u102 102),Z2018,Z2018⟩,⟨(R u117 Z2844 117),(R Z6800 u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z436,(R (R Z4096 u15 15) u79 79),(R Z7747 u64 64),Z436⟩,⟨Z1336,(R (R Z4978 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2232,Z5954,Z2232,Z2232⟩,⟨(R u121 Z3038 121),(R Z7010 u104 104),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4298,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1500,(R Z5130 u102 102),Z1500,Z1500⟩,⟨Z2430,(R Z6286 u116 116),Z2430,Z2430⟩,⟨Z3323,Z7190,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,Z7456,(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),(R Z4557 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1808,(R Z5530 u102 102),Z1808,Z1808⟩,⟨(R u53 Z2729 53),(R Z6578 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3830,(R Z7642 u64 64),(R u65 Z219 65)⟩,⟨(R u87 Z1209 87),(R (R Z4906 u15 15) u79 79),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2046,Z5737,Z2046,Z2046⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z6846 u116 116),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R Z541 u79 79),Z4133,(R Z7782 u104 104),(R Z541 u79 79)⟩,⟨Z1370,(R (R Z5010 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2273,(R Z6026 u64 64),Z2273,Z2273⟩,⟨(R u124 (R Z3104 u116 116) 124),Z7043,(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4344,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1536 78),Z5182,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u46 Z2456 46),Z6350,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3378,(R Z7242 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3684,(R Z7482 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1102,Z4594,Z1102,Z1102⟩,⟨(R u4 Z1838 4),Z5568,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),(R Z6654 u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3879,Z7670,(R Z329 u79 79)⟩,⟨(R u121 Z1270 121),(R (R Z4941 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2137 46),(R Z5773 u106 106),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2937 121),Z6890,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4161,(R Z7810 u116 116),(R u68 Z577 68)⟩,⟨Z1392,(R (R Z5028 u15 15) u79 79),Z1392,Z1392⟩,⟨(R Z2345 u110 110),Z6130,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3209 u110 110),(R Z7093 u116 116),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z897,Z4390,Z897,Z897⟩,⟨(R u32 Z1607 32),(R Z5362 u102 102),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6418,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3427,(R Z7291 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3735,Z7526,(R u4 Z156 4)⟩,⟨Z1122,Z4642,Z1122,Z1122⟩,⟨Z1925,(R (R Z5671 u102 102) u106 106),Z1925,Z1925⟩,⟨(R u117 Z2784 117),Z6738,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4064 u15 15) u79 79),(R Z7712 u104 104),(R u68 Z372 68)⟩,⟨Z1310,(R (R Z4959 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2210,Z5822,Z2210,Z2210⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6944 u116 116),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4265 u102 102),(R (R Z7848 u64 64) u116 116),(R u78 Z631 78)⟩,⟨Z1447,(R (R Z5047 u15 15) u79 79),Z1447,Z1447⟩,⟨(R u46 (R Z2374 u14 14) 46),Z6198,(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩,⟨Z3260,(R Z7135 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R Z942 u23 23),(R Z4487 u102 102),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u1 Z1663 1),Z5397,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z6482,Z2585,Z2585⟩,⟨Z3495,Z7402,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3583,(R Z7438 u104 104),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),Z4528,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1765,Z5487,Z1765,Z1765⟩,⟨Z2678,(R Z6545 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z180 1),Z3794,(R Z7599 u104 104),(R u1 Z180 1)⟩,⟨(R u87 Z1177 87),Z4692,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2025 u104 104),(R Z5707 u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6819,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4104 u15 15) u79 79),(R Z7754 u104 104),(R Z462 u14 14)⟩,⟨Z1340,(R (R (R Z4994 u15 15) u79 79) u102 102),Z1340,Z1340⟩,⟨Z2236,Z5970,Z2236,Z2236⟩,⟨(R u124 Z3084 124),(R Z7021 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4311,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1505,(R Z5136 u102 102),Z1505,Z1505⟩,⟨Z2438,Z6306,Z2438,Z2438⟩,⟨Z3339,Z7197,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R Z7462 u104 104),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R Z4567 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1816,(R Z5542 u106 106),Z1816,Z1816⟩,⟨(R u117 Z2737 117),(R Z6600 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3837,Z7647,(R Z250 u14 14)⟩,⟨(R u87 Z1218 87),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2055,(R Z5754 u106 106),Z2055,Z2055⟩,⟨(R u57 Z2918 57),(R Z6857 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z546,(R Z4142 u102 102),(R Z7789 u116 116),Z546⟩,⟨Z1375,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1375,Z1375⟩,⟨(R u124 Z2285 124),Z6070,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7070,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4354,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u78 Z1546 78),(R Z5317 u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2463,Z6362,Z2463,Z2463⟩,⟨Z3385,Z7250,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3692,Z7501,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1107,Z4606,Z1107,Z1107⟩,⟨(R (R Z1865 u104 104) u116 116),Z5586,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u53 Z2755 53),Z6678,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3883,(R (R Z7677 u64 64) u104 104),(R u4 Z340 4)⟩,⟨(R u121 Z1277 121),(R (R Z4945 u15 15) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2147 46),(R Z5788 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2942 121),Z6902,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4166,(R Z7818 u104 104),(R u68 Z586 68)⟩,⟨Z1396,(R (R Z5032 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u46 Z2350 46),(R Z6146 u104 104),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3234 u64 64),(R Z7112 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z908,Z4405,Z908,Z908⟩,⟨(R u32 Z1612 32),(R Z5376 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6442 u116 116),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3443,(R Z7337 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3750,(R Z7540 u104 104),(R u68 Z161 68)⟩,⟨Z1126,Z4656,Z1126,Z1126⟩,⟨Z1937,(R Z5682 u102 102),Z1937,Z1937⟩,⟨Z2806,Z6754,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4076 u15 15) u79 79) u102 102),(R Z7730 u116 116),(R u1 Z389 1)⟩,⟨Z1315,(R (R Z4964 u15 15) u79 79),Z1315,Z1315⟩,⟨Z2216,Z5831,Z2216,Z2216⟩,⟨(R u121 Z2981 121),(R Z6976 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4272,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1471,(R (R Z5053 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2404,Z6214,Z2404,Z2404⟩,⟨Z3292,(R Z7144 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u87 Z956 87),(R Z4491 u102 102),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u65 Z1698 65),Z5407,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2610 u116 116),(R Z6491 u64 64),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3501,Z7412,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z7444,(R u65 Z22 65)⟩,⟨(R Z1018 u116 116),Z4536,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1788,Z5502,Z1788,Z1788⟩,⟨(R Z2691 u60 60),Z6557,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u1 Z187 1),Z3800,(R Z7620 u104 104),(R u1 Z187 1)⟩,⟨(R u87 Z1181 87),Z4708,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2029,Z5718,Z2029,Z2029⟩,⟨(R Z2881 u64 64),(R Z6823 u104 104),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4115 u15 15) u79 79),(R Z7761 u116 116),(R u78 Z478 78)⟩,⟨Z1349,(R (R (R Z4998 u15 15) u79 79) u102 102),Z1349,Z1349⟩,⟨Z2240,Z5986,Z2240,Z2240⟩,⟨(R u124 Z3091 124),Z7028,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z758,(R Z4322 u102 102),Z758,Z758⟩,⟨(R u32 Z1513 32),(R Z5153 u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2448,Z6316,Z2448,Z2448⟩,⟨Z3353,Z7220,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3641,(R Z7472 u116 116),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1087,(R Z4583 u106 106),Z1087,Z1087⟩,⟨(R u4 Z1825 4),(R Z5549 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),Z6618,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3861,(R Z7654 u104 104),(R u78 Z256 78)⟩,⟨(R u57 Z1239 57),(R (R Z4915 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),(R Z5759 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2928 57),(R (R Z6872 u104 104) u116 116),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4149 u106 106),(R (R Z7796 u64 64) u116 116),(R u4 Z555 4)⟩,⟨Z1379,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1379,Z1379⟩,⟨(R u46 Z2299 46),(R Z6098 u64 64),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7077,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z882,Z4368,Z882,Z882⟩,⟨(R u32 Z1557 32),Z5338,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2472,Z6382,Z2472,Z2472⟩,⟨Z3413,(R Z7256 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3719,Z7509,(R u4 Z146 4)⟩,⟨Z1114,Z4624,Z1114,Z1114⟩,⟨(R u53 Z1885 53),(R Z5662 u102 102),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),Z6716,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3902,Z7688,(R u4 Z347 4)⟩,⟨Z1288,(R (R Z4950 u15 15) u79 79),Z1288,Z1288⟩,⟨(R u46 Z2154 46),Z5796,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2946,(R Z6911 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z592 68),Z4182,Z7824,(R u68 Z592 68)⟩,⟨Z1422,(R (R Z5037 u15 15) u79 79),Z1422,Z1422⟩,⟨(R u46 Z2356 46),(R Z6166 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3244,Z7119,Z3244,Z3244⟩⟩,⟨⟨Z915,Z4420,Z915,Z915⟩,⟨(R u32 Z1620 32),Z5382,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6454,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3470,Z7353,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3757,(R (R Z7556 u64 64) u104 104),(R u68 Z165 68)⟩,⟨(R u87 Z1158 87),Z4669,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1977,(R Z5687 u102 102),Z1977,Z1977⟩,⟨(R u53 Z2817 53),Z6781,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4084 u15 15) u79 79) u106 106),Z7736,(R u65 Z418 65)⟩,⟨Z1320,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1320,Z1320⟩,⟨Z2221,Z5846,Z2221,Z2221⟩,⟨(R u57 Z3013 57),(R Z6986 u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4284,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1479,Z5086,Z1479,Z1479⟩,⟨Z2412,Z6234,Z2412,Z2412⟩,⟨Z3298,Z7155,Z3298,Z3298⟩⟩,⟨⟨(R u4 Z973 4),(R Z4497 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1712,(R Z5419 u102 102),Z1712,Z1712⟩,⟨Z2635,Z6498,Z2635,Z2635⟩,⟨Z3528,(R Z7421 u116 116),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34949 ok34949)
