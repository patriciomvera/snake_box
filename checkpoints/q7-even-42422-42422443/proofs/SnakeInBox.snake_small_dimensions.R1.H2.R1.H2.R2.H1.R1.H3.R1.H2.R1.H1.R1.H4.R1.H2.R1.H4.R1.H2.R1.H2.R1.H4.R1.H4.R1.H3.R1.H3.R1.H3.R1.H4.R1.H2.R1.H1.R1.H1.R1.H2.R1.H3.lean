import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s28859 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3391869) (lf 8191345269503022563398) (lf 155655)) (node (lf 7046766629) (lf 1035951066443415580) (lf 7046766629) (lf 7046766629)) (node (lf 53331750395977) (lf 1022431474018287628) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859787) (lf 7305577264003856629774) (lf 1859787) (lf 1859787))) (node (node (lf 13624270987) (lf 963865986695086126) (lf 13624270987) (lf 13624270987)) (node (lf 12550840499) (lf 95665967775790) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 124804904910874) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 693635709696950292) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546404981246148614) (lf 1035940073541779532) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064438813) (lf 1008918473160097846) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690034775) (lf 138001997414448) (lf 53332690034775) (lf 53332690034775)) (node (lf 1040479) (lf 8191183113528157863958) (lf 1040479) (lf 1040479))) (node (node (lf 2214780943) (lf 981879282806915100) (lf 2214780943) (lf 2214780943)) (node (lf 7047028805) (lf 9298276018015710412876) (lf 7047028805) (lf 7047028805)) (node (lf 843875) (lf 6051207673089068548108) (lf 843875) (lf 843875)) (node (lf 3522875) (lf 999887084515098656) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 102263507337244) (lf 1597603) (lf 1597603)) (node (lf 12550774955) (lf 7527082324569524437036) (lf 12550774955) (lf 12550774955)) (node (lf 1761491) (lf 1022408384407977998) (lf 1761491) (lf 1761491)) (node (lf 16980484325) (lf 6051225688587089690638) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301985295) (lf 963869285229969460) (lf 5301985295) (lf 5301985295)) (node (lf 103915996995749) (lf 95665967972398) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101272217) (lf 124805307564064) (lf 15101272217) (lf 15101272217)) (node (lf 2007221) (lf 6125057704176870785044) (lf 2007221) (lf 2007221))) (node (node (lf 5973155865) (lf 981902375571374166) (lf 5973155865) (lf 5973155865)) (node (lf 1135011022429913260) (lf 125352782102582) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825364418639) (lf 1022435875286089788) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244301) (lf 8560289131788860375062) (lf 3244301) (lf 3244301))) (node (node (lf 10551960966120767406094) (lf 98959670804508) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 6107553867) (lf 123153758814286) (lf 6107553867) (lf 6107553867)) (node (lf 8707908163813707907236) (lf 8191048000041778364428) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244369) (lf 8191327234213792120864) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 138547525812252) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 837764097147093036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832836757) (lf 1022408384810631188) (lf 14832836757) (lf 14832836757)) (node (lf 16040927441) (lf 7969714093854136991758) (lf 16040927441) (lf 16040927441))) (node (node (lf 5436088337) (lf 123154228576310) (lf 5436088337) (lf 5436088337)) (node (lf 31339772698647) (lf 1116991671687888948) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733373595) (lf 747687706351681572) (lf 121510733373595) (lf 121510733373595)) (node (lf 8120901689) (lf 8117450179329202356244) (lf 8120901689) (lf 8120901689))) (node (node (lf 120409073868939) (lf 119855828156506) (lf 120409073868939) (lf 120409073868939)) (node (lf 1507488) (lf 963872583295090746) (lf 1507488) (lf 1507488)) (node (lf 53332690018337) (lf 1022435876628267088) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490077) (lf 990876586591256602) (lf 3490077) (lf 3490077))) (node (node (lf 12013854883) (lf 8456159260) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114947140) (lf 9150612001129799385178) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500755045) (lf 8117306059743079727116) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539291) (lf 846767993437683750) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1384593) (lf 1008900883591462956) (lf 1384593) (lf 1384593)) (node (lf 131403384938639) (lf 1026915281496997932) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106488855) (lf 137998776008726) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 7969840194643703595022) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 1026922978548154426) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 9298185932829023305780) (lf 16711622809) (lf 16711622809)) (node (lf 53332555702301) (lf 1022420480646676518) (lf 53332555702301) (lf 53332555702301)) (node (lf 1040507) (lf 6125039690877872898070) (lf 1040507) (lf 1040507))) (node (node (lf 18143888187405) (lf 126452763705446) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 1008918473160114252) (lf 1630279) (lf 1630279)) (node (lf 123710025212065) (lf 7969633027961332547596) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506477) (lf 8117504225823265783834) (lf 3506477) (lf 3506477))) (node (node (lf 56628540203047) (lf 125351037091868) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886822541) (lf 1135043453995942008) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150634525732254580904) (lf 8117450174931155845132) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359083) (lf 8191327247407931654200) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 8560289168072744091736) (lf 1204357)) (node (lf 11342766245) (lf 1117018059967332380) (lf 11342766245) (lf 11342766245)) (node (lf 12396644407632368042000) (lf 1130524462145044492) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1663147) (lf 8191020979543525720078) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 1026916381478387758) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 8264979110216524578862) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987498056) (lf 1022424877887946778) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8389566565) (lf 7969687075554907602964) (lf 8389566565) (lf 8389566565))) (node (node (lf 117657945956486) (lf 112159112544332) (lf 117657945956486) (lf 117657945956486)) (node (lf 68723570810925) (lf 8456355894) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690001999) (lf 124809334456368) (lf 53332690001999) (lf 53332690001999)) (node (lf 8389599329) (lf 8191201127926667378710) (lf 8389599329) (lf 8389599329))) (node (node (lf 6375612431) (lf 1116987273641295900) (lf 6375612431) (lf 6375612431)) (node (lf 13490512069) (lf 1008923970718318670) (lf 13490512069) (lf 13490512069)) (node (lf 1859779) (lf 7674521151578461880332) (lf 1859779) (lf 1859779)) (node (lf 3260741) (lf 7674692299359418548256) (lf 3260741) (lf 3260741)))) (node (node (node (lf 303109) (lf 5234720773) (lf 303109) (lf 303109)) (node (lf 11745452171) (lf 9297969755648862617644) (lf 11745452171) (lf 11745452171)) (node (lf 14698602707) (lf 1022425976594284558) (lf 14698602707) (lf 14698602707)) (node (lf 16980484269) (lf 6936669404126758780942) (lf 16980484269) (lf 16980484269))) (node (node (lf 79174434898054) (lf 1026919680013271092) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973625493) (lf 9298140893534214635566) (lf 101716973625493) (lf 101716973625493)) (node (lf 9150593986187843141784) (lf 1130506871300915232) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8523800663) (lf 846758097833033748) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877015) (lf 1117010364258517078) (lf 14563877015) (lf 14563877015)) (node (lf 483375) (lf 136347898544182) (lf 483375) (lf 483375)) (node (lf 123710025195735) (lf 1022431477776384068) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162383) (lf 6936696432321592819738) (lf 3162383) (lf 3162383))) (node (node (lf 6509830169) (lf 963869282075574300) (lf 6509830169) (lf 6509830169)) (node (lf 13758980235) (lf 138546921832526) (lf 13758980235) (lf 13758980235)) (node (lf 57731273252903) (lf 6936696424625011425292) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424599) (lf 990882084149395492) (lf 3424599) (lf 3424599)))) (node (node (node (lf 598041) (lf 783720902088310828) (lf 598041) (lf 598041)) (node (lf 130304812884109) (lf 1116987273641574444) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443482309) (lf 1022425976996937748) (lf 16443482309) (lf 16443482309)) (node (lf 130857723298000) (lf 8191093037137563779086) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14026940559) (lf 126452763508790) (lf 14026940559) (lf 14026940559)) (node (lf 66524279136309) (lf 8264979113515059462196) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 1130506871569350692) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775325369) (lf 8191345242015231868948) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 119859250946186) (lf 1117015861950873696) (lf 119859250946186) (lf 119859250946186)) (node (lf 13624729795) (lf 981886981804605498) (lf 13624729795) (lf 13624729795)) (node (lf 53332555800657) (lf 1022438076188426328) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211553) (lf 8191183115727181119514) (lf 3211553) (lf 3211553))) (node (node (lf 88253503491431971867082756) (lf 102263037575196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100344827939107644646129676) (lf 9298276025712291807322) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835916005) (lf 936825693676109836) (lf 136904835916005) (lf 136904835916005)) (node (lf 3514795) (lf 8117396146029278461990) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646761) (lf 1116987274514333740) (lf 1646761) (lf 1646761)) (node (lf 130853629149326) (lf 1135001672554086444) (lf 130853629149326) (lf 130853629149326)) (node (lf 122610110882003) (lf 1130512368188047382) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007219) (lf 8191246159524894654478) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 1116994971095728186) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 1116991672091082804) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492374438441746460) (lf 1130512369261789222) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 2056411) (lf 7674566193072293806102) (lf 2056411) (lf 2056411))) (node (node (lf 51129505521677) (lf 136348368355448) (lf 51129505521677) (lf 51129505521677)) (node (lf 963880284776317062) (lf 8265105227498765598796) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 123709890961617) (lf 5903624713299868942348) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244337) (lf 8191345245313766752282) (lf 3244337) (lf 3244337))) (node (node (lf 783718705347707014) (lf 8456355868) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8707854109071898132620) (lf 1022399588180606988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811051) (lf 8191291194421656813580) (lf 811051) (lf 811051)) (node (lf 3539307) (lf 7969885255928744820796) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204359) (lf 94566925828124) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 126452293746716) (lf 15637749925) (lf 15637749925)) (node (lf 123709085556881) (lf 1022398488803180558) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315693613) (lf 6789077437138304417806) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 1116988374160179246) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638464533) (lf 837765196658720814) (lf 31339638464533) (lf 31339638464533)) (node (lf 103972048137830297584074776) (lf 1022438072027676698) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712114405) (lf 6789122476433113088020) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214797335) (lf 119855693643854) (lf 2214797335) (lf 2214797335)) (node (lf 12685107381) (lf 1135026961187029046) (lf 12685107381) (lf 12685107381)) (node (lf 6510338127) (lf 1022424879901212728) (lf 6510338127) (lf 6510338127)) (node (lf 3383707) (lf 8117459187627968741398) (lf 3383707) (lf 3383707))) (node (node (lf 6375563287) (lf 95661135872028) (lf 6375563287) (lf 6375563287)) (node (lf 14027399365) (lf 1135024762163740750) (lf 14027399365) (lf 14027399365)) (node (lf 107598678076773038304280644) (lf 5903651734897633214476) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440973) (lf 8191237162221244547104) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1351813) (lf 119855693643804) (lf 1351813) (lf 1351813)) (node (lf 26941055131661) (lf 1026915279751790636) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 1022438071222370318) (lf 14698569875) (lf 14698569875)) (node (lf 7449927759) (lf 8117261024846317568014) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140973581) (lf 98964973010996) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759956) (lf 1008901982499110958) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584825608357357961290) (lf 1022435873407041568) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986667575) (lf 6936804515414115024916) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458905) (lf 1008926172224684122) (lf 12416458905) (lf 12416458905)) (node (lf 8523276335) (lf 8412634134196832010298) (lf 8523276335) (lf 8523276335)) (node (lf 15034212570) (lf 1044959921273897028) (lf 15034212570) (lf 15034212570)) (node (lf 3195157) (lf 8191075029336124031002) (lf 3195157) (lf 3195157))) (node (node (lf 15100813465) (lf 1035926877187244060) (lf 15100813465) (lf 15100813465)) (node (lf 1679437) (lf 981902374967394390) (lf 1679437) (lf 1679437)) (node (lf 131407277777095) (lf 8117288045344570212364) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277145) (lf 7674692301558441803812) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1253511) (lf 94567060127788) (lf 1253511) (lf 1253511)) (node (lf 8707709974640019669132) (lf 8412697176895033917484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990910679371776148) (lf 1044959918052671508) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 958563) (lf 846754799298150414) (lf 958563) (lf 958563))) (node (node (lf 936836693155233932) (lf 138547525812278) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11511308765289750265880) (lf 8265060178308352278580) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810525) (lf 1022435873675477028) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933528) (lf 693636809208578070) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 33537319477275) (lf 123154363039840) (lf 33537319477275) (lf 33537319477275)) (node (lf 11953940559313576148996) (lf 9298185936127558189114) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 53332555735073) (lf 1022439175968505948) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227941) (lf 7969840201240773361690) (lf 3227941) (lf 3227941))) (node (node (lf 6641602578041397330052) (lf 1026932871938015260) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121509793849485) (lf 1026943868799320160) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835915977) (lf 7969822179145682452492) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457381) (lf 990895278289027120) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1812045835) (lf 94567060717612) (lf 1812045835) (lf 1812045835)) (node (lf 11215841098488869093392) (lf 9150395804158429397038) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441649815) (lf 1130524462816133142) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023603) (lf 8191345238716696985614) (lf 2023603) (lf 2023603))) (node (node (lf 10182728842672787832836) (lf 112159246368844) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126003273486450842) (lf 981886979388424246) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16980353243) (lf 1022438072832983078) (lf 16980353243) (lf 16980353243)) (node (lf 114852565098911132447113276) (lf 6936714444521079078934) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569877) (lf 138547391611004) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035945575395639430) (lf 8265123241897275113548) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1013431976714764496) (lf 7305577262904345001996) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522869) (lf 738678303040503840) (lf 3522869) (lf 3522869))) (node (node (lf 1035923583015338118) (lf 1117010363385823260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523106831) (lf 1130491476795719692) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941731) (lf 8560280119092047478796) (lf 1941731) (lf 1941731)) (node (lf 3391859) (lf 8117504244514963456060) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335435) (lf 98959536390151) (lf 1335435) (lf 1335435)) (node (lf 3959791659) (lf 7895990184446622285868) (lf 3959791659) (lf 3959791659)) (node (lf 1008921229187940496) (lf 1130488178395004942) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1941733) (lf 7969669057857863204878) (lf 1941733) (lf 1941733))) (node (node (lf 918813498284261508) (lf 95666572345390) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025196665124454420) (lf 9150503890549486485550) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136904298930391) (lf 1044959918455324698) (lf 136904298930391) (lf 136904298930391)) (node (lf 2072821) (lf 7969714097152671875092) (lf 2072821) (lf 2072821))) (node (node (lf 3825410069) (lf 138547391594574) (lf 3825410069) (lf 3825410069)) (node (lf 139100906021037) (lf 1135030259721961526) (lf 139100906021037) (lf 139100906021037)) (node (lf 6376087639) (lf 1130525564609478712) (lf 6376087639) (lf 6376087639)) (node (lf 3293449) (lf 8191291199919214952470) (lf 3293449) (lf 3293449))) (node (node (lf 188431) (lf 1026916379263352860) (lf 188431) (lf 188431)) (node (lf 15638077641) (lf 1135026961187029070) (lf 15638077641) (lf 15638077641)) (node (lf 134705812644005) (lf 6936669403027247153164) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440975) (lf 7969930276531855818784) (lf 3440975) (lf 3440975)))) (node (node (node (lf 319495) (lf 126452763508764) (lf 319495) (lf 319495)) (node (lf 33538124849165) (lf 8264979109117012951084) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832787653) (lf 1022399588717477908) (lf 14832787653) (lf 14832787653)) (node (lf 7449731119) (lf 6789122473134578204686) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731789) (lf 112159112134710) (lf 2214731789) (lf 2214731789)) (node (lf 3825655859) (lf 1116988373556199470) (lf 3825655859) (lf 3825655859)) (node (lf 104576584825607806998102042) (lf 1022439171941974048) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136356019618006) (lf 7674692292762348781588) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 3959660571) (lf 1117012563281772634) (lf 3959660571) (lf 3959660571)) (node (lf 12617973920) (lf 1008908577555464250) (lf 12617973920) (lf 12617973920)) (node (lf 53332690051153) (lf 1130524466037358662) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162391) (lf 8191093043734633545754) (lf 3162391) (lf 3162391))) (node (node (lf 11208532131) (lf 102258474139676) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140421) (lf 1117010363788755030) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870068535266394310) (lf 6789140486433576091660) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391835) (lf 8191237164420267802660) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1253509) (lf 918828887084204039) (lf 1253509) (lf 1253509)) (node (lf 26941189316623) (lf 9298167914032467279916) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269854576788) (lf 1022407285433204758) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 811091) (lf 8117396132835138928654) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 963872583764852794) (lf 10134659219) (lf 10134659219)) (node (lf 16711622837) (lf 9150566944242804670516) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605901) (lf 1044959919126413348) (lf 68725718605901) (lf 68725718605901)) (node (lf 1121531562716496056) (lf 7969687076654419230742) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 51129237069845) (lf 1135032459483644004) (lf 51129237069845) (lf 51129237069845)) (node (lf 13758963909) (lf 1116994970625966138) (lf 13758963909) (lf 13758963909)) (node (lf 6510288929) (lf 5682236762817187397644) (lf 6510288929) (lf 6510288929)) (node (lf 3309863) (lf 8191237158922709663770) (lf 3309863) (lf 3309863))) (node (node (lf 8412526040113757855876) (lf 112158642372636) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 121510062301325) (lf 9298194966416557129828) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638241449) (lf 7674692288364302270476) (lf 15638241449) (lf 15638241449)) (node (lf 3408231) (lf 999920069864292400) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11476770955) (lf 837765197128482862) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 918829986595913774) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 1022405086678351898) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859795) (lf 7969669061156398088212) (lf 1859795) (lf 1859795))) (node (node (lf 12147957909) (lf 981896878013235276) (lf 12147957909) (lf 12147957909)) (node (lf 1548349) (lf 1116994970222805046) (lf 1548349) (lf 1548349)) (node (lf 139103322218701) (lf 124806918242352) (lf 139103322218701) (lf 139103322218701)) (node (lf 1139548161054572732) (lf 8191102048734865047574) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2214813719) (lf 94561624227868) (lf 2214813719) (lf 2214813719)) (node (lf 5973286983) (lf 9298167931624653324364) (lf 5973286983) (lf 5973286983)) (node (lf 1013431976446263456) (lf 8191020978444014092300) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3359035) (lf 8117315077937450762272) (lf 3359035) (lf 3359035))) (node (node (lf 3825541159) (lf 1117012562409111580) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644900102929465358) (lf 1022418279878557708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958115) (lf 6124985643284297842702) (lf 1958115) (lf 1958115)) (node (lf 3449251) (lf 8191291225207982391364) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155659) (lf 3416479) (lf 8117540284307098763344) (lf 155659)) (node (lf 3825606697) (lf 1117015860944044060) (lf 3825606697) (lf 3825606697)) (node (lf 101553310987325458780586000) (lf 1022435872064864268) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859755) (lf 7674512145478718750734) (lf 1859755) (lf 1859755))) (node (node (lf 11476885643) (lf 981880385204600878) (lf 11476885643) (lf 11476885643)) (node (lf 12148170915) (lf 7527109347266800336942) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 1022418280818081818) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389599349) (lf 6789095454835348815892) (lf 8389599349) (lf 8389599349))) (node (node (lf 83573018345606) (lf 1117004866700378188) (lf 83573018345606) (lf 83573018345606)) (node (lf 68723570860077) (lf 1117004865827602486) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034767) (lf 124808529051696) (lf 53332690034767) (lf 53332690034767)) (node (lf 8523849849) (lf 7305757412386998288406) (lf 8523849849) (lf 8523849849))) (node (node (lf 270359) (lf 1008900880973791260) (lf 270359) (lf 270359)) (node (lf 5973352521) (lf 1117004866230616140) (lf 5973352521) (lf 5973352521)) (node (lf 811075) (lf 6124994649384040972300) (lf 811075) (lf 811075)) (node (lf 3309885) (lf 7969822190140798730272) (lf 3309885) (lf 3309885)))) (node (node (node (lf 7158066364012550996100) (lf 102263641554972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 8264952087519248678956) (lf 11611234443) (lf 11611234443)) (node (lf 1794259) (lf 1130494775464869902) (lf 1794259) (lf 1794259)) (node (lf 15906676941) (lf 6125012664882062114830) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723237347941498886) (lf 981883683739484212) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915996995733) (lf 8412679163596036030510) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711884953) (lf 137999447097376) (lf 16711884953) (lf 16711884953)) (node (lf 8523817079) (lf 6789140490831622602772) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893333) (lf 1008923973201428566) (lf 10268893333) (lf 10268893333)) (node (lf 3959873583) (lf 1135033558256894006) (lf 3959873583) (lf 3959873583)) (node (lf 6376054863) (lf 1130522266342981692) (lf 6376054863) (lf 6376054863)) (node (lf 3260685) (lf 6051252716781923729434) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 837768490630152220) (lf 1318945) (lf 1318945)) (node (lf 6107521091) (lf 1117018059967332430) (lf 6107521091) (lf 6107521091)) (node (lf 9003056068993060733092) (lf 6051252709085342334988) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260753) (lf 8191345248612301635616) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1630343) (lf 8926511132) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 8412634126500250615852) (lf 103915460059301) (lf 103915460059301)) (node (lf 16443449541) (lf 124804502257684) (lf 16443449541) (lf 16443449541)) (node (lf 15906709713) (lf 8117288046444081840142) (lf 15906709713) (lf 15906709713))) (node (node (lf 5436219409) (lf 123154362794038) (lf 5436219409) (lf 5436219409)) (node (lf 3691405351) (lf 1135006070465806388) (lf 3691405351) (lf 3691405351)) (node (lf 122610245066907) (lf 124805575999524) (lf 122610245066907) (lf 122610245066907)) (node (lf 66527500640313) (lf 8117459186528457113620) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 102264984453258) (lf 1026943869269082208) (lf 102264984453258) (lf 102264984453258)) (node (lf 12617973920) (lf 8265123232001670463546) (lf 12617973920) (lf 12617973920)) (node (lf 6510338129) (lf 1022438075651555408) (lf 6510338129) (lf 6510338129)) (node (lf 3522845) (lf 999883785980215322) (lf 3522845) (lf 3522845))) (node (node (lf 1351717) (lf 102259816349724) (lf 1351717) (lf 1351717)) (node (lf 100344237589254090412032012) (lf 9298185953719744233562) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 57731273498697) (lf 8191093036038052151308) (lf 57731273498697) (lf 57731273498697)) (node (lf 3195229) (lf 990883183661023270) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1646737) (lf 1026915281966759980) (lf 1646737) (lf 1646737)) (node (lf 96218677297294) (lf 1035922480751755308) (lf 96218677297294) (lf 96218677297294)) (node (lf 52232641372183) (lf 1022418280549646358) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056437) (lf 8117414147233648443406) (lf 2056437) (lf 2056437))) (node (node (lf 12013723795) (lf 1026922978682372154) (lf 12013723795) (lf 12013723795)) (node (lf 1116994424494424216) (lf 1026919679543509044) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 68725987057693) (lf 1130506871703568422) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007707) (lf 720658406972850198) (lf 1007707) (lf 1007707))) (node (node (lf 33537319477269) (lf 126452897923174) (lf 33537319477269) (lf 33537319477269)) (node (lf 56630687948871) (lf 1117004865827618892) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025179345) (lf 8117206980551277395980) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522861) (lf 8191291202118238208026) (lf 3522861) (lf 3522861))) (node (node (lf 88858040197222780681601030) (lf 126450682937372) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854109071898132676) (lf 124805576613924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893003) (lf 8191237151226128269324) (lf 893003) (lf 893003)) (node (lf 3391851) (lf 8191345261806441168952) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 1135032458745249820) (lf 12416524455) (lf 12416524455)) (node (lf 123709085556937) (lf 1022439170599796748) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224444023323630321834) (lf 5682272792713718054926) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 42334217805837) (lf 1026916381612605486) (lf 42334217805837) (lf 42334217805837)) (node (lf 837768498751226002) (lf 8412553062806469427246) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12691792317210438467608) (lf 1022425977399590938) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8389566517) (lf 8117261028144852451348) (lf 8389566517) (lf 8389566517))) (node (node (lf 117657878806662) (lf 112159246762060) (lf 117657878806662) (lf 117657878806662)) (node (lf 68723570810909) (lf 1117010363385823286) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701911) (lf 138003608223792) (lf 69825498701911) (lf 69825498701911)) (node (lf 211114555015264) (lf 7674728322658879438870) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 778273) (lf 1135001672419213340) (lf 778273) (lf 778273)) (node (lf 14027399367) (lf 1026938369496236110) (lf 14027399367) (lf 14027399367)) (node (lf 1859747) (lf 7969669056758351577100) (lf 1859747) (lf 1859747)) (node (lf 3342661) (lf 7969840204539308245024) (lf 3342661) (lf 3342661)))) (node (node (node (lf 565253) (lf 9060335644) (lf 565253) (lf 565253)) (node (lf 12550758563) (lf 810742499382820908) (lf 12550758563) (lf 12550758563)) (node (lf 14430134467) (lf 1130512367651176462) (lf 14430134467) (lf 14430134467)) (node (lf 15906480301) (lf 7305604285601620901902) (lf 15906480301) (lf 15906480301))) (node (node (lf 95667176464518) (lf 1026919680147488820) (lf 95667176464518) (lf 95667176464518)) (node (lf 103915996881045) (lf 981880384734838830) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 1022424878290599968) (lf 1794139) (lf 1794139)) (node (lf 8523800631) (lf 936830091722620948) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780629) (lf 1135024762768031830) (lf 10805780629) (lf 10805780629)) (node (lf 8523309103) (lf 138546921832502) (lf 8523309103) (lf 8523309103)) (node (lf 123160269373654) (lf 1022435875822960708) (lf 123160269373654) (lf 123160269373654)) (node (lf 3211535) (lf 7674566195271317061658) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777241) (lf 981883680853491740) (lf 53328528777241) (lf 53328528777241)) (node (lf 14698504387) (lf 8265123247394833252438) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563847118798918) (lf 7305631306099873546252) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490135) (lf 999889283538354212) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79791760605869320014184452) (lf 783720902222528556) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062952877763674276) (lf 1135001672419491884) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14832672917) (lf 1022431474555158548) (lf 14832672917) (lf 14832672917)) (node (lf 15973843152) (lf 6936723447322287325198) (lf 15973843152) (lf 15973843152))) (node (node (lf 10805715085) (lf 126452897726518) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136281) (lf 8412553066105004310580) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029609626) (lf 1022424878559035428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238745) (lf 8560280123490093989908) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 981886983751221386) (lf 1135030260326170720) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8338874188302428700867) (lf 8412724206189379584058) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321753) (lf 1130524467245318232) (lf 6510321753) (lf 6510321753)) (node (lf 3244321) (lf 7231970438291049119770) (lf 3244321) (lf 3244321))) (node (node (lf 88255274414894044227608580) (lf 112155421147164) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 100344827939109294114897932) (lf 1117012562812010586) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712016103) (lf 990868890009862156) (lf 16712016103) (lf 16712016103)) (node (lf 3375461) (lf 8191345251910836518950) (lf 3375461) (lf 3375461)))) (node (node (node (lf 7379454317793767374980) (lf 1116987273641295879) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130853629116558) (lf 810743594062610478) (lf 130853629116558) (lf 130853629116558)) (node (lf 122610110881991) (lf 1022431474689376278) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056439) (lf 8117504219226196017166) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 1135009369605242938) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 1135006070600597556) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305051) (lf 1022431475763118118) (lf 15101305051) (lf 15101305051)) (node (lf 2056379) (lf 7969714098252183502870) (lf 2056379) (lf 2056379))) (node (node (lf 51131384602653) (lf 136347898544135) (lf 51131384602653) (lf 51131384602653)) (node (lf 1035937878814244998) (lf 9150548943038434689100) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123709890961569) (lf 666609713886167052) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309873) (lf 8560280126788628873242) (lf 3309873) (lf 3309873))) (node (node (lf 8486285992611741450374) (lf 981902372551442460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854107422429315212) (lf 1130485979237498892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 614443) (lf 8117540246923703418892) (lf 614443) (lf 614443)) (node (lf 3285391) (lf 8117459208518689669180) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 94567060045852) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 1135043453861691420) (lf 15637881001) (lf 15637881001)) (node (lf 14027432081) (lf 1022399588314824718) (lf 14027432081) (lf 14027432081)) (node (lf 8389501005) (lf 6936651389728249266190) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000834017453136398098436) (lf 1135002772535476270) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33538661720085) (lf 918829986730311726) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691900407449987383320) (lf 1130524463084568602) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2040053) (lf 6936696429023057936404) (lf 2040053) (lf 2040053))) (node (node (lf 3825410071) (lf 119855827861582) (lf 3825410071) (lf 3825410071)) (node (lf 12685107373) (lf 119855223881782) (lf 12685107373) (lf 12685107373)) (node (lf 8523620447) (lf 1130512370469748792) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 8191246163922941165590) (lf 3211529) (lf 3211529))) (node (node (lf 221199) (lf 837765192095219740) (lf 221199) (lf 221199)) (node (lf 14564270277) (lf 117656200593486) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076773038304280612) (lf 6051225687487578062860) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457357) (lf 7674737335355692335136) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1613957) (lf 123154228576284) (lf 1613957) (lf 1613957)) (node (lf 33538393350181) (lf 1116987273641377836) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832836819) (lf 1130524462279262222) (lf 14832836819) (lf 14832836819)) (node (lf 7449927727) (lf 8191048001141289992206) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731791) (lf 98965107228724) (lf 2214731791) (lf 2214731791)) (node (lf 9002839869819446395028) (lf 1026916381008625710) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825608357357961242) (lf 1130522264463933472) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130791) (lf 7969822183543728963604) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563942553) (lf 1008926172358901850) (lf 14563942553) (lf 14563942553)) (node (lf 1040439) (lf 9150503897146556252218) (lf 1040439) (lf 1040439)) (node (lf 15034212566) (lf 1022431477910601798) (lf 15034212566) (lf 15034212566)) (node (lf 3227925) (lf 6789140494130157486106) (lf 3227925) (lf 3227925))) (node (node (lf 15100813457) (lf 1116991671687872540) (lf 15100813457) (lf 15100813457)) (node (lf 51132458688581) (lf 9298167937122211463254) (lf 51132458688581) (lf 51132458688581)) (node (lf 131407277777063) (lf 8191075021639542636556) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293529) (lf 8117414159328276348964) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1384583) (lf 837764097616855084) (lf 1384583) (lf 1384583)) (node (lf 1062952877763625100) (lf 9150566939844758159404) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098999269854691476) (lf 1022401787874983958) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 958547) (lf 990869989521489934) (lf 958547) (lf 958547))) (node (node (lf 1204243) (lf 8926511158) (lf 1204243) (lf 1204243)) (node (lf 11511308765289616048152) (lf 918833288486420532) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555817037) (lf 1130522264732368932) (lf 53332555817037) (lf 53332555817037)) (node (lf 1121531563521933496) (lf 6789095455934860443670) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129505521691) (lf 1035953267681312868) (lf 51129505521691) (lf 51129505521691)) (node (lf 13490495683) (lf 1026922978078392378) (lf 13490495683) (lf 13490495683)) (node (lf 6510321697) (lf 1044959922884509788) (lf 6510321697) (lf 6510321697)) (node (lf 3260709) (lf 8117414153830718210074) (lf 3260709) (lf 3260709))) (node (node (lf 8412490009117514285188) (lf 1035940071326973980) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 121510062301381) (lf 1035951068054077536) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835915945) (lf 8117396131735627300876) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506533) (lf 999902477677985840) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1812062219) (lf 810743599364210734) (lf 1812062219) (lf 1812062219)) (node (lf 1369121227842879504) (lf 9297969756748374245422) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 135804250415255) (lf 1022439171270885398) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056419) (lf 5682272796012252938260) (lf 2056419) (lf 2056419))) (node (node (lf 10182836929063844724740) (lf 963882479369502796) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126003273486385306) (lf 1008908577555300406) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 139103053766861) (lf 1022439172344627238) (lf 139103053766861) (lf 139103053766861)) (node (lf 139104664395965) (lf 8117306065240637866006) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569869) (lf 138546921832455) (lf 51131384569869) (lf 51131384569869)) (node (lf 1646665) (lf 9150566957436944203852) (lf 1646665) (lf 1646665)) (node (lf 8302034753247350751392) (lf 7674512144379207122956) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227961) (lf 6789140497428692369440) (lf 3227961) (lf 3227961))) (node (node (lf 1384489) (lf 1135024762163740700) (lf 1384489) (lf 1384489)) (node (lf 52232238784527) (lf 1022407284762116108) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056429) (lf 5534689832924518449166) (lf 2056429) (lf 2056429)) (node (lf 3424627) (lf 8191327249606954909756) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1597579) (lf 98965106622492) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 9150368781461153497132) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 1022405085873045518) (lf 1728595) (lf 1728595)) (node (lf 2072813) (lf 8117243010447808053262) (lf 2072813) (lf 2072813))) (node (node (lf 918828891447050372) (lf 98964972421172) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447603) (lf 918829989951537198) (lf 103916265447603) (lf 103916265447603)) (node (lf 136903762043033) (lf 1022407286104293408) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980549813) (lf 8117288049742616723476) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972893717) (lf 8926511182) (lf 5972893717) (lf 5972893717)) (node (lf 12685058221) (lf 123153758814262) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451407) (lf 1044959920468590648) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326217) (lf 8117540252421261557782) (lf 3326217) (lf 3326217))) (node (node (lf 6375530511) (lf 1116988373152940060) (lf 6375530511) (lf 6375530511)) (node (lf 15638143177) (lf 119855223881806) (lf 15638143177) (lf 15638143177)) (node (lf 128108474179749) (lf 7674539165976971395084) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457359) (lf 8117504229121800667168) (lf 3457359) (lf 3457359)))) (node (node (node (lf 581639) (lf 126452897726492) (lf 581639) (lf 581639)) (node (lf 90671650296583557193433100) (lf 8412553061706957799468) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14832787605) (lf 1022401787740766228) (lf 14832787605) (lf 14832787605)) (node (lf 1958119) (lf 6936696425724523053070) (lf 1958119) (lf 1958119))) (node (node (lf 3288473613) (lf 117656670355510) (lf 3288473613) (lf 3288473613)) (node (lf 3825655847) (lf 1135002772065714222) (lf 3825655847) (lf 3825655847)) (node (lf 122610379350227) (lf 1130525562998865952) (lf 122610379350227) (lf 122610379350227)) (node (lf 2039929) (lf 7969840197942238478356) (lf 2039929) (lf 2039929))) (node (node (lf 6107144219) (lf 1135026961187028997) (lf 6107144219) (lf 6107144219)) (node (lf 1540280) (lf 1116994970222968890) (lf 1540280) (lf 1540280)) (node (lf 6510338141) (lf 1022439174492110918) (lf 6510338141) (lf 6510338141)) (node (lf 3277079) (lf 8117315074638915878938) (lf 3277079) (lf 3277079))) (node (node (lf 11476967587) (lf 123151745204252) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 1135024762298269782) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394278) (lf 6936714439023520940044) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440987) (lf 8191246171619522560036) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384581) (lf 963864887183458348) (lf 1384581) (lf 1384581)) (node (lf 3288719375) (lf 1008900882987483180) (lf 3288719375) (lf 3288719375)) (node (lf 1761367) (lf 1022408384944848918) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 8191183109130111352846) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 963872583899070522) (lf 10403094675) (lf 10403094675)) (node (lf 136901614280873) (lf 981883683269722164) (lf 136901614280873) (lf 136901614280873)) (node (lf 51133398229021) (lf 124805710217254) (lf 51133398229021) (lf 51133398229021)) (node (lf 1121530463204868280) (lf 8117261029244364079126) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 33537051025421) (lf 125353252077668) (lf 33537051025421) (lf 33537051025421)) (node (lf 125907840344261) (lf 1135009369135480890) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510223393) (lf 5903597691702104670220) (lf 6510223393) (lf 6510223393)) (node (lf 3375405) (lf 8117459189826991996954) (lf 3375405) (lf 3375405))) (node (node (lf 1368103) (lf 117653516173340) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 1117018060370149476) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835899593) (lf 7969840193544191967244) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424615) (lf 8191201146618365050936) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13624254603) (lf 837765197262700590) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 1008901980485500974) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 1130491477735243802) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859763) (lf 8117243013746342936596) (lf 1859763) (lf 1859763))) (node (node (lf 810731505810817156) (lf 1008918475643289676) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064504365) (lf 1135009369000722486) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353229) (lf 124807186710576) (lf 16980353229) (lf 16980353229)) (node (lf 1139548160517701820) (lf 990874387568001046) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2214813711) (lf 837764092583575580) (lf 2214813711) (lf 2214813711)) (node (lf 7047028807) (lf 1008918475173527628) (lf 7047028807) (lf 7047028807)) (node (lf 1013430876934635680) (lf 8559955859918876213260) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3440955) (lf 828750296124882976) (lf 3440955) (lf 3440955))) (node (node (lf 7046766631) (lf 1135026961187029020) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644899552838074382) (lf 1022420478901846028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056431) (lf 666610813397794830) (lf 2056431) (lf 2056431)) (node (lf 3187075) (lf 8191345268403510935620) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286739) (lf 3441021) (lf 8191327260602071187536) (lf 286739)) (node (lf 7046832169) (lf 1135030259721961500) (lf 7046832169) (lf 7046832169)) (node (lf 12396576851988690042896) (lf 990868890479984652) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056395) (lf 7969660050658608447502) (lf 2056395) (lf 2056395))) (node (node (lf 13624369291) (lf 1008901982968873006) (lf 13624369291) (lf 13624369291)) (node (lf 12148170899) (lf 837765193437495342) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 1022420479841370138) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131109) (lf 6936669407425293664276) (lf 8121131109) (lf 8121131109))) (node (node (lf 963853893275631750) (lf 1117004866834595916) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860061) (lf 1135019264605519926) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701915) (lf 124809065988144) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523849825) (lf 7969840199041750106134) (lf 8523849825) (lf 8523849825))) (node (node (lf 6375612439) (lf 1026915279751708700) (lf 6375612439) (lf 6375612439)) (node (lf 7047094345) (lf 1135019264740130892) (lf 7047094345) (lf 7047094345)) (node (lf 1876195) (lf 6789077436038792790028) (lf 1876195) (lf 1876195)) (node (lf 3350935) (lf 8117396142730743578656) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106501) (lf 112159112134684) (lf 106501) (lf 106501)) (node (lf 11745452195) (lf 8412526040109193527340) (lf 11745452195) (lf 11745452195)) (node (lf 1728707) (lf 124804099604494) (lf 1728707) (lf 1728707)) (node (lf 15906676909) (lf 693632411162066958) (lf 15906676909) (lf 15906676909))) (node (node (lf 96216999387275) (lf 1008905281503756340) (lf 96216999387275) (lf 96216999387275)) (node (lf 99517816152213) (lf 963865986225324078) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930377) (lf 1022418281220735008) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121147447) (lf 6936714443421567451156) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805780631) (lf 1008923973335646294) (lf 10805780631) (lf 10805780631)) (node (lf 483383) (lf 126452293746742) (lf 483383) (lf 483383)) (node (lf 8523604055) (lf 1022438074309378108) (lf 8523604055) (lf 8523604055)) (node (lf 3293453) (lf 720660605996105754) (lf 3293453) (lf 3293453))) (node (node (lf 2214830105) (lf 918833285130780700) (lf 2214830105) (lf 2214830105)) (node (lf 13758980291) (lf 1135032458745249870) (lf 13758980291) (lf 13758980291)) (node (lf 9003074083391570215076) (lf 720652909414711308) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293521) (lf 8560280130087163756576) (lf 3293521) (lf 3293521)))) (node (node (node (lf 204817) (lf 8455946247) (lf 204817) (lf 204817)) (node (lf 103915460059277) (lf 9150503889449974857772) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564237461) (lf 1022418280415428628) (lf 14564237461) (lf 14564237461)) (node (lf 130857723298000) (lf 8191075022739054264334) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 9731956877) (lf 125353251864630) (lf 9731956877) (lf 9731956877)) (node (lf 3691307031) (lf 98964502659124) (lf 3691307031) (lf 3691307031)) (node (lf 122610245001371) (lf 1022418281489170468) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905775456473) (lf 8117504222524730900500) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 119857170497674) (lf 1026943869403299936) (lf 119857170497674) (lf 119857170497674)) (node (lf 4765294659) (lf 9150566947541339553850) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 1022439175163199568) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408159) (lf 6936804518712649908250) (lf 3408159) (lf 3408159))) (node (node (lf 55528357437477) (lf 1116994970222805020) (lf 55528357437477) (lf 55528357437477)) (node (lf 100344827885064449117683724) (lf 1026940570264436826) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66527500754985) (lf 8117315066942334484492) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342685) (lf 999890383049981990) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1384601) (lf 1026915279751708679) (lf 1384601) (lf 1384601)) (node (lf 130853629149350) (lf 9298276000423524368428) (lf 130853629149350) (lf 130853629149350)) (node (lf 103367511432038939215151126) (lf 1022424877619511318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007267) (lf 8191201123528620867598) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 1035930177802911802) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1035926878798266420) (lf 1531963) (lf 1531963)) (node (lf 68725718491165) (lf 1022424878693253158) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007675) (lf 6789122477532624715798) (lf 1007675) (lf 1007675))) (node (node (lf 51129505521685) (lf 1135043454465704056) (lf 51129505521685) (lf 51129505521685)) (node (lf 98531217821732469624815622) (lf 1135019264605536332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179297) (lf 8190993956846249820172) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178801) (lf 8117540254620284813338) (lf 3178801) (lf 3178801))) (node (node (lf 88859811084653856798556166) (lf 136347495546908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8117504253868195217548) (lf 1022395190134030348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 892971) (lf 8117459182130410602508) (lf 892971) (lf 892971)) (node (lf 3457387) (lf 8560289150480558047288) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 15637749927) (lf 125352782102556) (lf 15637749927) (lf 15637749927)) (node (lf 14027432137) (lf 1130525561656688652) (lf 14027432137) (lf 14027432137)) (node (lf 8389501029) (lf 5903633721598635327502) (lf 8389501029) (lf 8389501029))) (node (node (lf 80999653353768227677749252) (lf 1035923580867362862) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 9150422825756193669166) (lf 1482805) (lf 1482805)) (node (lf 12691900407449987498008) (lf 1022431474957811738) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 7852564533) (lf 8191048004439824875540) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253401) (lf 117656670355534) (lf 1253401) (lf 1253401)) (node (lf 68723570745373) (lf 117656200593462) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510338135) (lf 127558583386160) (lf 6510338135) (lf 6510338135)) (node (lf 3416479) (lf 8117450180428713984022) (lf 3416479) (lf 3416479))) (node (node (lf 1812127759) (lf 94566456066076) (lf 1812127759) (lf 1812127759)) (node (lf 14564270279) (lf 1035945568885194830) (lf 14564270279) (lf 14564270279)) (node (lf 1876069) (lf 8117243009348296425484) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 8117414157129253093408) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1155205) (lf 117656670355484) (lf 1155205) (lf 1155205)) (node (lf 12550758539) (lf 837764092583657516) (lf 12550758539) (lf 12550758539)) (node (lf 14430134419) (lf 1022435872199081998) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 7674539167076483022862) (lf 1957999) (lf 1957999))) (node (node (lf 95667109314694) (lf 1116991672560844852) (lf 95667109314694) (lf 95667109314694)) (node (lf 6936804533563976614036) (lf 8486511175887282241582) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52233044189211) (lf 1022425977802244128) (lf 52233044189211) (lf 52233044189211)) (node (lf 7986798679) (lf 990873288056373268) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393365) (lf 117656670683222) (lf 12416393365) (lf 12416393365)) (node (lf 1040443) (lf 918836583800078394) (lf 1040443) (lf 1040443)) (node (lf 123160269373654) (lf 1022438074846249028) (lf 123160269373654) (lf 123160269373654)) (node (lf 3293455) (lf 7969714100451206758426) (lf 3293455) (lf 3293455))) (node (node (lf 53328528777233) (lf 1008905279020367900) (lf 53328528777233) (lf 53328528777233)) (node (lf 14698504331) (lf 9150566962934502342742) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563847118798886) (lf 7674566187574735667212) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178841) (lf 6936804524210208047140) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1106053) (lf 810742499852582956) (lf 1106053) (lf 1106053)) (node (lf 1062944631225090188) (lf 94566456344620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16443482261) (lf 1022438071625023508) (lf 16443482261) (lf 16443482261)) (node (lf 15973810384) (lf 8117315068041846112270) (lf 15973810384) (lf 15973810384))) (node (node (lf 14026940557) (lf 136348368306230) (lf 14026940557) (lf 14026940557)) (node (lf 66524279119897) (lf 9297996781644673400884) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224362949183415074970) (lf 1022425978070679588) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136905641238713) (lf 5903651740395191353366) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 18143888236565) (lf 1135030260460388448) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 9298167921729048674362) (lf 1613893) (lf 1613893)) (node (lf 53332555800609) (lf 1022439175700070488) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326241) (lf 7305757414586021543962) (lf 3326241) (lf 3326241))) (node (node (lf 99517413531813) (lf 981896874993221660) (lf 99517413531813) (lf 99517413531813)) (node (lf 121510062301387) (lf 1135026961321525338) (lf 121510062301387) (lf 121510062301387)) (node (lf 15638257865) (lf 999876089398820876) (lf 15638257865) (lf 15638257865)) (node (lf 3391845) (lf 990893079265738800) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1138699) (lf 1135001673023848492) (lf 1138699) (lf 1138699)) (node (lf 1071952929991475342) (lf 6862999539014284247086) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804653084887) (lf 1022435872735952918) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 8117540248023215046670) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 1135009369739460666) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 918836583665713206) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890977997) (lf 1022435873809694758) (lf 123709890977997) (lf 123709890977997)) (node (lf 2072701) (lf 8117288050842128351254) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 136348502573176) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466154191170060422) (lf 9298122895628379537484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890896033) (lf 6789068428839538032652) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424565) (lf 8560289133987883630618) (lf 3424565) (lf 3424565))) (node (node (lf 1035920284480454790) (lf 1008923970718318620) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898083468) (lf 1022401787203895308) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 109412288176133264657432618) (lf 8560262104693537964044) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3482023) (lf 8191246184813662093372) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597575) (lf 95666571690012) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 136347898544156) (lf 1400875) (lf 1400875)) (node (lf 15101206729) (lf 1130485979371716622) (lf 15101206729) (lf 15101206729)) (node (lf 8389500973) (lf 7305586271203111387150) (lf 8389500973) (lf 8389500973))) (node (node (lf 112709673787531) (lf 1135002772669693998) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593337380) (lf 8043699246124900122670) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272279) (lf 1022439171539320858) (lf 15101272279) (lf 15101272279)) (node (lf 16712114357) (lf 7305631310497920057364) (lf 16712114357) (lf 16712114357))) (node (node (lf 5972893719) (lf 123154362794062) (lf 5972893719) (lf 5972893719)) (node (lf 16980091067) (lf 1026943867054456886) (lf 16980091067) (lf 16980091067)) (node (lf 52232909938767) (lf 1022431476971077688) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227913) (lf 7969930271034297679894) (lf 3227913) (lf 3227913))) (node (node (lf 6375563279) (lf 95662746484764) (lf 6375563279) (lf 6375563279)) (node (lf 15638012101) (lf 1008926169741606990) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076771388835266596) (lf 693631311650439180) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490125) (lf 8117459193125526880288) (lf 3490125) (lf 3490125)))) (node (node (node (lf 122887) (lf 123154362794012) (lf 122887) (lf 122887)) (node (lf 26941055082509) (lf 1135001672419295276) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564352197) (lf 1130525561790906382) (lf 14564352197) (lf 14564352197)) (node (lf 8523735119) (lf 6051252710184853962766) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473615) (lf 102263507337270) (lf 3288473615) (lf 3288473615)) (node (lf 9002857884217955877012) (lf 9298194936729743179822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584825608357357895706) (lf 1022438072430329888) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130775) (lf 8117396136133673811988) (lf 16712130775) (lf 16712130775))) (node (node (lf 14564139161) (lf 1026940570734198874) (lf 14564139161) (lf 14564139161)) (node (lf 1040431) (lf 918836587021303866) (lf 1040431) (lf 1040431)) (node (lf 14967062742) (lf 1022435875957178438) (lf 14967062742) (lf 14967062742)) (node (lf 3277077) (lf 6936714446720102334490) (lf 3277077) (lf 3277077))) (node (node (lf 123156108083344) (lf 1135006070465789980) (lf 123156108083344) (lf 123156108083344)) (node (lf 42336231399437) (lf 1008923972731666518) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608413863) (lf 8560009903114404757516) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342681) (lf 8191201135623248773156) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1646727) (lf 837764097751072812) (lf 1646727) (lf 1646727)) (node (lf 1433647) (lf 981879285223211052) (lf 1433647) (lf 1433647)) (node (lf 1098997070428668052) (lf 1130488178931875862) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 958515) (lf 999877188910448654) (lf 958515) (lf 958515))) (node (node (lf 1543675923) (lf 9060728886) (lf 1543675923) (lf 1543675923)) (node (lf 12416622761) (lf 1008905279020580916) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057755) (lf 1022438072698765348) (lf 68725987057755) (lf 68725987057755)) (node (lf 1121531563521802424) (lf 6936669408524805292054) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15944730714125) (lf 1117018060839911524) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931139) (lf 1035930177333149754) (lf 13758931139) (lf 13758931139)) (node (lf 6510288977) (lf 5460875833932270125068) (lf 6510288977) (lf 6510288977)) (node (lf 3227943) (lf 8191201130125690634266) (lf 3227943) (lf 3227943))) (node (node (lf 8412526037914533249156) (lf 1117004865827602460) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724033677) (lf 1117015861346893920) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016101) (lf 8191183108030599725068) (lf 16712016101) (lf 16712016101)) (node (lf 3539301) (lf 990900775847247920) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9597722763) (lf 95666437537838) (lf 9597722763) (lf 9597722763)) (node (lf 1369121227842846736) (lf 810743598894448686) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122609976631447) (lf 1130525562327777302) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056403) (lf 5903633724897170210836) (lf 2056403) (lf 2056403))) (node (node (lf 10182836931263069331460) (lf 963882479503720524) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9224218816401005428890) (lf 1026922976333217846) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305037) (lf 1130525563401519142) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703836) (lf 8191093041535610290198) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127663781805736280076) (lf 138547525828732) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4899528773) (lf 9298140910026889052236) (lf 4899528773) (lf 4899528773)) (node (lf 1013431976714764448) (lf 7969660049559096819724) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277113) (lf 8117306070738196004896) (lf 3277113) (lf 3277113))) (node (node (lf 2751782949) (lf 117656200593436) (lf 2751782949) (lf 2751782949)) (node (lf 52232104501263) (lf 1022408384273760268) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941707) (lf 5682263785514463297550) (lf 1941707) (lf 1941707)) (node (lf 3506547) (lf 8191345264005464424508) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335443) (lf 8925921308) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 783720901618548780) (lf 11745468587) (lf 11745468587)) (node (lf 6107619411) (lf 1130491476929937422) (lf 6107619411) (lf 6107619411)) (node (lf 1941709) (lf 8191029986742780477454) (lf 1941709) (lf 1941709))) (node (node (lf 918828891648401540) (lf 837768495663366196) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973740197) (lf 1116988373153202222) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272265) (lf 1130493677161185312) (lf 15101272265) (lf 15101272265)) (node (lf 2007269) (lf 8191075026037589147668) (lf 2007269) (lf 2007269))) (node (node (lf 3825475609) (lf 9060728910) (lf 3825475609) (lf 3825475609)) (node (lf 16980091061) (lf 1117018059967332406) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 1022424880169648188) (lf 6376087631) (lf 6376087631)) (node (lf 3178765) (lf 8191327228716233981974) (lf 3178765) (lf 3178765))) (node (node (lf 778263) (lf 1135002771930857500) (lf 778263) (lf 778263)) (node (lf 5302231115) (lf 1026943867054456910) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041039229124) (lf 7969687071156861091852) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490127) (lf 8191291205416773091360) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1171591) (lf 136348368306204) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 9150422824656682041388) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832836805) (lf 1022405086275698708) (lf 14832836805) (lf 14832836805)) (node (lf 1958063) (lf 7305631307199385174030) (lf 1958063) (lf 1958063))) (node (node (lf 5435957261) (lf 117656804573238) (lf 5435957261) (lf 5435957261)) (node (lf 3825655831) (lf 837768490630168628) (lf 3825655831) (lf 3825655831)) (node (lf 122610379350219) (lf 1044959918857977888) (lf 122610379350219) (lf 122610379350219)) (node (lf 8121032793) (lf 8117414150532183326740) (lf 8121032793) (lf 8121032793))) (node (node (lf 50031738724379) (lf 1135026961791287386) (lf 50031738724379) (lf 50031738724379)) (node (lf 12617973920) (lf 1135009369000886330) (lf 12617973920) (lf 12617973920)) (node (lf 53332690018385) (lf 1130525565549002822) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375389) (lf 8191102050933888303130) (lf 3375389) (lf 3375389))) (node (node (lf 12013838499) (lf 136347495350300) (lf 12013838499) (lf 12013838499)) (node (lf 51132727140365) (lf 9298167939321234718810) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076870067985174806694) (lf 7231862344203410636812) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473755) (lf 8191291207615796346916) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646725) (lf 981879285692973100) (lf 1646725) (lf 1646725)) (node (lf 3154436111) (lf 9150611975841031946284) (lf 3154436111) (lf 3154436111)) (node (lf 52232775721031) (lf 1130494776001740822) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 7305757407988951777294) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 981886982274367546) (lf 12013707411) (lf 12013707411)) (node (lf 136901614280857) (lf 9298167918430513791028) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725718605853) (lf 137999849750566) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 8191048005539336503318) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069837) (lf 125353386295396) (lf 51129237069837) (lf 51129237069837)) (node (lf 15369609413) (lf 963882476215320652) (lf 15369609413) (lf 15369609413)) (node (lf 123710025212121) (lf 6124958620587021942796) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440941) (lf 8191246166121964421146) (lf 3440941) (lf 3440941))) (node (node (lf 56628003282983) (lf 119852807864348) (lf 56628003282983) (lf 56628003282983)) (node (lf 130306960629957) (lf 1135032458879664228) (lf 130306960629957) (lf 130306960629957)) (node (lf 16712016073) (lf 8117414146134136815628) (lf 16712016073) (lf 16712016073)) (node (lf 3457383) (lf 8117459206319666413624) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10403045515) (lf 918829990421299246) (lf 10403045515) (lf 10403045515)) (node (lf 3959857203) (lf 1116988373153005614) (lf 3959857203) (lf 3959857203)) (node (lf 8191327264458147414166) (lf 1022407285701640218) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1728691) (lf 8191029990041315360788) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 1008918475777507404) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 102263037575222) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232520908) (lf 138001326243888) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 9335178535360133824700) (lf 999881586956959766) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 270363) (lf 918828887084204060) (lf 270363) (lf 270363)) (node (lf 5436416069) (lf 9298185946023162839116) (lf 5436416069) (lf 5436416069)) (node (lf 1859683) (lf 5682272791614206427148) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 936836688792387616) (lf 3473723) (lf 3473723))) (node (node (lf 3288670245) (lf 119855223881756) (lf 3288670245) (lf 3288670245)) (node (lf 1712209) (lf 1022424876948422668) (lf 1712209) (lf 1712209)) (node (lf 1958091) (lf 6789068429939049660430) (lf 1958091) (lf 1958091)) (node (lf 3219847) (lf 8117504250012521594950) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 1138821) (lf 3473789) (lf 8191345275000580702288) (lf 1138821)) (node (lf 7046897705) (lf 123153758814236) (lf 7046897705) (lf 7046897705)) (node (lf 12396644407632502259728) (lf 1022438071088152588) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056363) (lf 8117234003248553295886) (lf 2056363) (lf 2056363))) (node (node (lf 7453250302387237781643) (lf 1008901983103090734) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824099) (lf 7896044228741662457902) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 1130506870898262042) (lf 1777753) (lf 1777753)) (node (lf 8121131061) (lf 7674539170375017906196) (lf 8121131061) (lf 8121131061))) (node (node (lf 963853893275631750) (lf 1135019265209892940) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538661785629) (lf 112158642372662) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510338139) (lf 138003205521456) (lf 6510338139) (lf 6510338139)) (node (lf 8523817057) (lf 8117414151631694954518) (lf 8523817057) (lf 8523817057))) (node (node (lf 270351) (lf 1035922479140667420) (lf 270351) (lf 270351)) (node (lf 7047159881) (lf 981902372551442510) (lf 7047159881) (lf 7047159881)) (node (lf 1892579) (lf 7231799293808627335180) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 8191183119025716002848) (lf 3547567) (lf 3547567)))) (node (node (node (lf 172037) (lf 112159246352412) (lf 172037) (lf 172037)) (node (lf 12550791339) (lf 9150395803058917769260) (lf 12550791339) (lf 12550791339)) (node (lf 1728659) (lf 1022424877082640398) (lf 1728659) (lf 1728659)) (node (lf 16980484301) (lf 6789095451536813932558) (lf 16980484301) (lf 16980484301))) (node (node (lf 783705509597364358) (lf 1008905281637974068) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447573) (lf 9150566940944269787182) (lf 103916265447573) (lf 103916265447573)) (node (lf 136904298930329) (lf 1022420480244023328) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523800679) (lf 8117315071340380995604) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393367) (lf 1026938371710943318) (lf 12416393367) (lf 12416393367)) (node (lf 8523309111) (lf 1135043453861691446) (lf 8523309111) (lf 8523309111)) (node (lf 8523604047) (lf 1022425980218163268) (lf 8523604047) (lf 8523604047)) (node (lf 3326221) (lf 6789122479731647971354) (lf 3326221) (lf 3326221))) (node (node (lf 6509830173) (lf 98961281417244) (lf 6509830173) (lf 6509830173)) (node (lf 14698520779) (lf 136347898544206) (lf 14698520779) (lf 14698520779)) (node (lf 1892455) (lf 6789122472035066576908) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 6936723459416915230756) (lf 3342673) (lf 3342673)))) (node (node (node (lf 335897) (lf 9060728860) (lf 335897) (lf 335897)) (node (lf 103915460010125) (lf 918828890439909420) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443449493) (lf 1022424877485293588) (lf 16443449493) (lf 16443449493)) (node (lf 15973843176) (lf 8117306060842591354894) (lf 15973843176) (lf 15973843176))) (node (node (lf 10805715087) (lf 125353386082358) (lf 10805715087) (lf 10805715087)) (node (lf 1515577) (lf 7527109350565335220276) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 1022420480512458788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775456441) (lf 8117540251321749930004) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 119859250946194) (lf 1035951068658057312) (lf 119859250946194) (lf 119859250946194)) (node (lf 13356277955) (lf 9298140900131284402234) (lf 13356277955) (lf 13356277955)) (node (lf 6510338081) (lf 1044959922079203408) (lf 6510338081) (lf 6510338081)) (node (lf 3473695) (lf 8117396139432208695322) (lf 3473695) (lf 3473695))) (node (node (lf 55528894341157) (lf 1135009369000722460) (lf 55528894341157) (lf 55528894341157)) (node (lf 100344827939109294114947084) (lf 1035947769519194202) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257893) (lf 846753699786522636) (lf 15638257893) (lf 15638257893)) (node (lf 3318163) (lf 6936804525309719674918) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646745) (lf 1026915282100977708) (lf 1646745) (lf 1646745)) (node (lf 1071952929991475342) (lf 1116987274044571692) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038389123694614) (lf 1022425977131155478) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007251) (lf 8117459183229922230286) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 1035930177937129530) (lf 12013756563) (lf 12013756563)) (node (lf 94905178115550791936065562) (lf 9298276004821570879540) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12839366271999406604316) (lf 1022425978204897318) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2072827) (lf 6936696430122569564182) (lf 2072827) (lf 2072827))) (node (node (lf 33537319477261) (lf 1135043454599921784) (lf 33537319477261) (lf 33537319477261)) (node (lf 98531217821735768226848774) (lf 112158642389068) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025113761) (lf 5682263784414951669772) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211569) (lf 8191327230915257237530) (lf 3211569) (lf 3211569))) (node (node (lf 127005338443943) (lf 138546787237916) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707800064226900869260) (lf 1022398488668962828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811083) (lf 8117504218126684389388) (lf 811083) (lf 811083)) (node (lf 3506539) (lf 8191237177614407335996) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1138823) (lf 3309953) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 1135033558256893980) (lf 12416524453) (lf 12416524453)) (node (lf 15101206733) (lf 1044959917515800588) (lf 15101206733) (lf 15101206733)) (node (lf 7315693645) (lf 675618012652552206) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000833945388945089052676) (lf 1116988374025961518) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538930286613) (lf 9297996778346138517550) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900403601495359512) (lf 1022435873004388378) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980582645) (lf 720657307461222420) (lf 16980582645) (lf 16980582645))) (node (node (lf 1677910037) (lf 117656804573262) (lf 1677910037) (lf 1677910037)) (node (lf 11658617006051033448476) (lf 1117012562409111606) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 69825498701903) (lf 1022420481854636088) (lf 69825498701903) (lf 69825498701903)) (node (lf 3514795) (lf 8191237156723686408214) (lf 3514795) (lf 3514795))) (node (node (lf 221207) (lf 810743593928343580) (lf 221207) (lf 221207)) (node (lf 15638012103) (lf 1117010363385823310) (lf 15638012103) (lf 15638012103)) (node (lf 57731139018789) (lf 8191029985643268849676) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375437) (lf 8191201133424225517600) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1220741) (lf 117656804573212) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 1008900880973873196) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 1130522263255973902) (lf 14698569923) (lf 14698569923)) (node (lf 8523735143) (lf 7969687072256372719630) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187857) (lf 1135006071070359604) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 9298167915131978907694) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51133398278171) (lf 1022431475360464928) (lf 51133398278171) (lf 51133398278171)) (node (lf 7986798647) (lf 999880487445331988) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877013) (lf 117656804900950) (lf 14563877013) (lf 14563877013)) (node (lf 450607) (lf 8265060181606887161914) (lf 450607) (lf 450607)) (node (lf 123160269373654) (lf 1022439174357893188) (lf 123160269373654) (lf 123160269373654)) (node (lf 3178773) (lf 8117288053041151606810) (lf 3178773) (lf 3178773))) (node (node (lf 10625756950164750401552) (lf 1026919677798285340) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 981896882577490058) (lf 9298140915524447191126) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 108203214782563297027211302) (lf 7969714092754625363980) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227993) (lf 8117396144929766834212) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1187975) (lf 94566925910060) (lf 1187975) (lf 1187975)) (node (lf 1062952877763674252) (lf 8412679162496524402732) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1098999269854691524) (lf 1022439171136667668) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 15839592656) (lf 8191102044336818536462) (lf 15839592656) (lf 15839592656))) (node (node (lf 14027071633) (lf 138547391594550) (lf 14027071633) (lf 14027071633)) (node (lf 11511025036863824265240) (lf 837768495193604148) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956382669815962) (lf 1022431475628900388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136904835801273) (lf 6125012669280108625942) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143888236557) (lf 123154228822112) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953832472922519257092) (lf 1008908579568877626) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6510321745) (lf 1044959922616074328) (lf 6510321745) (lf 6510321745)) (node (lf 3195173) (lf 7674692296060883664922) (lf 3195173) (lf 3195173))) (node (node (lf 125906229502117) (lf 1008918473160097820) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082829) (lf 9298185957018279116896) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257833) (lf 6936804511016068513804) (lf 15638257833) (lf 15638257833)) (node (lf 3424613) (lf 936852081955274800) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1006739467) (lf 94566926499884) (lf 1006739467) (lf 1006739467)) (node (lf 11215841098488869093392) (lf 8264952088618760306734) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881943) (lf 1022438071759241238) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 8191327224318187470862) (lf 2023635) (lf 2023635))) (node (node (lf 83417800140907063963435012) (lf 102263507894330) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126003273486450858) (lf 963872580610506806) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14832853197) (lf 1130522264866586662) (lf 14832853197) (lf 14832853197)) (node (lf 8389369917) (lf 8191075027137100775446) (lf 8389369917) (lf 8389369917))) (node (node (lf 51129237020685) (lf 138546921832453) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575462789254) (lf 963882478899740748) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 123709622460577) (lf 6936642381429482881036) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473717) (lf 6125057710773940551712) (lf 3473717) (lf 3473717))) (node (node (lf 1035923583082487942) (lf 1035945568885194780) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 52232238784583) (lf 1022405085738827788) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958125) (lf 8191345237617185357836) (lf 1958125) (lf 1958125)) (node (lf 3359091) (lf 7969930291925018607676) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204363) (lf 98964972404764) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 138546921832476) (lf 3154485291) (lf 3154485291)) (node (lf 15101206673) (lf 1022401787338113038) (lf 15101206673) (lf 15101206673)) (node (lf 7315497005) (lf 7674521152677973508110) (lf 7315497005) (lf 7315497005))) (node (node (lf 774698310208405636) (lf 95666438127662) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93091568025198314593337364) (lf 8486421103894734667822) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711885015) (lf 1130525562596212762) (lf 16711885015) (lf 16711885015)) (node (lf 16980549861) (lf 7674566191972782178324) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214797333) (lf 136348368306254) (lf 2214797333) (lf 2214797333)) (node (lf 103916399665325) (lf 1117015860944044086) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451415) (lf 1022438074040942648) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 8117504223624242528278) (lf 3260681) (lf 3260681))) (node (node (lf 778267) (lf 1008901980485435420) (lf 778267) (lf 778267)) (node (lf 14564335817) (lf 1117012562409111630) (lf 14564335817) (lf 14564335817)) (node (lf 130307766132933) (lf 6789095450437302304780) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408207) (lf 8191246169420499304480) (lf 3408207) (lf 3408207)))) (node (node (node (lf 188423) (lf 125353251864604) (lf 188423) (lf 188423)) (node (lf 33538393350157) (lf 94566456148012) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564352149) (lf 1044959917650018318) (lf 14564352149) (lf 14564352149)) (node (lf 8523735087) (lf 6125039686479826386958) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957263) (lf 102263641554998) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424645268) (lf 9298276001523035996206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 104576584816600607743361050) (lf 1130524463487221792) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16577781975) (lf 8191183112428646236180) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 1026940570868416602) (lf 1269787) (lf 1269787)) (node (lf 12685090977) (lf 981886979388588090) (lf 12685090977) (lf 12685090977)) (node (lf 1843297) (lf 1022438074980466758) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 8117306067439661121562) (lf 3293461) (lf 3293461))) (node (node (lf 2617548835) (lf 98964502642716) (lf 2617548835) (lf 2617548835)) (node (lf 51132458688525) (lf 1026938371241181270) (lf 51132458688525) (lf 51132458688525)) (node (lf 131407143297191) (lf 6125057699778824273932) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359067) (lf 7674728330355460833316) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1187973) (lf 918828890909671468) (lf 1187973) (lf 1187973)) (node (lf 3288719399) (lf 8412724198492798189612) (lf 3288719399) (lf 3288719399)) (node (lf 1098999269451923604) (lf 1022405086409916438) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 974947) (lf 6936804512115580141582) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 918836587491065914) (lf 1812111379) (lf 1812111379)) (node (lf 12416622745) (lf 98964502855732) (lf 12416622745) (lf 12416622745)) (node (lf 53332555816989) (lf 1022439172210409508) (lf 53332555816989) (lf 53332555816989)) (node (lf 9187586568371679461560) (lf 7674539171474529533974) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 33537051025429) (lf 1135032459349426276) (lf 33537051025429) (lf 33537051025429)) (node (lf 15369543875) (lf 9298276008120105762874) (lf 15369543875) (lf 15369543875)) (node (lf 53332287299617) (lf 5534662810227242549260) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260711) (lf 8117450182627737239578) (lf 3260711) (lf 3260711))) (node (node (lf 8412526040113556504708) (lf 1135019264605519900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130306960662733) (lf 1135030259856408672) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638241481) (lf 8560117989505461846028) (lf 15638241481) (lf 15638241481)) (node (lf 3359079) (lf 990906273405468720) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10403029131) (lf 95666571755566) (lf 10403029131) (lf 10403029131)) (node (lf 1369121227708629008) (lf 837765192095285294) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 122609976533143) (lf 1044959918186889238) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056371) (lf 6936651393026784149524) (lf 2056371) (lf 2056371))) (node (node (lf 12147925139) (lf 981896877879017548) (lf 12147925139) (lf 12147925139)) (node (lf 1126002723126591642) (lf 1035930175722176566) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980386013) (lf 1044959919260631078) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703804) (lf 8117315072439892623382) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 85837127663780156267462668) (lf 810742494416699420) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5436416071) (lf 981896877409255500) (lf 5436416071) (lf 5436416071)) (node (lf 1013431976714698912) (lf 8117234002149041668108) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309881) (lf 8191093047033168429088) (lf 3309881) (lf 3309881))) (node (node (lf 3288670247) (lf 1008926169741606940) (lf 3288670247) (lf 3288670247)) (node (lf 100949364644900102929465414) (lf 124803965386764) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941675) (lf 5903624714399380570126) (lf 1941675) (lf 1941675)) (node (lf 3252619) (lf 8560289152679581302844) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597587) (lf 9060139036) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 6862999537914772619308) (lf 11611234467) (lf 11611234467)) (node (lf 6107586627) (lf 1022407284896333838) (lf 6107586627) (lf 6107586627)) (node (lf 1941677) (lf 5903651735997144842254) (lf 1941677) (lf 1941677))) (node (node (lf 1171471) (lf 918833288956182580) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 1135002771931119662) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711950553) (lf 1022408385615937568) (lf 16711950553) (lf 16711950553)) (node (lf 16443547829) (lf 8560009907512451268628) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972959257) (lf 981902375437156438) (lf 5972959257) (lf 5972959257)) (node (lf 16980091053) (lf 1135032458745249846) (lf 16980091053) (lf 16980091053)) (node (lf 8523604059) (lf 1022431477239513148) (lf 8523604059) (lf 8523604059)) (node (lf 3195149) (lf 8191345243114743496726) (lf 3195149) (lf 3195149))) (node (node (lf 778255) (lf 95665967710236) (lf 778255) (lf 778255)) (node (lf 6107537483) (lf 1135030259721961550) (lf 6107537483) (lf 6107537483)) (node (lf 9003074085041039229092) (lf 8117261023746805940236) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211601) (lf 8117540257918819696672) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1237127) (lf 138547391594524) (lf 1237127) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 9297996777246626889772) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16443482329) (lf 1022407285298987028) (lf 16443482329) (lf 16443482329)) (node (lf 16040911023) (lf 7674566188674247294990) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 119855693643830) (lf 3288604689) (lf 3288604689)) (node (lf 7986421815) (lf 1008905279020384308) (lf 7986421815) (lf 7986421815)) (node (lf 122610379350171) (lf 1022408385884373028) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121032761) (lf 8191201126827155750932) (lf 8121032761) (lf 8121032761))) (node (node (lf 6107389979) (lf 119855693938778) (lf 6107389979) (lf 6107389979)) (node (lf 1540256) (lf 102263037739066) (lf 1540256) (lf 1540256)) (node (lf 6510338137) (lf 1044959921408114758) (lf 6510338137) (lf 6510338137)) (node (lf 3473693) (lf 846761396367917082) (lf 3473693) (lf 3473693))) (node (node (lf 11476983971) (lf 138546787041308) (lf 11476983971) (lf 11476983971)) (node (lf 51132458639373) (lf 1008926171754922074) (lf 51132458639373) (lf 51132458639373)) (node (lf 1908841) (lf 7674584201973245181964) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 8191345250811324891172) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1253521) (lf 1008900883457245228) (lf 1253521) (lf 1253521)) (node (lf 96218744414351) (lf 9298185928430976794668) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232775720983) (lf 124804636475414) (lf 52232775720983) (lf 52232775720983)) (node (lf 111830139851395718072385586) (lf 7674692289463813898254) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161191059) (lf 1008908580038639674) (lf 14161191059) (lf 14161191059)) (node (lf 16711622825) (lf 1008905281033994292) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057741) (lf 1022418281623388198) (lf 68725987057741) (lf 68725987057741)) (node (lf 1024123) (lf 6051252714582900473878) (lf 1024123) (lf 1024123))) (node (node (lf 51131384569883) (lf 1135033558861054054) (lf 51131384569883) (lf 51131384569883)) (node (lf 8412634141899923931268) (lf 981896874993238092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025212113) (lf 6936615359831718608908) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457325) (lf 7969930273233320935450) (lf 3457325) (lf 3457325))) (node (node (lf 56628540153895) (lf 123151745400860) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793800333) (lf 1135033558391292006) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712016041) (lf 8191201122429109239820) (lf 16712016041) (lf 16712016041)) (node (lf 3506535) (lf 8117504242315940200504) (lf 3506535) (lf 3506535)))) (node (node (node (lf 11476787339) (lf 95666571952174) (lf 11476787339) (lf 11476787339)) (node (lf 3959873587) (lf 1135002771930923054) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 1022408385213284378) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056518695862450) (lf 5903651739295679725588) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5838921751) (lf 1026932874152804428) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860085) (lf 981896874993221686) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 124807723647024) (lf 1826911) (lf 1826911)) (node (lf 1040495) (lf 8117396137233185439766) (lf 1040495) (lf 1040495))) (node (node (lf 6375612443) (lf 94563234840604) (lf 6375612443) (lf 6375612443)) (node (lf 5973286981) (lf 1026932873683042380) (lf 5973286981) (lf 5973286981)) (node (lf 827491) (lf 5903633720499123699724) (lf 827491) (lf 827491)) (node (lf 3506491) (lf 990879885126139936) (lf 3506491) (lf 3506491))) (node (node (lf 3825541157) (lf 1026943867054456860) (lf 3825541157) (lf 3825541157)) (node (lf 53331750412365) (lf 1022425976460066828) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958059) (lf 6936642382528994508814) (lf 1958059) (lf 1958059)) (node (lf 3375485) (lf 8117540278809540624454) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p28859 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2caa476c6eb11a325d4476832711a12f3e13e827f15852f0e34687f38ff21fcc32f4ba58fee1eba394c7fb0e512e463d787f70e952df65a88bcd175214545dd4b5196a22e445d74b518a2e14845cc4ae186462caa565c79f12bb1ff438f4953864e238e1958a7e918f0c0c17f884c8f1f17ec86888ab0bf61e3c2ef8646915719ac2fd86630bba1914445c3970da11e3e67790cb12ba181c2fd86eb0c96191c2e586cf0f1e222c45580cd049e0b6446390d31595231e17f90e291570b64455903711c20bfc45448ab91c60bfc455488b8c0e17ec4ac903f19c62b8401e8953118e099c0f0888a95c319d4331903720c200cc22a4959819e0cfa3c7c3fd0dd21b7430386eb17ba2f0c5a8895712b22f6403582d90c5e033420b841315c2093c5e78ba516fa297c0ec85050742134c30b821905f633243c7823519f9439e067806a99df257486586630cd61b4c2ef85dd0bf6192c8738cef03460d0a873c95712b201ac0678342a1c72b8418289aea197257486550d3861228ea865c2e10cd6198c36a813306852576335866312ba1b5425190e312ba434c86585fb0c9633be331866b0da617742ef86d519de4396067834099df1ba486a89370e0a251424c856f0ac633bc65d50e3834625741a050d78bf6192a49bc937126a01aa677c5170a362e2a4a2c943128a01aa4aed0d32196436410985dd0b961b3c17090e50bf61bac325895d0e0a33bc86b88e1064e2312677c6eb082e438a4aec6070bf6257486a841701922f44134855903de2acc617825d19dd439617090d90bba084c86990cb0c0e17ec37583370c9643945a990d51642032419182691565439637486eb0e0a1c0465d90e3081e105c2af90d7196e24d426c88fea1c72d2c1938b1499bb308c12d8cdca1af0b8486a86eb206e435c471832b11154386249871780961c5c3d850dba1b61c5286fc383023e155c24990dd88121ebc86dc7f70f4143662fd8646a1af181c2fd905300d600f413647518fee1d4286ac95b12ba01aa869c5fb21a3175432350cf819201aa865c6eb16a2432c5ee50cd8dd21bac0a34149892e11fa0a3c149002e051a865c327163d2e4628d8b9088b318f4134445188a2199c22c4431a17e13343058431085e088c10f8022a1930a2414390888f031e043c387c0a0f31ba483c50778dce41da3d4c7f90f514036211900c8f3b1f243ce503b8dca04f426d903aa18f1e1c3c047dd8fda1f72862c321067d430e20e850109614306372813f0a0e12d283ec58120f942fe3008679099942f61b185aaa12b138430b808b205d1f8e1ca806a8f731ee43f19094a17716fc32250b9874e108c27784cca02b1bac80882f5202a0a1c144908ca16f1c5c02550118dd61824115822d20211dce3fb8772a16b1ecc3bbc7c70eed119620e8464a147125485150b3892a15d2858c5b50bc142be20790ad8c3a192a388c7110eb542ae09882e28df713dc37d47e58c7a192a37dc3150df51efe3f285ec8df71bac37d86f90bee1efa854c63d04c9422e1b18e6890031bac33e82870512422c26742f78dd6132433e82f68e1b1c3440042f38dd6089c17950a7844e182a852c35d07c5428e210847ea14319a433e84528f6f20343db509f80c6019c0da4ac195820ccc574509d81c2042a84dc61b0ded426621284270045120e37582f688fb120c337847c8b5f16042d750838c36420a84bc5870b1607aa84ac4b10cb217b23c7c3c720ea1e3c32c87e18e221f842f650938b8e191a848c6eb05e51efe33482ee8e1f1c3c3df508f90061ee2846c3ad21170eac011508987520e940115087803e051218cc3190c52092a842c5890b16008a3c9c7ed0f25408627c9020a0e741cc1e450558c564152841c6eb0d320c5437b5081844e09a283fc5850c4a415282cc31320b1406680c85eca0fb0d8c2d7507b8bda1ef43f687e4a0f31a6427886f4a0ef13dc34c86f4a0eb12c41e390738f6e20343c750718f6e20343ff4105815a02ac00b805f020941be0f4863f03d941b602081e90c7e4102835c02d20ca03ea834c2d100961dd438bc7eb0e2d419e1a3836a856f00c410481b903a90ab61568669056d419606f80dd0cfd418e14082ee88db159c325446988d211b433f5061805e04b4035505f8b0e16dc305505d8372074a82dc6a105614166104824aa0af32b41bb8caea0ab1bac110860aa0a70104105806aa0a3036c07d504f84060b3a826c0db025a03ea825c3a70c154126021838f00d5411e1238096a08b036c15480faa087025c04c862b0495025e01680968e9f1ff43a7503f808240fa820c209008206e40f6503f83da002c035478d8ff61e32205c40b00d540f636f87790efe1c4438787ff0f7e12cc25a86530bc61bc2814c6e5073e04f481487110ef21edc81dc2e70cba12da814c73d0f1e40a40ba50398dce188434b86f6a06f0b7c170806aa06b13ac24f8574a06720343bc50318dd2108c263502f87fe0e741e3500fa01e133a816c6eb04420c4c179501b8c2e406a2cac57f0d1a18442ca502b8dd60c5437b85f705dd40a62ad83c6a04f0a0415a50258b0a1672811c6e9074e1332810c6270df5407e16c82b0a03b16141ae85a4a037022c11f4595838e165280cc8030fc5405e13f82e6a02b133433e82f4a027022c0ba5011899a403e21784310045403627884c6a01714241ce836307ed) (ReplayFast.packedGroup 6 0x18f4113903f04c9342e195832311a5341e2c086330d5e341a44dc3271135341e0f085ac9a031c1446f4cf5805a00c417c8253118e2274184885299d304648344cb3805e00cc65947118e221de266eccdd06660cbc44b4cdd91a60cd443a48ab8b0e22aa669c221049933263cc8e84998315fc3e585930b7e191a65bcfad1de20b047d3475f8fda1d7a659c49f08a1328e0168033081e0fb2604c15518f12e467928e8f02aa3692455c5cb0d6622aa4afc5cb112718ec32347f18d261b4a3cdc7ed0f351e663ae8da902aa3ca23aec14d02c23662026c0330b3a255c2bf87990b7e172c4af875d0cca19ec30185f90f7222bc346804d18c221b44b88611038e1a9c31785930f9620343eb85ad03b60992026c75d0f32172c4af804d001600c402d889303d6233c60481e1197d1ee601780310f711d763cc85cb12be16fc019859d12ae016402b802f00622e443f8863d18c221b4325897119461d74457869505b20acc33886d5179f15bc0da475d8c5e1a9c37086110afe1a342c987cb0f9e1f4440687f90fda1de43eb875d0ede16b40ed8265042a089c475827d05f62f3a651c971005e00c40e388af05b20ab4467831118470c9c47547f18f32172c4af85bf006616744ab857f005e0134005803100b60f1444981eb0c66302446786af03c233042d687d70fb2203440187cb0fe2328c34a82d905660a046114ca38b96257c46786af0b7e00cc2ce89570afe00bc0168009001600c4457868d04f6164c32f8611083621b4126869308aa0884362828b0cfd2f3e173823f0532055441f4b918f32172c4af85bf006616744ab857f172218f4630886d0c2225c4353862f193a22bc34681c70b261f2c3e8880d0fda1f5c3b785ad03b60cfc1a0826505f20b1c1138295179e23aa64ec2d9068131a614a87d10fda1dba630c02d006230be10e824c97231e642e5804d0016016c44981eb185e1e642e5895f005e00b401888cf03c23a846db8b911edd31763e787f90eb930be4498c09805e00c460488af05b20ab4467831118470c8c4754c09806616744ab802d0062071c436824d044223ac19188ce97e317fc3254b9182c220fa597c1f519ed28e6611804a9233012c6118092915718ec2dd47998f3225c23edc6b509321b423ccc78f0f2f18f4323478f91260cc4467459d8b0a167236ec7db0ff21e622cec6910baa16721e2c3c5005a00c401990d90b9616fc3c788ab0dd21b7430386050bf61bac86b83fd049a2cbc20783eb09a21e5c473860d005e00c433b866314721ee616c82b28f2f15fc49e897111d6257c436894b12320864353862f0c2214141d087b910061e5c3ec83f90b5a027c12e81db04ce224a597c02f006619d433188cb00ae1062568c49708f528e6344857f0dba238c18481c70de21ebc2c948ed8fda1f42473c86f0e0a217a471c8b10e0a2292465c49f08a921fe29a85768e2b1fdc38a804a880f101c3fdd0db00951ebe3e787f910091e46093806a878b0f1486b473989461b52398c7fb0e71129e253806a8cd70fc4230890e878b238c86c85cb115621fc1e2866b0bf60104303803d04ce1bac39888e7111a0c8c46547318bf60104303803d04ce1bac398889910f60c9c43b4731808200f43758cdd03c2235419588b68cd719ac33190370da91c7e3fe8730878b22ac3c790d911c621fc1fe85cb0bbe16fc02780af019a033c20b80c908261aec33586630daa0b1c344860d0b1a15fc33a86070dd6302426886ef08a6113c076834d06be419c2c880210f9e1f443fc87ed0f221dbc1e28cb319462fc4654854b054e075464e824d14710f1607686ef058e1bac35d8553078a2cbc16c87af15a10f1637484d909ca2e5438f839d07891c7e38f8d07023e23b45c881ae8e3f03b416386070dd61c7c08f8d23054e07541268cd3147308d45118a390f5f09f414b471f804a06bc3a4874b0ffa1fdc38f87af11da30bc691806f054e02340ea823519a523b6374848d0926116c1bc88ec98131a24306857f0dba19d43318c5d1a96113c65b8c09023e15641a690670b2234e43e783790ff2124c40287af0de21fdc0b38c1498bb1ba427e48ed8a5623b469e4c2b94560bfc5204c2392ba1c4a60ac74b035d21fe43f80cf082e032424b86e90a5623b465d8c35182a060463a4c1580be013c084487f8d9e172c2ef86070bf64394253856309323324824803f007a01041338c231856318463a8c1518d209641fa887e985700f46748c2b18ba30d2674cc23008217ec303803d04ce33a462e8d1921a6342a62ec46318b933a602085fb0c0e00f41338d0121a6344a62ec6e9121e24bc28d89209847010401e803f184631746748cf508c60fd448750e58c0e17ec251806b007a0104133888721ca251c0f08cdc928f258c3828946a1cb230c38288d4a1c7136426a88fca1a70b0412c8876910f2264382888691db23b4868d0d10a02140c2828b92a1a343445d085151769434628b851b171123b637488ed177e432e5ca8521175523b6374850f0a132ec42848b9a8a1f142c2878b8691c743642ef88ab0bf6192c47188ec99fb04a40814cef84ea0b44671c7730ed133262538bd9882e01aa476c66b0cc61b5447690e500d604cc1a048e38bf6192c45588ed0c0e17ec4718269019240da471c6eb11c62f645ad8331151d2f6619383231575238e3758afb11c6)) (q (ReplayFast.packedGroup 6 0x742878c0c904d14396277842321e643941ae839b095204bc22b44f989f243c288bc421089d445610681e8853f419414f80faa2270c2c3785111a0f643b23c5c34f0f16012a887c6210d2e1bd2886c6850b210d6e311835b2049442e27886f88cbf1c3c32f510980fa029a883c0d9020543ee27a8570a11f03843efc12702051eae24b86d08f3b127c87d4467874210743ec87df211e1e743d584b907f60634233510584d209ac11281eca20704b407d5101844e0bba87fd0f5096943f603e80aca1cb188c87250fb8d261b4287cd06501f5402638c876b04e93f9636086bd1fc93f868048fe0a1ef13d42bd50f5a0e21bc2879c42309de0d7422750a58c464292878c6270de943be03e80a8a1db134c1cf87d6a1d713bc8185013834e404a874c6230d3a43961ae9024a1bf189c27986f48feb0ffc3fa50db8c4241da86cc6990df1435e06480aaa1871e6c3de50098d7e402285ec62709f61bd283ac41d09b241ae1cf84b0a0b313b4263504589d6131a821c3a1096140fe0708102a0771c643b58276a05314a421484c6a02f1834378500f842e1efa805c34706d93dde26d90289a4700ec81f4cf58076405a48cc025123110c6374843099bb1b8c83a4cd38b0a348a407c39f20752036095906a90071ba480747fd805a410a3fcc0c121bd1fde35690bc8feb18c480547ef8b023dda3f6c6e919b91fae0b28cf48ebb058c3ae42538c3e094a3f3c61f19a51f5e37190c2820b00fc08247cf844241623e6c12d208916462bf859081df009c07745ab8b0216aa0e4c02903910d3e015834e86a300ac1a84091804a0242046c0250119023e012808e812700940494101806e0402079c02701e5028e01a80a283cb00e40f241e38072078a07ac02701e9072e01481ca81e3009c078436580760d921b3c03b06cd16b62c085ac8f93200c3e647c7901a1f9a3d1c80d0fad1e263f587888eaf1fac3ab47538fd61d4a391c7eb0e451e1e3f587a28eab1fdc3aa47338fee1cca3b8c7870ee11d8e3c387628e871e1c3a147ab8f921eaa3cac7c90f291d063e487408f7f1fb43df476d8ff21db23e2c7f90f9d1e163c287c48f171e143c547b58f0a1ed23d3c7850f4d1e0e3e387828ed71f1c3b547598f8e1d623f4c7c7101d1f0e3fe87c28cbf1fd432f47e78fde197a2f6c7e90bd91c6e3f385ec80971c6c02547198e32012a389c71300950b9e37282e68de31b7c37844b58dc612d225cc6e3097112c637184b089671b8c25944b78dc612da2c9c57f0b253bc60218ef09d4300f47504cfd807e33f23dcc6950f71328e30e8ca2878b1b9c1e250d3843a116284dc6e7213541b6104906ca0df010483750678086419a18cc2210631427601f909ca0431b9c81050638dd6418a82ec20920b94136017904ca0a300bc828504780ee411a0f4c04103d107ae02081ea83db01040f641f1808207c21b6c04306d90dc6021837086d7010c1b5436980860da21b7c04306dd07be02081ee83a700c40e944cb8dd2132a264c6e90991133e37484ce898f1ba426344cd8dd21332806c6e920191be637386f8813700b404d4099805a02621a5c589069503ee01780fa815b00f405645bd8b0e16f2083c03f020d042e01f810a821300fc08440ab807a02aa053c03d014d02a601e80a8813b00b404e4103807e040a2cfc5850b3d168e2c285a28b77161c2dd45b98b0e16e20e8c03103a1076601881d883ab00c40ea41d78062075a1afc03306bd0bbe37582ee85e31bac17842f58dd60bd22d0c5850b4116962c285a48dfb1b9c37e46f78dce1bda37ac6e70de93dbe01e8f6e9a7b1b7c69e50b98dd242e22cec6190b39318630f8c60a17f1ba485f50978082425a824c49f0af540fe061901786ee101a7f7c4bf028d3e2e6bf8e7502aa3b327c4cfef1f1215547c54fef8ab615647f74f878c06180404390849eef18bc2d64f6f81923a82778c34906d53b06332866d0da13a8604080a89bc300f402082669b6f1a442ea86d09a97144c28f8bbc9a7b1b8c3708bcc9a73010c23e4d238b16180c0ea824c8e731a4c39c4d198d6a11fc33386d49a271ad43498d01892e1b5255ac6370c5e2ad2465c49708f91b6e21084548db31a4c46544a78db2198436d44a5894a129a67ac14d02c2367a66ec693084619fa660ccc102ca05a46bc4cc19d9205846f748e59eee3a741488f86913738cc70481551ac91f467978eed031a390a3bcc00f00220512257cec11eae05546f0404d80ba016c018802f00ae01640268cdd0f2e172c68984af05f233d43b7c2d9055912be66e87970b96013425786950f7219f43b7832d064a234a3b7c05d00b6015c02c8d1311de00bc01988cb1a0112be1e2805d00b6015c02c8cdd0f2e172c689804d0066167468c84af11c22314193895a895f015c02d80590f2e172c02e903f0c7a344c2df8265042a18243b787d111361a242bf86150dbe071c13e859319820c9c3e7880d11921fe43bc87ef0d4e2014173865f0de204dc257841b09a2133445f47d18d1215fc30a86df11a622c44b0827b0d5e071c2c98cc10f9e20343fc87790fde201480b865f0de204dc257841b09a2133449f476f8d1215fc30a863d113a239447788b5038e1a9c317827b0b2633043e8880d0fda1f5c3b785ad05760a5268cc05d00b6015c02c8cdd0f2e172c6898c6110a621bc193884e9a27) (ReplayFast.packedGroup 6 0xf6404c5279840207ec65f51bf870a0e046944a03a4f2280a4e9c71f237d27464e985c113a14a06007804f013133de154927a8aaf155c68681f719ed155e10281fb19b511ae1c6846a8a8315046588cb90a7a32ba2a0c5571a8215046a245578aae15146a64c959aa2054c64a527fa0a20144923527d8246036407d4cf587de33d2897c3ef225d49ee2c2858b249d49e62c28587140217044ff5277802e026293ac03b006e319a939c01701f549c633686790b0e16241b58480a4d749ac2ab85511a9149ae6a1854d1a81206e40d926aa4df16142c5821103a949b602b8061019a334a935ccaf0aaa32c2235c5870b1211ac1b6526984b209c240dc5590ab6350240bc817103601aa933c3d324cb0e441af52638426191a923c02f248d498666c8c510522346a92fc3d5089d497692e8c0702c2313292ec16502d22f9a92dd25b196a301c0b0814f189a48dc648525ba4b62fbc0a9816517da48dc5f3525b82d205740b78c79246e30f2924cd5302a6492292cc1ed04c9495609a925500d5495e15b8264a4ab083c1265253819a1062445c66d0cca0e6444552518a4e2e22927c20f03a9432e86890caa49b329464d82911879492e69d8d4d08c231ca924cc991aa605940b48c51181e491e06d924580ee4212858c38f21611c5e38b848aa48717bc2fb8268a37b04a48de50b1841a42c23c4c7890f614906253923f841607b291ec1b903a142f634c90bc9f8309747e0523b83aa0adc10885baa4730a1c11582eea04b04ac07d4f358b4a08448124ea59e6a36ec0aa8ea4a2af05048ab5237825e41427e9cddf1f6a08d47e95147819e451a91ac61d0826032c1f452339c8a06647775231818e4422400c67d100148be304822b045a200a916c0ff1e3d48ae2bc81b1036648a42ee864ca45340dc03585df094d489e2fe85f50c95489624b9168a317161c35b918aa44711541ef8452a31710848c55165a0ea13648b25221862a426a90fc99f06662642327d21f0c9b193c2f7864ca43f105c2b18415206e129a90ec5d50c32193a3fbc5810fed486e347909aa433049408352178cfa12ec26190110905485613d86b10f8d484e09381089003133c1d68800a42310a423d4c158e2a3052907c625049d483634990bca03b1a7480e50598a524162905c0bb04de0234904c95d0ecd40ae30d90769333171c31d8644932709ec3e3498f8d02264c4cb902b13321a24346899d131e13dc903c31d0df148161ca835ea05740ac4ce8621132641dc4cb52038b921b5a8fcc6190baa167c15484a6a057264c4cb86831336127c345898f0baa47e24c9c99f13261c1c4cd499393262664346898f0e0a267430d920293271c144ce86810c421bd42ce843d1b6e19c44c883272056264a901c70523022672900c35d0b3947fe0dc81e8a3fb166c22a51fb839e189412551f985b2129a8fbc421095147d61ae8456a3e7177c026806aa3e3033c5e746cb8d961b1433f51ef81ca038c33f51ed803a44e28f5c14322aa029a1f6c5ef0bfa0f9a1f2c3ed0bea0f928f4c28704560bd20f2c5a903c9479e093820b05c516c62d8836aa3cb17dc30483e8a3c7190c320860aa3c3058407851df81ae053407851dd8d9e0e6c2f091dd0b49165e1ca861d0b2d477636791db8c3217828ecc5690c9547061c791c09e2700ec01b8f1284e31c643b58270a3af0e3c1b750eb874e43aa8eac6610cde114a8e9c5ef0bfa0fa28e8c1330951473e1bd8714a39b0b5419c51cb8d361bf21edc3cf07b6182a8e4c1ff005200dc08990b6a38f12a434986b30cfd110e21a84430cfd165e2cb835ea38b039c33f51c381aa03c2152c2a501f516662cc81d4a38316d41b551bf81de000c04651bd88e2041a8ddc6cf05c546e603b8098a36f020c0a251b580de028a8d9c075018a02a28d8c079019a02628d7c20f03a546b626c84dd139d1f8e01987e2a35710a423f51a98d42426422a51a78f5e16428d2c6710cfa11fa805c3892015468e0db81c8a3430e74807519f819602728cec1250211466e06380aaa33301dc0a2519780fa05128cac0c501390a5e3b68296a3271c8c39a5191844e120a1e4c39f07911cf63db873c95972b2c048518f81c2041a8c6c1c3069a16928c5c6a10cfd46263149187863e1bda8c2c1c70d1a164a8c1c3132265460634d831d0ded45fe10e8268a2fb04fc173517b838e0a528bcc2e90cfd45de3b4877305a545d624c9168a2e71adc33f51718bce12c28aec68b0c2a45728b7c6b322c545b6188833ca2d70b6419e51698d6a458a889c68b2225459e2108480a2cb184c87a51638d2a0b6436a51618246040a8afc28105e9457618486f0a2b7160435787f2a2b30a04178500f8c72403a8abc22d212145561139120a2a71f1c3ff5151868e11528a7c2d90675407e34a901ea29b1824127514b8742028431c83f8a29304a4084514781960f9a8a2c20b03dd450e0308065036945062298451227f1a741af513d8842114a671cce304ed44ee14082b09e3b3c740c08e6ea27304940815137839e18942d2513584fa0b9a899c22105dd44c6140867ea25f1fec202512d80fe02b2895c221224144a6115822d2131449e03c8096a0b30e9c82c512589b612d2891c8090e8205d2890c31120c5403680685f520f1447e269813b202544761d3862306ba43cc2b183e2a237108c2275119837a))) (q (q (ReplayFast.packedGroup 6 0x8d47d953a38c0219fa9d0c38726214236141908ca73f04fc09c89fca6b7089c2419091050e0a249ad85fd075a0eac132804100454e760aa8db0a7370dfc98845b98d6616e29ccc6690ce21b5a9cbc39d0f7d4e560c68e70a727182412653918b02403a9c7c06903d54e36309839f078d4e2e8778268a4ef017c93b53898b0218c43df5387829e1d72233c36308ce1fda9c2c031005a094a9c1c139027e27ea9c0c01b003e050a2b9c3930ae5412e30e904a9f033af46ee81611f193c967c08f2503223b8a9bfc6170f7d4df6775819b1c814dee0b6816f1f190fbe1f78d22a6f3390c776819b1f454dde73a8e9d033637da9bac22105020c5c17a53739d5a3d040aa8dcaa6e33d1c7c2814f1ba54dbe1cf84b6a6db01e404c536b8f8e1f2a9b4c5ef0bfa0f8a2ddc6b30b75421e00d9086a6cf3ad47a381551ba54d9683d84b6a6c7033498a5361a1de098a9afc08500ee0fa217bc2f70c12132a9aecbcb174e14545dc535b8cfa0ba42665359803602a29abc287265a120a2d7c63106c6119c2d7522fa45e20042414f358b4a3cd40e85355873e17b43df90c70f7a203a9a9c077013502b687e80ad00fe0bd29a8c0d9020d423633e8285211a133a9a7c3ad00454d3621783ab098d41561d3905488171044205534b8c3e088412551e9a65a47a29a4c39f077212d29a2c60f0afe071c10b83070fc21d6c80d533d8b82341a99dc21d0c3e182a82cc42920b14cb600c801d028943fe1cf84d921fd4c6604583071b752f6620a8bd88ef71a343be877b11da1db42c986bf052947f610991fca56f048495b51f38bba47ca8e3c587238d0d3e1bf834e8f170dd43c552858be24a12233c51d08cd404e270901299bb0e7c66e435186f20d428fcc121268947761c3933a8d2b1a548fc516181b2458288ec21323b9439627a911c9fcb1a748724fe19fca3f82669c5f119a5439e01f90e6a4f3046493c4241817609022d9c20d0b654ace05b92b2a58b0eac98c43cf879e4b12948c1f5252149160169244a4c7187c93151e1822e47828f8c12b23e107960fd81e4a35b13548d652f786260cfa979c21125ed4b1e108933c8b3308442cc51a981ee46a2960c20f258146ee10991ba8ddf0e5437752ab841a4bca94bc56f258d468e0fa91a2a4db17c493651ff8be24a5a2d8c38f0b611fde31887f6933318644cc51b5816246d2879c69d21e51fbe35387ee8f9b00bc3e6514b80ea4aaa89bc20923fd1a7e34f9136878b17cc1e2506d837241b2833c38920cd4176018905c8f130a14996448d8a3a452a244c78105cd0d4608a834508c20d443c4848e80931224024848ca68f033404e45a38d3a168a97bc39525ed4d1636182d0a68700dc08a87148b3f1a442cf5341a17213d4298533f819243ba99ec59b03a94cee103933982421c5299bc0cd07b246e299ac5ef0bfe092a999c0850106182a998c69d261d4b4e06692d2812b0254011532f8e0626da996c28300454cae01081d2a653032420c52f58c3a182a1e0c613073e13641e050e7824a439a1a7d2f5069d44c63759130a64f1a3c27c5153a22609ec8a953258cce19bc36a53238b12161c33c866d08f64c861c5836a84d709ac5c9851d176109ae29185191735098e13585ff04c54c7e26584cd085214ca98ec5cb094d4c4e98983e2a637031c87753198036007c217814309994c5e065931580ee025a989c62b012e0f928e1c10f23854c4685b87b109214c3e30c859ea61b170416951c581d24712985c06f26154076311901ca61702c404741e3836e078a984c3db01314c1e06392cca60b1af424953038d86123a941c0cd25054c0606480a8a5ff0a4416952fd87364bea8d4c0170022002400e91a8a5f704cc95452f9850a416a2d9c5b30c7a07aa8fed1bb03aa16648fe52f78b36178297ac789091546ee09a91baa5e716d40f652f187160da2977c38f06d94bb60658098a5d7031c05452e98196025a973c3d508314b9691f8264a5c701c404752e1842601aa96fc42309994b762ea86190c8d4b6e1c68368a5b31c7c96bc749035d4b5603a80c501314b4e1ea8098a5a3108c26452cf80ee1ff28e7c03b239d4b36004801100d54b2e003800f00d54b261bb83ef0805274e4ae89d2a58f0e5c0678418a58b159c92952c381f61a4c832478b80760d143c552c1853a075295fc2130bc14af61539102a3bf045c8ef52bb854e413203cc07900f6182a95cc46f25594ade24990b5a16a0b4a377c59b06bd13a637784e8a47b082491e40f1804e03c295ac02702360e0c07852b380de0eec04852b18c3e192a957c4f721b14ab6094918ea557031404b52a9805a032c0354acb86fa02dc1dd806f1596101293cc0d7052203ba120c235012107e60fc9278847708ec2f282409de30e3c2da8ef0a54f15840da52a5825211bc08352a381c233f2950c421092e1a4c22a529f883218741f5475d8eba359c0a88d6ea53b1a6c34b81d4a30f18a43329186a51b4a340b3815117d94a6e2308c768f931f243ec529980fa4212922d28124894a5e301824ea52b19e43329293869a115293cc2bb059d46fe8df8d3106fa351a597d279165e3362948c293234503c685b873501e14a3e0628075014d4a36642814f17f54a2e018802d04a14a16301867b0b0a162c332824f0496491c942528980e20232943c4fb06bd4a1615881d4a507) (ReplayFast.packedGroup 6 0x161c10994caa99b488c1af54cb872a1782a64cc6110dd531e5f78ca1046a326aa62d1851565305e6298c17030231e2a61cc7d190208d45f64c09981230f2838d07129154ed667c94c31989497e2fc86790be219949da83d924bd530e11a8bf8998707fc1018cc2a98317e42f8864a8bc70e842f154bf8cda199436a54bd87aa0d7aa5dc5870b1211c41b654b98bf217c432354b794ce170453154b581b201d484254b397ba071c534429584fa0bfc14a5097841a425aa32c5870b125192a58c6790cca52be1c98452a3c3000c8f0529981c24a621b8c5870b1202841b18371185152b64b489710e12253aa55c39928f952a627790b9074e18741f183eb08264c52a53d4a70ab6156480154a79f3e15547cd4ae595d22b8c2e08ae4a94b285450685c11421528e2fb85ff0c8d528631e9080a19f0e5c8674f759eea3dfc11a8db0a93f02240bb549d86120c3440b549b90860c344b84297852e1bc2a4cc5dd0bbe01aa9a7c1470286108c00c934ea92f022c6d05495a00e39c41f890008b73172c2dc50198c2a4062a49c03f0086121225cc4eb25a10e8e1d184b8a923026404e861f00f14f5e30485f727ad29f6199833514f9523e283851317955106140944099df080c677426d83b609b2892c127231d1dfe1cf912487971dfc38784dd027a0e7c1e5548d84320c0437193f70c2e19649aa548b8c2a0c343785489a7d20d02a43d19d068152163828b16a9070c8c55c548187160db2a3fc423099d41f6356907ca7471ba49d184cea26b0bf409e91348bc7147425a43cb8e0212d21e1c3cb0bc60f0aa3ec5870b0a17829d2d3a50fc951ee403947991da46123bfc3030c2a08643bf880909ba04f4378865505cd4f1e2bf86e504324f1aa3bc0cf036951d61ab869d0c323cd2a39c21305c551c610881d284570a1c1158482a247448c8ae507d8c6241f25eac4e50c26444a58bcb1706662f52a37c077004551b618f90d8a8d71a84018802f0565142686885088cbb04fc8be865d096551a618286f0a8cf0c0c4c65465871e0daaa28c57f28a1518e09c82e6a8c31874207945f874e13b41f1545d86220bd2a2dc60907c551662888b9aa8af08fc05d823ca8ab455490f545386660cd453f54518c22403a9f8c63b0c3e4e149f8544f860228d2a26c62b07c5512e267856109992a3653e83271519406610b9018a893178432654478c3e4cd432544678d5a119aa22c51920e9510e31e904aa8830c44178543f8c3a429aa1ec49f0d261b52a1dc38d06d94b8603e814296ab0e649704af796aa0ccc57b543989b650de30b808b19b941162119044a86b020c13443eda3a610f41f6414988420522a19c10902061ad48f754318c3650be34786f4a85b04ac828542b8512120aa14cda702de3a427f2d0eb0b0a3f9423490f287931ef43c983c8a84f026c9a9822d05e9509600b805f01f5508e37190ed083a197aa10c30718d14f6e8ae8309038e4f6c40253c1a7820f1a821c41d0a2a410aa0fc137232150761bf838307815066270813d073e506425a854502e90f2626d83c8a837035407853b9873e1efa9bdc6112771429e37590a6a6af05849bd51f984564d5a825c6e92095439610391f89fcb3f9434e90e4a2e71ba48b951858c224612960c61b230106f60de92c0a2a71a2c8a95419873e134c1e34c698c2246140e38c68a7ab0bf41808a2a998333047d18e9d02de36ca9d6c3970831481e5e28999178d1fce1d3862709e64f522f4c7bb0f821fcc86385e905cd1a6e34d9206a3f718849d6469f811629322e3c31b039f1a7c0e791fb266a094c11192d3256116862e385a0a82f017c20c51cb863a472aa0ac5bf27e5504e1918a74a8230b54830540f868e0d7a904d20904dd501e350844f08a60d64a03540d88a6115c24e835ea72f184c9cb50e5a1ca43aa8c6d18d2035502e1c98456a813084c326540781f201aaa00c61f04a64cd4a0054058d32426aa01c21d0495442e34c910aa803092c8d892b0a7ff419c24053fd843a42a29f3c40f27cd4fee23f86b720cd4fe6210849508fa11fc33086b720ce11529fbc13d26df136c9b753f58c3641e29f9c61b0f2d4fc695886470b9e2f629f7d3e906854fb62fa85fd0c8d4fae17e8a72a7d3018402f82e2a7cf18743f253e5881e1932907c221241d4f8e35b847ea2e7161c8b953d5a7aa1bd29f0c0e302154f7e1548342a7bb187c32350938c76424a963c21f258d4f6e3b68294a0f718cc83d53d9826206d29ebc033005a0faa14bc297100945ce2149172a7ab199c2635263841e4cd493153d38b7e1e5a9e8c01d028545c640287ff0fe61edc8b853cfa3de042a9e5d3cb16994416131820d2209424e30c9092a79b410413253cb8e062d3a9bfc6e504320e749bf53c9841a07ba9e3c6110e354f1603b92eca7870c7481c46fd8c4e1bf23bdc1c70ef509b604f826ca7830ff432653bf8bfe093a9a7d34d269e131a9dec5c10fdd4eee30f824ea77317048c253b781364d4c03d84cca76b4d1c32553b38c361bd29d8c12326a11bf627986fca4a314949284b95a762149c28f8b94a7632efc28e8ba0a14f18f4853409180de02c4048533b8c7a4cea215c47f08fa10ac1b553af85d6182a4c9c16d1b211a963528992a75b00cc01885a4a757103c30e84ed27530e9c1f453a78b0218c41d087bea74b0ff41e34fb39bba)) (q (ReplayFast.packedGroup 6 0x322468d8bfd02aa33fc05d8d0f2511346e644918119fe46bc68d80d7198a1c7c0ab80ef051a0a4c93d8ccaa35f04c4a6080cd005a33143a7811b021e34ac632839720a6439c672820f19960cdc68e8233252146066558c89236605ec613512f82b205bc64491b917f9346e19b8d1c9a1f16142c5822f046a46bc6654cf38ac22f4a676c22f04e533169368cc499bf084c36794aa99b34afc6984cc599ca3314672876719fe07dc66c8d29018609d266ccce519fe07dc2fc860304ca1d9c86b8c27016a09d2662c25719fd32fe0618cfe984b116c2c3858908be118c695943b1a4d07ee01c81fb0e253086a5d8d2697c71104a6d4bd39a5e2c3638082ca95cb1a343458a5e95c702cc05f8c24916717e42f895028f1716142c3805d29f217821b8d4ff02f205ec60942cb86e222cc2fc86030be20c941978a910f160b2c12691b322fd0b2e16588b306e20cbc65f48b385960dc45e986030cf616142c582ef0626075c1978ae511662acc57193d324c12b962c582cb0b0a075c1b88bd30b7e4c8c58694f514e922ce5f18371065e180c33d848305de0c4c1658bd30bf216142c38c21057a3314a3588b314ea2b9463b929904d133161b882bd17c60cbc301867b0906162c165858505de0c4c0eb82c912d225b455c8a67038e31648b0929929f530862c582cb0b0a075c5e98587198a346c57281c7296d2f8e1b88bd30cda19945f182bd058a336466f4be386e20cbc1658bd30cda19945f18a7526461b4a5f1c371065e162c16585850cf6180c177831303ae120c5e98be3161a53d4991866d0cca1b5c9518c7697c72f4c336866529d11e2e2fc86030b0e4f32165c58b0bf216142f882cb0f160c6ca3886468f1754142c3858b03e20dc43c582bb057a316c01f8be3250a33825f1c32f06e11e2e2fc85f10c8e161ca82858b03e22f4c66f860322420dc4a7282cb17c61614a38831b29da343a165c5872a0a162c0f88bd30596337c1b8860322420c94a7142cb97a60dc4a5c85bf161a00a4332867b055e0c6c15986032242161c2c5950503e2180415e82bb03fe316c06c8123020e344c8c086c1059633b41cd8445088246f424a846f28fa33946788ce719e6336c030912f19d6106494f83b122961e2c05a8c20a25f00ec1ba80c3077244ba8c0d48316b13366a7886d297c717c48c0837119b22f8c1919187197f2f4c2c285870b16075ca8281f1185653d466282bb197d498668d9261057a49f463b53238bf2180ca794cd98cca17c418a86f697c719942f886f7230e0dc45e985850b0e162c5a98a4117c60aec18e81d7159e071c5868cbf27a607c25f1d1870be24604520858516a62f4c2c581d729d62b3a586ccc519b20aeca788cbe8afb19b433286d30daa04bca4c437197a617e42f8834106e2192c5e9866d0cca1b5409986d311a62354067949886e3161ca828a8117a60d0419d8b250bf217c459486470c9652ac06782110afa2f8ca808b2b0e122c6c2368b0901564c8c1b88b0c97c733143608cd08afb2ca42c38b250c660be42c28b210afa17c42b78b1b0e122cac8c383152a0242f483c8a3713822bf45f18b071626184410b9354aa0b17e430185f104ca540ea788646aa0316145909187063a28dc0e38ac4a8d751ac45854ff98ae063460d54fd805e162c2c4807d01b6008aa7dcbd30bf2180c2c38267208253c49e99260a9f317c402653d38be24f4aa7bd499297153d655981c7143953ce13294f18b0e162ca77c20d03d9519ea33830b05fa2d6aa33ca1705fe2722942c6650be24a14a3394ef060a0c0437b8a68a9df53bc50e830d25822aeaa77c6650cf617c48808a410dee5372a33c67b28ce2724880899ea8cf4a14a3386650be21bdc50b52858b0e19945e9867b055e4104158946b0bf2180c2f8858b0b12461c0e6824f250a0bd4a76826700ea03dc01154ed95762a44182899ea9d7071c66254e98b7e1b4aa73d247009e4c52a72c32329c72bdc0f08a90a9b715646954bd397a652e2a09d413195951961bd83791a9d499e2c2858924cd504e64f85a9197949b62c3858b247d47ce1b58d269a3f17c483b4c2ba8262b3a5e9d4db0bba1b3c2c3858b042607b4a328c2b17a6161c01f88d512c6226493881e1125e33b462d846119cd2f4ea6d85850b1217745e985f9215e0d7c2f8864b082e084c33c90610db12f4e5e98c2b8b0e162c10981ed0bf2180c1324bd3a9b61b3c2c3858b042607b416c82e124de2f4c68f8399185647cc2c28ab3112e2264936806b019e538a8f9c2e10d9e17c4332825d04ae539c6128337019e00f437b91f2985716142c394db05b249bc367858b042607b4301867b0be21994a728cbf066e1bdc177824b185633825e9c67b0b0a161c5e98bd115622c6c56f81e1197e0c8c0e38b4f2306296aa73cca10ab23412a72cced0ab2327a68fd4db05b249bc36786030cf616142f8866510360cdc37b82ef0496347c6158ccf0aaa334268fcd210aaa347aa71ccd10ab2326a936ca751132071c914926d1439536e10994daa9c35374534898d29bf0c1452054dda9ba2d6c18689c8a9bb0c0c1808a16a9b752aca6054d98ec608faa6bd2cb012d302660494d582c2053c61d54d3842652aaa5bc5850b0e52dc53054d18be217e432254b397fa0ef46944c2b985652cc5754c2b98560c241818acea99f005c88154cb8b0a) (ReplayFast.packedGroup 6 0x34742208337297d2d860008c4701de32ac0958d2916f20ac430086790be2199469684cd07c6113c06d873120a249142358c27239652cc69383f116c2138c5b240ef96f2000462386010cf217c40778d2d099a0f8c0b480db248a2ff2077cb790562000462384bf1912054468e80ef0f160004623866d0cca121c36a82a7184249f46324b758b0e162422d846125de349a3c5cc2519562dd43c58b1696eb2de465f803d0002311ca7e90bf1912309465582cb23662ff40a784f116e932fe61382b10a6630946558cbf198b06046324cbf984a32ac5bc82b10cf21994237844f097e05ec6444c258002311c09585f90b0a17c42c381b5213e450c06785e10c9130860008c4702f206046448731184d1e2e2a9878b1a592dd638387031409274e8d68b7513a527462c2858713a1273e2a88169139d2f8e6558bab825651da5bcc53105612dd626b84db16f1274e8d68a0509a6275a3abc7570ee926be06c92a4907704ac0da481987b24d1a3c5c00117c6311a29dc9fb09be27321f5c4e109c62dd2158c6010cf234bc1588d2d098e0fac64484ad0f162ff40ae853b13ed1e2e69782b11a5a0fac64484ad0c0219e42638001188e00bc33685f10b0e162c2c4878b007a01d48a592d50046461c1f180d918ca309440c9321090920665d589eb09c62eba3c5c3eb191234bc3a9c195184d0fae30086790562131c6978001188e19b41f58bfd248e00fca498c65184a434449043eb8002311c39880890ea618042f882b107d6309c6968d2f1a5252cc29c83f316c11d4e0008c470e62309c6978753019e062465547538ea60e5c30085f1056202241f584188ea70ac43a7c6790cca113a398c03d29f91cbe2c3858929010ac66978001188e19b433c85870b120ac4655812b213e06d40638c27032a066c1b58c8918ca036c220847b24311c8e095802f007e03647c380c70369170e06593d8856f047c07742b19a5e000c0bf8c8881df110469540038002311c017818503123194613803f25310006000878b0681000615880ef17fa032c00180010c0217c467991af1a5a0f8c89742b181de2ff406580ed0cf219940da81c982661152077c78b000600040aa8c8902c232ac07781c919ca05bc696816d1a3a33fc68885f90c06099412b82bb14f60b2c38087051a5e29fc18a8fee8393450c2c3858b03d903be001800102de34b40b08005995617e42f8856d0c95000e3c58d0f1a2100061588d290f16344408c800118ca03540028bfd039203bc65f800283931e2c68885850b160a34148828f1996347412381d6800b000463280d5006e0ac4694878b1a22046401385850b1602f400180ef051a0a44665926f03ae33fc8df822f2075000e06a80371a521e2c6888119004e161c2c4872f0e6a1cc485b8373237e0ddc693836d08b6040416094f119c900061588d290f16344408c8027007e170c3918735197e000461380350e261d3c0018ccb052249e40778c8901a600140e481fb17fa08d467f41fb8b161624016946e80070ac46948cbf004e170c3c58d110232000461380350e2625743918735007e17e42c285f10b16162401881fb051a03bc069800301ae008c644807717fa023411794710c9107ee3c58cff006a344408c80270b0a162c15b81d719ca08bc9344001856234a465f87230e6a170c01f878b1a22046401385850b1633fc0008ccb00624a6464480d701de0a3414782b724de075c68e8ce51a6208bc12381fb17fa257440a40018e461cd467f82b11a5232fc2e1803f0f16344408c8027052249e40778c890002001494c8713005a1d3c5fe823503911c8e1588d29197e009c1588d290b861e2c68881190e4642da39bd2d517f91c8e01c8ce50f1634442c28723056e332c14888188e4703b433d85870cca410415945c386e60e0c1bb8c211a550ac61588c8901ae1e2c68881190b860a3407787370eee03b433d86650566161c82081f919c9170e41d8ccb0562322406b878b1a2204642e180ef0e6a1c8c67f875317fa08d440a475381da19e43328753268e0f6422b47539076332c1588c8901ae1e2c68881190b8603bc39b87770e6a1d4c6878587045e072c8d18ce5136226bca788d30935f1e2c6888119261920ee1588c8901ae1e2c68881190b8603bc39b87771a1e49bc69886bf05a5205603880bb0119170e1588c890f1634446878119004e16142c3858b0b120a441478ccb1a3a075493781d7048e33fc0348d31045e2ff405d928910761c82158c78b1a220ac41468291199649bca5c42b18f1603b433d866505620acc6628ccb17fa180c2f88cff049a08d44bb42b1998a2ff468d878b1a22343c08c80270b0a161c2c582b124de075c15b8d31045e33944e980390e2626c42e189ae85634cfc613878b0cf603b433282b1102a32ac300902903323192814c0cf024a03840da9219062215b481481469a3702ec67f4cc581da19e43328cc49a1f080c67f4cc5a66e115a41dd1cf23e51e2e662895d298233fc8de8cab230202fc6878d1b0be21994a5c821329560e643c582e10dee0c5437a92cb259a052c25f8bd2902b061c99f8c268f1717e43018587042652ac1cc878b206e49b46f0883b103e33940f08814a4c308148e74d0f819a03245fe8c271a1e01bc04651bda982033c9ec91af8ace2f4a8c0cd1b298205840b28bfd266e34b268dccc512ba)))) (q (q (q (ReplayFast.packedGroup 6 0x6345f4478b831a31ba3c3c6790cca114c2f886010b0a16241af83e9019e27342c39067099a00cc873878b00d649c45a888bd1a6e352463784610f0e248409e88da917b01040af815d17f62fa45ff8c0317ea0a9c2308bf9058222f25a8c6790c02133401a8c8f17da322c6488c5306f200940588173022a11846428921054e0aac26b8c8318fa07fc38b49cd806619e42c2858900ce0194028805f02660d7ca03878a935f032c2fc85f1056e04ac23681b48f1719e4332835908a604ac96680fa8f0f180c33d945c8a83150400047538cca19e42294541a98201d62c28589072252f2002c075000a1504000807725a6032c04c87378bf242b22a0c0010c0219e42c285f10b1219942a094b106be114c1f4866b8ade12b2287c50f219515ce6a283f11a7515060008539a4ce5302242d24b090a117422f8c66890b34d42318c6c86cf04948c740f38de2201c47690bb0b2100160798075000219b433c8587197230f42be8caf20ce02dc1f98cad000a10f4658854108f611742bc8b88800b161c8338cad187a15f46578cb90c0219e42638cb502de14e45f7800503f6315c23185730b0e419c82b8c3d0cf219942298495093e0d9a0fdc03f03f500163368679000a245424281fb81c207ea2bec5850b120e44933835f196a0f5433540f380ea000433c85850b121994079839124ce0d7c22983d50afa30f465a866b82de2fba2bec563095b033c091c133036903ce03a80010b0e03cc8338123080b049481f41238cda19e42c285890cca048c1af84050902114c25f85610a59101630085f1087a15940998b6507d1048e33c866500c6019c1c992a708a503ce03a8035000216142c48c3d195e02dc0918393087a11ac95c835f196a415c6568c5707620fc408780d5194203cc3d0854f080503ce01385850b161ccc38a80f303e607f414681d519350d9e2c38b8d0b0a2e2c06a810f0b120d7c1d88b8f06ce170439a873b197a03cc08094cb059232921b3ccaf03bb1e1c2024123995e32c403a81dd000219b433c85850b0e19948338cad07e2048c0fd80e10902315c2308b8b171a0adc65e94130b822e3c93686d6856f19e42c285890cca0e54a664123995e161c0009067195a0fc403a8c3d0b0a16245f7816d02de32d4077928706be13d440d94d1173a2e7c2df860d0d12469c3784075800200cc33685850be21624332844501b6112c03a8123196232d465781dd210a491c9af8bef06be05cc1de83950712329c65e8cad25760fc465286d70d862d8a0eeccaf196200fc021872318ae19ac656412381b6112c30085850be21624095905101de0d7c1f4935f29ce44ac0a140ef872a534203ac44b088a16142c3858907220d7c1ea90670762103c01a85850b162eac6588bef196a32b403780b102e60de465392bb194a048403a8065024603e40ea8c57193652fc23091c928fa1ec49818cbc80eb2eac95d8ca502420de401290510556326c0ff87150e4209046504005a1960b2a001c3f307ea34ca000c6010cf217c40008c4701de000c696800500ea309c0ee8c8901b60adc69784c70afa32ac2b7849520ee34a41f183f3248a0b2ca598b5116be13744e542b783ba322403a8c27000a03bc2b292b9198a32aa0eec075184e001407781dd0aca05ec65541dd9a5e1d4c03ac00501de01d463281dd1a5e15946108caa83bb0adc00185f10c0207741f1803d0002311ca7e8c891a5a057439b42b7800634b401e8001188e53f464484ad0be218040ee83e30cf2133496a94b3139901d60ee8d29007a000462394fd191200140018d2d01de14dc01780d9135e4214697806d00ea2ff4a59815d017a023c39387a72592349c1c694ba83bb0014077856317a500163a7800381de00140008c470b0e16242208d2b00060dcc1bc91f280072d8464480ef03ba34a42af80031a5d07760008c4716c2322422082b707fa00046238731184e02cc69581a301de15e40ee8c2118c907760008c470e62309c01a80ef0a6e161c2c5803f0246463c923845b08ee2ff43c58d27004a1eb41f887170f1a1ca41b391b503e609540ee81eb19c92d8615b80ef0a6e00046238bd30abe15746948d2b070603045b08b791a2204b45ba8c6501b2122c22d810696eb2d8407785370926122c35e8b751a612de66958d29070603bc29b86c109252d8607785370002311c0178ba50e9606bc0a78bfd184205ec6328c27007e52d23c5c0ef0a6e16142c3804909161aec36086bd06e6336468842b780020adc62347238cda19e4158c03f00861202077c001188e15f4655812b05622de407784bf191206d406580c70e46309c0c68c648afb00046238c2122c23192077c0ef195600046238b790cf218042668731184e036c158866503023194952844e81df00046238b790cf218042668731184e34b407782b10be21994095844f036a11ac8f880cb228e349c69494b307e2272a077cb790002311c300867901de15f469684cd17c60004623816b02d234745fe94e7063649fa2bec78b16f20ac40008c470cda199425f8c890afa11045b08cab02a2347495e86d496c311043369163204915f61588b79097e3224077878b0002311c0178011002e4a0c5fe814f02b632ac68e80cf066e15f2077c001188e03bc655812b16c22d9606581b496c30ac45bc8b61097e32240008c4701de32ac3c58bfd02b6) (ReplayFast.packedGroup 6 0xd7c1d8844519be30f4652857d0232024c390873301ea0a34937924c81df16142c5822f28e2531a069c3132201028e2aa8b1680e7103c58b40058e0e27b2001c001000a01cc0e28001014603bc069844b088a161c83380030ae617c430085850b120d7c1f485f90ea5034e2c39067000615cc33c866501a6114c2b085850b12427c1af84ef0a610f7e0fb823704b2482a069c5850b120e4c39b835e81470004051867924ce199422980cf01a5028e00080750b0e419c04f803302560f7c01f80d901463e1a1efc0010b0a16241c8835f076201d42c3906707be1c849858bff07ea152460543df800211142c390670b0a16241c8835f00ea499c0198549081e12143008679098e19b424089eb13da140c69d8c0b07be35322a4c56717550f7e0588025174a04ac0678035013e17e430185f106f20f7c9a181dd18c633dc8298c5918b606dc2a4821304ce317c126806b046a0964425454998b61d5463b825d03c90f7e09580cf03e601ac0208557008e07cc1bc85850b0e178435d848f0926152c27341c58b0e419c33686790b0a162465683f107ea32bc65c839124ce01d41af8bef07620094058930b0e421ccc5d281c5088a32c41bc916118ae12042309343022a27bc0f9848f0b8a1aeca3e8cbc838b180433c8665187a114c8e1856318ae11bc95c84cd0a5501ce000807301e6248465640f3800216142c494c10722499c06787c306bd01ce00280010bf217c407981c507be191403985850b120e441af83b126161c7439491b5066a0b2a069c56f0f3d028e1b380cf0cda19e42a4407380ea033c9338361006a19b433c8c0f06f62fdc05a820500e6028c092836701a62f9c2a4c44508f6159c0da40d3824a033c33c866501da2f3c22940a380ea2fa40518be7021e506a051c07517d20e442228c0324e211844ed4073872201d40198bed117a2fb40398205016a0dec0678035013e00fc87381251f0e034c06c8be701e204645fc9053041e2fd45f98259036e028c0f287590e590f7e2a480b1016a0f7c03a8bf687bf16142c4839506be027c60083df139a20ac954820d0f0e1e2a2a4c5890b0a0e541af809f0a921cac037878b24ce033c3e1c40f0f3d1cae04f85490b0a16241ca835f0762028c396872b0ed62574047878b00ea2fdc13a88b303ee2fd23cfc9cd03691e2e2c28589072a0d7c2fc860318020f7c41589cd132a1e2c954478799d60964681454984ba095484b825b19b507761bc9338838b16142c48caf0722499c03a835f17de0ec4012806f0162023c390871d0e52028c12a81c5212e07720e2c035197a0dec0e28cb1088a30f42a48ca50232081c38a4549a4da077612e8c9e838b0dec01a86790cca121c8ee8453194a33dc64d82012686458462b40f3800a0ff40ee80f3000232d421e85850b1253441ca835f09ea206c4ef40f383ba0ff4002800101e607142a489cd019617e42f881b50aca1d4e4d786448a93180433c84c71aa227742a4875313b612544ef850505951d4e3008679098e27743c38d508a9335441b0866d0cf2352423d845d13b5071621e844b056e0ff4a6840f3800200140ee836107fa03cc0e2843d0a92158439ac4bf0a611526336867908f60d9c24289da838b16142fc86010be216242a440f38c02027c1fe8001105600cc2f88f870e6a03cc1f485c081e700041b0809f07fa20ac0198f870e6a19b433c86650cf603cc4bf80d3016e00d421e81c518061d4c9d1847b1a9a27744ed87878a2e0b2a3a9c5850b1615848a181d31a0a08d466841c5800210f40e285610aaa277a0e2c97f0b0a27841b0866d0cf2162c23d89db08ba313c95a81f3038a074c66b473586c219b433c844501b212044ed844b09cf35242308c6e88070c0c37840f38b0a27848c389e70d1218342fc85f123fe0be407941dd86ee001400084e7080607722e0c6790b0a162433294af06bd100e26886010bf20ff400085850be21624201854987d20d7c1ca864488070004268860107fa0ddc05b80350cf2032c2a484cd13ba1d4c20184d109aa1e1a201c9cd10560d6495481f3076220a42c389e30b0a278433c866513be100c3d087150e6a30ec2298119093e320c4f294cb0b82326239ac4450e6a323a3a9c9cb013a13648c389e68e6b032c01983b106b2100c95487a103e61d4438a93430242314c641927d19ee414c14682a718fa320463f8c850466468a2a4c0cb0e6e46e20eec0b70b0a162463c854903f6315c4159247187a1d4c1c9835f0762470c0ee87348ea713443a9454989a202dc1fe86010b0a17c42c483e917de0d7c03783bd011e0e4c3938cb10f4e152420144e78a9e139a3c5c20d04cd139e27384d10cf2180409b84cd0f16279c68f89de8f1713644ee44e786ee02dc201879f0f8604dc273813f0c0619ec24189c28f0f17c433286f513cd001604f80010c0219e4002878718f21e2c03a8caf11b632d4266815f02b2329c61e8921195a0fc409c813b06e22cdc188927c9243161c83348db80ea10f422582b729a11e2e63c8bef181205742258cb48f0f00142a080010a721e1c1ca839129a11e1e4e686010b0a17c42c4835f07d2033c5e785f10c0216142c4835f07d2033c4e6858720ce19e401a809f00661994229878700a607cc7c380d90f16323c5f68c8b18a60de401280b1022a118438b853703691e2e3c5815d117b)) (q (ReplayFast.packedGroup 6 0x3c2014c0030cf21994014845300da01c43938169029e059c6488d25257601cc036800300e206ac0d686790cca00042298587004a05a40a78d491aa6345c64883870d86081c3988c31006a012c85b87b50eea123c169828d20ce49f40e2407180da19e43328453000601c401280b902d2053c0b38d491922349408f8731257630c468b803500e6354c1c386c3040e4382039c00300da05a433c8665000203bc1c88453029e32443988c3100de059c69292bb1a2e02e42c2858906be0ec4a7885731a1233c46618cd504b208d4904824080e301b433c8665000203bc1c884530b0a16241af80290006161c6018c07023e054c0b58bed17f61cc495d8be517f200d405980710ae603cc66180730d7643841bc906717fd01ce20786c1162d01c65fc8c030cda199460786d70d8601ca036c6790cca0004077839108a616142c4835f0052000c100806d29e2104c0388c070a9a09dc0ee947d20c252fa0eec0010006301c2a68bf500722fdc0fb872b023e08440798c1506f224845ff4071800600a4077806d0e5653c410080250b7e000c08f8001072216142c4835f0be2161c332840f0dea419c0ee8559137627fc4ef8a0514021abc318860d0d1216443e587a30b5a1fdc2d581df06f21c5a036c5850b120004077839106be104c0018201023e16142c4800101de0e441af83b10cf2199422980290cda161c2c5872b00da07b493681f30dae1ce4399807124e2402c38e92750ea61cc439640718cca01b42c3858b03da019433c910708a501b610086790cca0004077839108a616142c4835f0052000c336806d17ee139c39c803d013e1b5c2e2906105b649f2036c557000600a43958201023e16142c4800101de0e441af83b10cf2199422980330b0e162c012916124e2402c38e81dd0e2624644ae822f011e4c2c036807109d2421407b80db03ae530a274c5850b16014c01e81d309d11cce68687331a111d4e012858512321c5411782350e4241749718c7c8e73303c60387338a9a103c501472d804a161438a89190e4208bc11a930b20ba307a273c6030bf2099c6038be517ea09642a6840f132d09de2078834840319e43328453000609dc6168181040109de33c866508a6000c3988277191d0ade10987e284ef05e4100d16118d907ae2fc86030b0e162c10581eb21e2414a077c0290006068c30085f107d209dc0778d4918060ef42bd89ce81df000c13b80c1000216142c485f1005218041f4835f07120e541b980670b8249ac08f80ef09161ec45d2874b04020adc273816902a605ac5ff8bed17f600ec82882ab0e59139e6038d37004a053c0b3803b1922349485b92bb040e345a15bc0c1035d080600180c1000216142c485f10c020fa41af839500aa00cc92481ae81df000c13b80010b0a16242f880290c020fa41af8389072a0dcc03480670b82116c10093b101dd08062f8860107d219b433282b7040e080427387330dae345c0b483bd13a22752399c5870b1633dc0f68b2e89cf2fcc67b8bf8856f116c273926b0b0a162c15b802501e633dc0ea8bf9051a1b0c95b44e7a6a249d215bc11f018249ac85b87b1260909de00085850b1217c4014860107d20d7c1c4839506e61704001926b1a8230046a38d33023e009405c803b056e09dc38b42b7840e080468a8cf7199d09de22d8461276231aa014c003000201d401480c1017e340a06cc0d91922053462640d982a6059461d409581b2054c0a88d24805300a404a800081b332440b58c84812b01d4a684029800219b41ca82b700520194096873928f900a6000858720ce000c13b811f0b0a1624000839506be0ec415b807524d602546998d370706036402981f3041a08449238ce7199a322c01c802902a6305204ac2770b0a1624000839506be0ec415b800300ea49ac0d1866d0cf2025427380d9191a07ec923848118d611842bd892489cf0de401d811f00a607cc108924718fa00a438b845b08c24ec4629409584ee0de401d8003023e16142c48001072a0d7c1d882b700ea49ac04a815302a2350c692857319aa00a406c81f30e2e116c9d884e681b351f435d87f8812b04dc1bc803b0006047c2c2858900020e541af83b100ea00cc2c587590ea651f435d8733007e036404a87e28ea707cc1088753199d1d661bc803b0006047c2c2858900020e541af83b10b0e10243fc87a10d762e942f092f3091607cc22d84610e2a4ec40148c5884ef1cdc13b8d348ea700a460a47379242000213bc001056e000c0d1807524d60e542c2858906be1cdc9238c8f1a820ec41bb84090f4a1dac0bd8c2d018a452c3f1822f03e609dc68247379a8200f40218c2d1a6a0fc42bd89148e671fe4646817918d51cb60798c0f1806301c5f9811f0a9a080438b45c597ca2fa439885c48e5702fc05c8bf68e4f300c2a68c068e3b519469a83871a7d17160bc8bec89d303cc93a8c37185a30c460f8be5182630a41c3811f0a9a080405c84610e2d077601d803919cd07162738d3681e700a40128bf281df353c94d8d3e8007000c00080f318365304a5c807517de00942c2858907220d7c1d89267196a032401e86790b0e199465080bb01de071465884530a961cc463c815d25121c84393878509d2329c8338cad007615cc64d81fd03ba32942bec21320c115ce155926e838b01d41c880ef17de328405d85850b12) (ReplayFast.packedGroup 6 0x1ac420e86e30d2600c442185411162154422b84fd0aaf0c743b74551927e1b8c019802f254224b420e88d30d6213a44a790ed0f761c3c40488430a8222c42a6c67d0f71150613d8bd512e207244ad85398afe2f0a274c033005e4a84496841d19661b6426884f509ee19f4421890912e2184c27493f726de507c47744e98e1e202488987b91161139e11b8faa891f13c422b446b9d3236bc0aa8f2c888f00bc0168cc8882343042f5865c8727184c87f4387832a063477743859c8a0644706437b8cfa115a1b6c6610cde115a1b0c67d08a90d3e334845485b712cc25a841d073e23ca13bce9b273a3cba130c62b0499097e6b78e93029e3a1212cc11d1d65092e47081c911d5090646788af05922592103c02d006207244ad8843038e08060458db883f7490c3f241e5923e148448841df83be145c28a891a83bf24b428d890c83bb00bc019849508a1072634b91fa838b0c7c10e8629251506de020803d04c506b62928527121d06ae28f8527122503ce079861d01e63c4c30c81ab038a3c6401c8ef9036e03cc30c905d1dea06b46c783bb10b208d477e41c580723be40db80f30c32417477a81ad1b1e3c4c1c58643281e3bf47908f0f046a163c43241b78c3e03ca0d6c0351c3a4b5430e80f283573c3c0d4c389281d03ce01a8e1d00723be47898c7518e603cc06481a904be09843058ef10c9106a601a8e1d01e6032403080391df23c4c0f785b70b6a192207ac2351de903ce01c8ef91e2631d401a8e1d01e6029c00d801900fe020482f938f06d503ce01a8e1d00723be47898c7518e6097c130860b1de2191a078c385201103be030806524e6025a06cd06f22fe07a2049c437088e19fa022c56f2981000e000834d0cf2199400194c1008a15b406c4045800602bc09180452982497c00180af024601d4a608003008a02bc000834d0cf219941ec8099002e4a5c22a80930256035e18d80fa81270ceca608003008a00041a686790c0617c4332809301ae0f6419b824b252e33dc22a40d78126035c00140d98ade113a06bc001069a19e430185f10cca0cdc1258cf708ad024e0018131298201140578001069a19e43328097268e003c00b83d908ae113c07d83972821023e1778146805300a400040038006011465080b52366306a014c34d0cca00a2022c045011e024c05d8003194202bc41d806c8127023c0578123008a02ec0018ca0811f011405d8003011e024c2b78ca0812702f40018caf0aca2c346a2408f808a023c05d8003194200041a686790cca15b4227408f808a02ec05e8d0280eb00041a6874e808b000c5f7804517fe01d40478c01016e024c5f2408f8ade023a049c04517fe01d404985870b12035c1c6849506d9035e000834d18162fa433c866503222fb439884548127000c5f78001069a19e4332846b0ac2113a047c72f071649c203ac04517fe000c5f785870b12427c1b5404597d2011403a808f03362f92047c0af21dd01d60c88bec80db4a54000404580da00041a28be900062fbc0228c0b00ea3004049808f0a6e15842b28c0718060ee4059c461069d024e000834d0cf219940e4408f80062fbc05781b480eb302c0018bef015e159c09183610cda19e4038c4810a6501b60368be5016a2fda036cbe90e62063c5f640298cf2115a001c72b23662b8a000c075000200a421e8003088a17041d8806d0a82301c06b8c910be218041f480710a8e354499f92b918620604637407581b201c6001806d022e009c0008029087a11142e083b1298201d4395925d011e1cdc04987490e9601c45fb926117fd024e00180010052111421e94c100ea4974395806d022e06ba047c003000200a4222843d298201d492e872b00da045c049808f25ae000c0008029088a10f492e872b00da045c2e083b10e3e01c407a8bf9051a0a449378bf2811f000c0008029088a10f4a60807524ba1cac03681170b820ec40474093800600040148445087a530403a925d0e5601b408b85c10762337c047cc0f25ae01c64ae871f23c2023a036c0010b0e419c0018001005211142f8843d0b821804624806d07d2024c03881fb187201dc1d88c43017e312c1bb8c4d0aa210243d2876b0302304406280a7229609546764093800200a421e84450b820ec40018c43017e31240368c4b06ee31342a884090f4e1d342f8860107d206bc0888c3903f605f461d406d800600040148445188602fc21e85c1076216142c5807524ba2f9c0368c5119be311408e80b3035e1d244ae8093045e08d4a388c3e80db0004014844500ea2f9c0128003087a497401d8c43017e17041d88393006617e43018587040a0dec0368c45026a07ac0778c41019210442d4826718224c2c12c8721155a06a438a406d800200a42228c43040a01d45f38025000610f492e80bf0b820ec408e91cf0e424c2c0368c11267e30ea077c00100521114621807517ce000c21e925d072600cc30185f10b0e04d48298c410b5203bc608803d219e49541078c3f046a261a077c001005211141c981350066414c62085a917ce000c21e925d188617041d885f90c06161c04f930b04b2099c390888d0eaa01ac0f2820f036e30fa06cc5530005035e05c91df232601b2059c001005210f422280030aa63132039d2d901e901c60008029087a111406c80028053000429c802880db053c971404b81ae))) (q (q (ReplayFast.packedGroup 6 0x23ec04584e5064e237c8aa86f504f6071c35293da8297001c0e28033001a00bc9508207029607740ef90bd091e155c44f85511146228420e943907fa16b20efc1dd000e081c36b88af22aa308a0eec14b000e071402c80090066003401792a1020e1a4c103802d00620774211848f08ae1b5c49584ef120e197404581c701fe36020eec14b000e00cc006802f2542081c0ee86d7009a1aac13d861d0d6107761038033001a00bc95080070aa207140168031217a134c2bf868d038e077445d88b9118222fc354931928460c5413e88b483bb001c1038033001a00bc950855109a6071c85e81c50d26077c20d845709a20b6c3e281dc85b7081c3dd832704820b6c20e813711b20c541794241805a00c447b88dd062a4c620efc27b040e1aac0038033001a00bc950855109a61a342bf86e10f8e1f2c0eed4152309052e0038c610066003401792a1040e21b442f884f10b6072485e848f0aae1aac431885710ba21342bf868d04f6508a003c00d0d2600cc01792a1040e32cc24f86d90d0a0f2c27a84d1083619f433786d10b7e001c467892b127a241c1cf851709621ef4476814b10da4e141898c22829700343dc88af230a1972003c00d093e1a4c019802f0db219bc36885bf0cfa1ee420d8cb309a213d41e581c52542081c00382e5044e440424182f9026e077c0a581dd1142227c12088a30d1245920eec6150066444c40387ff11da1edc8c284b30b3a24d20a5cc61040e1b8442781dd109a1aac2bf860d22a5001e0e2800d006600bc36c867d0f72318434983cb0d0a0024003814b0a160c840068033005e1a4c1e58cb3038a016400492a1020e081c223856103be15ce784818f1ea9111e017802d088e1e64749802f005a4e1a285c30d0d0d07160068693006600bc95082070dc2016402b805b00ba207441681c5106632cc24f86d90d0a0f2c27a84d1083619f4337883f106220943dc86d1073e145c40b84b104f61a2c2e587bb22b620e20e2c033001a00bc950882d0d26081c382850b107e42f424784d3213607142b9882510620c54408883921da0e7c410862f0e1e4f1a37ac8e3115d1ac635889068daf233c38288c08d6324ac32e894b127a15fc34694228d4b0af46c04557805e00c42ab44d3801a1a1424790bd039200cc01792a100b2015c02d805d124e23fc49b894303ba1074269863d0c3620dc32583fd286d1a1e17c9385118e214a342c4f719651976019859d12ad077600680330b3a0772120c00d0066167412045b78d66172c36845ad8c361f922b9c5cb27e515462a889230a0a247a2a8c50b0a2e24c2120c8a922aa23820eecc6110c500362b9800d0d0a16b434e81dd12ae071c35085b7107e022c02c802d0062016c17182411b7109a6134906f04c5003632e85510b160f2c2b981dd040e00343708685127a24ac20e86b1115e1a1c2d489570afe46143e586a5119d1ac6103915511d60c9c4674685801a1c0c103465d8b7e15442c583cb0ae6077400685b7040e1c0c49e892b0a2e107432683fd287220fa2c5c02f0066108424a84548ae70774103800d18c21c0c43643cb805e00cc21184eb08ad08c621184eb099907768158550801b154481585b70aa2081c4b28c610b5221a42e2800d125207741e584eb127100364aa86890dc2190c49c8423122e18d429084eb12aa1a242bf8613076200bc006803100661144a0686a1115a071c2b9858b0de23ea44038231272d190e28b91648b8b0c3441e43cb8b6e259426c82070b5225543448c6110d21544017802d006200cc210849508aa19a4350883d115a0f2c045948b038e23a440387ff1b7a089c3c987b709064e343808137269116de2a885b70b83079448145b78aa216dc0f2c4f51945077e0ef81e48b6f081c381902b120d16b63508699115d15462d68551040e13a434c848f0b6e2c5c4818939107a183c84d918905f20c5443488e9011608647bb45b7840e00b4004800700621c1c47d89311066318484d92c110be0c54452808b11be052c0e3813d1b2516b610384e90392250c38389548aa3081c2a0d0bd09d313a43818707129513a658b870512c9081e31e85a912b6081c3508699116225c42d684e91212150426c893e89d313441658551194624fc26a894e840f13a410389090b6e170427a94ac8b830164017803300ba114422b8ca323ed16de02c802f0066017481584fb08a247dc22b4207a99213a44b4805900b616dc4b888d3258222c417182c9040d16de2d4895b0a8224fc26c85ad1162532430884e912d21a148aa88ef0606100c10c87ff0f6e40cc40788428b5b13a44b485a912b61a14a6488d304f60b249ed45a9806200cc34e86190b49154627793d72095150624789710846532401780330a8213ac22b86a11162071c2a888428b1700c401983bf077a3ee42b18fb68ae700b401880331b8236f46e183b90ac636fa2a8c02d006213940458dc0891f108c01780330d32123a2a0c94f09d21c244b444e9805e00cc34984e908461b6422b894f09a213c427789711086242430994c90b3a022ca4d895b0d121bc44038793205e246a274c93f11a615044848031203a256c2bf8033005e4a8449686b109d2253c280841d0dc648344b884d50d121834421915311621ee48aa827911de45c4a344541927e00cc01792a1125a13a44a790ed0e1e20243dd83b111a6) (ReplayFast.packedGroup 6 0x242c1ff803d09be39ac0508899063318f43f285f71bc106ae2ab81dd123a254428881ab074e4c7c18c89750b5213a429984c30b3d0c660278011001e1a3c31386fd06324ea22d4c95109c6211a2abc1dd12a225b42ab870912e9155e9fa81aa83bb06ac2ab87050e0e07749fa896683bb155c38281ab03ba16a43f285ab866a22522d4c1ab0bea108c2cf8533098d0776008800f0d1e50bc37c85f5062a07722d0c6610cce120218cd04702860c6404b459f808600fc24b858b8d6a12022abc333118515462f785f704c915366c383bd1e1514e601e803f0a17061c0c18e1c8a07010c01e8f9d1c8a0fc47cb41ab80a2013c0da85310a0606ac2818051009e004c02980550a1624cc48a84e90a9a2534a36869b221e14e443081d3114e25140e38fbc8a9b010c020803d007e1c0c87189490c3a22ac3f288cb128e221c49280a1211514e6028804f0086004c01e805300aa51b434d910f10c2074c4538945038e3eec1f88e488a1700f401f850b200e156c9bc450392a2250448e850309d2142e2a9854f1f3913a6021803d2929134e87690c30fe90ace35082b2891f11bc8a44447824e040c084847923dd106e2e7889287ef001c81b43819ede02ac054841900fe18f497a42db800e2d52167d09f09510ad60168a131792136c5c0402d805a139426c89f8852b046414882ce850b4b4c9418450849701dc25f81448483108435a8ad0847b1bac140918a840f16ac36e83f684031a4c22941e59ca6095c72641c983922f5c2708a168393137c2728a0680bb1ad434987aa80b745fc131906d2669012e17d821904fa071c3468611100e20143ff88ed0ebe1db48198595047a515c11f829505320b9c1c0820302aa0464025405984f60b2410340578d420a1415a404d844e0992019c62904a6093c0dd81d4806318642ea859e805f001c01f8790805b275426e8b72801317343224007805e001c44b8d0b001200bc4774009888e0022005c60907cd002600481c9009a187c30e80330b3a0904017800700b2015c005805b00ba07a4455889712e221bc86a890904962582004c2410012016402d82db06260b8c2d4802f00b2015c016803100b601744b488d310de210c86a81e50592071c100890883cb072401781e485b700bc0038897005e342c4774241805e22c2004c02f001222c40e4802d0062094c017824112e200bc184886e84830724026861d00661674016803104a6001c005805b03d222ac12088cf10ea213c46288b91192092e36f82170c660eca120c02d0062094c017886f00b600cc2ce802f00b2015c02e90d500b6001c00581e9115600bc01881c71f4e225c0f08960801300b401882530392001c02c80090016016c12088ad10d2259418481e905c623342d48955038e040c65b4241805e22c4016803104a600bc120886e83cb0794a564241839200bc4b88309000e225c02c8057001600c402d805d03d2234c17182c91f5a3f1c0e381e121aa0b6c4b0421b82c205346ca42078d1a45ea0e4c02f258222c420d886f217a242442181c9005e256c0e38611000e225c10b902b129e00b4018808b060e4c6411f83150eb61d8424788ef0f6e1d043ca9419127d052e3719354805f00bc10380070f1d00be2698241005e106c408814b10d21c1c815885e8297081c20d814b0c1e15fc31b86e124360be418a885304364d54247885c848300bc10b81c9040e1a6424784d30c2e090441b89352056426c045894305f20c547bb824a89a742f434c802f21360c5419588d684831a64017824121360c541958820848318442bf848f0d3200bc10b86370dc20904269839f0f7e1ef4a4692c124422272269d2c11145090685e848f0c6e1b840e39345073e0cac120402f8392001c017803311124b042bf88730d1a40ac4428707111e486c18a887904fa155c24792a1217a220c440942310f9106e18f938487970a4c1488dce876f1a8481343b58d1e4622103c50b076a16a435087030dda0edc2748955040e162c1e586890b8a24a43218938876f1c1437683b70dae111c19388de876f00cc017854d0db10ed638287030a16001c01780330a7216a41db83b510e62124447888506121a4c95083cb0aa10ede38186ed0c3e013426943b58e0a1c0c02c8057005e00cc02d805d076a213445688a50d264a841e588a1293a190c45143b58e0a1c0c30986e1005e00cc1da886310d2217c2bf92a119661b6442d84d11022106c3549153109d0ed631b87050e061b8402c8057005e00cc02d805d042e0c241d9895512861a4c95083cb124e190c49b43b38612184c2bf81c7076e16541d9915d100e1d7c1da87be87670ecc1df94d90bd90ede18486130f961f543e287e10ec6201411f83b722b90ed61da823e8a731a2434585388aaf001c01780330d461aa444792a11101154644086431105150631d85b88a17142c00386ed0a82013430e833110f91506381890303ca1502285c6ed0a161c0c2e084e88a7316a4454450b8dda013430e88b889a7001c447802d00621f9c19588e885b7186416d4447805e00c43508311204d0b6e01880330b41081e016803110d20c6c12941df84f614e20eec143263d071635082d90da5052e43681c910c500368ae87af0b29001e02c80090066003401792a1020e081c0168031038a001c630814b11ce1bb438286d70b3a01344a1861d0d12)) (q (ReplayFast.packedGroup 6 0x17cc32546e78dd61b9c3828707078a2d5a421c50728b120fe2f8860107cd20f641e8fcd03fa3eba41ec1ff04063ea241cc1ff25fd20de19a833314f11d7612f81670eb920ce35b8480906338ec794818d1dcd1e660ab815b1ad1097e3cc825e8fdf064c0be818f1c190e1e1c2838702f205fc70e47e78fce1fba1c2c831070e0e12418ce1f1d9a066c798482d86aa008a411c823065a20a619289c0904b0ca4192899090470a04410c9b90666272240ec8230606210240dc131019e0b6a259c41d0a3212ca312c21d0b0a18943054749807a1d2240bc1bb03a1205608d811f02423a42408c07d2869166e2cd932b0ddd0da6063935906d1203e066839125cd200e98b80db02564144895875a900347bc90c438782f60e1a0e0c1c103d91fe69a980d08feb03f43e88179030238c23f7cf310ab63d8a3f3c5430a8e3caa07ac0f51df91f867a48e8d05223ce23e9c153029a3b22278c4f120f217d496f47c7a64a11523e2cf5f0ab63cb23e1c7c31ae602ec75547c3817a030c6b547bf9af237541488dc28f771eec6f78d7902b236823ddc7bb1ed205bc74647bb82aa057476446a78082083403546a38d461a9a3dcc16d02ce3a72273c289028908e67e984e7046608e46e644e789ce370a3d4c51f0a4e27723cac5170a36276a3c2c55b0ab240123b7c331243d1b866ef8ebf02c23e3a346c32d0d19163e2c7864282931ad40a446a79f6208d46ec414b8602052a346c68d1635142628985088d1b0c945a7462f86660cd4535432b8656143e5a78b1b06462ac2195c32b15120cc4579432b86560c9c53d450586520cd457e44d395220ccc53b44b1a47a0992232c5110a1a2e4a1dac51324a109fe868827e85873b740c08e3284ff143c2848bbe8297086430b814a83bf0ed413f832d04fe4fd490d831503be08561998af083bf09fc90d83150f0a2bdc31785810dc242f4815943109a24b0430d81df15e62af44dc8aed073e185c10a805d09a62bbc10b9110842b185c04585bf0baa2bd48c293450fa629dc3ca93a483bf09fc90d83150f0a2bdc35385810dc242f4815943109a20be4960861b0662134c2df85d5058610740ef8b31158e1a348c2827b26d5077e20e85170d4e1b841cf821509622b245a581df0f750b0e2ea85bf0f722a1c3c78a8b1a2609ec1638556842b141430b83310c5e1a9c2c0841d21da1ef43dd87dd0ede1ea43f7821503b60b14161846528461554a1c90a9131d134e90d83150f0a2bdc85e902b0c3601743cb8a89150e2a0c2698a8484ff42f49fa902b24360c5417c92c10c361e1413f8b35169e2bdc5678afd16920e7c30b85810d5e09ec37187bf00ba1e5c5a08a9121da085c83d47bf8b7e17545a985570d1a0b1ca118d13168109fe9fa827f09130c94589427f843242f4815921b062a0be4960861b0f0a09fc58389c1164a185c2c0814b0c622c2213fc21904fe0c8c3df805d0f2e2a94558899f09122a6a3dfc323043216fc2ea87b90f1e267c54d8ab3038e461462e901a8f73177431e87e5265244121dad21b062a0ed43dc8a41064a28da3dcd21b062a0ed4196833314591ebe20790f68df70a0c0e9464394c228c43218a5d064e1c0c3838a3b14be1bec52b4643946229843d78a5f0e0a190c52b47b1836606c43dc87390ade1932321ca310f5e1ec451d8a5f10ce127c3dc89850c860be4185833d05b228923dcc1b303621c7c39c84150c99190e24f8a5f10ce1ed42bd857909d613d427f8a511486190c16c8a2515ca1eae09d83928c872984689833d149e0c443d586428f6b105c20a83f706811ec61968a608f5f486c18a8a3b064e29823d5c68b1449113e33f844f069a00023d3d1cd03a51e8637193648f3f084410982b28f23502c229478f98560c9c1988a6c80f301e4984478b804a02ec85b4789818610221e8c5f50bfa0f4403c92ec81e3081407847878ce21ba430790e90d8a43ca38dc2170e351e1630d895e8eeb1b9c31d861b0c150f0e04587930ebe46341e14489a1da04f4244476f8dc64ee23b1c3a506951d86358834a8eb701dc0a1475987ee344a3aac4990d6a36da3a9c0db028507de05d81f7147220523a7c9d307d62ef20f5c115023639ea003c00703d51d3600394f68e93001c8674739800e526239bc007245d1cce003934e8e63001c9ad440b800e102a397c00721191cb60038bd88e57001c8734727800e1e22390c00724551c7e00392288e3b001c90b464f800e193a38ac00722511c4e00388008dfb001c66944a5800e129237cc00721911bd600390108863001c21846dd800e405236bc00721111ac600390988d57001c4014023800e008a035c00700d5119e54b8a9308ce2a52354c3bb1b191a9633886d48d4708dc1198dbe8d372a34198832b15f11a3e04283ae8d0f1a2480b468583de451410684a68cbb19e433786750cce4f3a322c30b22450b3e09982ce87671b7c1d946298dbe4062284c5370a11183e34e8fe48bdb1a2c9ed45398d1a5082201c61508050fae26b83ea88cf18c423341f5831614e20f1c1f503c50e8e20f83a28b8b1a8489d45c18d4244c2157c6a1055d167e210859e81e700dc07945998d4216622dcc12d025e129a2d6c313269516a637191708aaf1a3463444e9861a0c244db44df82f6386a0eec421092e08020d5c1dd0aae06aca188974835707744a8891d0356) (ReplayFast.packedGroup 6 0x3241c049139e3e4e547b449118326066476d490f83522664833490d8c7a441432349079da6389c0c08f26913f241c44f49098306061c70d4907830605f476d4903830639f247fc39b072e193247dcb5b15c22aea47bc327163121862fe83ad10c24a0c32548e7879a192a46fd1d30c91190e306864290db00649e8404b900e012ca3c478582c21efa1c3d37911be3c7c0c08e70870b1e1447342a18422091c15042c3870e0e14161818510d923ce4778cbb18f6065460e48ef91d6325c0c48c1891d705ec0bf8c3491c7238c65d819718f519de070919884b310a48114093812619a433b41f1a28a07c208bc11704b10e1e09b838691d31b8c9d34839823220e2232c51308c91d4e03e8752852b07fc14a45af8d5a16ba307c6e90c1d213e0958b648c0b045c427459b8422166a1e8c60507a11dd62c38774840f18c410344118a0e1042078c0c301e10a5e345829691cf383c0c78e2491c7062c0be8c9691c30cd419684d291bf06140c48e1a90872e54289884291bb4fa498a48db807600d473348d99f9a0a447d448d79d863d6c0aa8de491a71bac8bc48cf9afe05bc73a48cd9ab605bc6fb48cb9afe08d476f48c9857a0aec77b4889a63612e233bc6770cf6222245ec04300461ac41a3845691731a748fa43bd877a401c6f783bb1ff5219e4338f7103fe3dea441c69b11062d641918b2891071a6c55c47eb91061faa28ac5150f2b1e544ee852113d514564fa89fd0a2a27a228bd35d1172146c28b8b8e91732e5c2908bac916b46cc15743bd877a378c1dc8de8877b0ef41df8ff8855f0abc45a815302d2368245acf3102ba36ca0b5cd67117a365a0a8c8b502a23cc40b58f6882a305440af8fa2916b3e3c7aa81531fe905c64648171116a3a6c0a88e8a916b22e40af8e7e82e323240b88163116923264648e9311723af2464c1711f1a05347a947d391921f4c79881591d391f4e3e981651d1923267b48ec9029a3e8a463cc9519710abe6f78f69029e3e8a141d02d224e120a0f8d13703e20a0c15747eb9ae205a4761427784ee1fac4638d9102de39fa463c15d02b235a243ac727064208ac43a48c5804e33a20ecc2ad03b122be7038d6302aa38c23fec159115d06fe00c81bf0ff9230e8169127212120fe461883f02fe061476d48c39e5e3bb40c88fa2918336446bf81911b6522560649108910304e409d8b468e672254399481d903a3e944408e9e9157139426d8b10911b22ac0a7814d1ad922164468e87110a3caa446c88d110a053c6b9488d911a3a5a434c8691e4922fe143802282e305c445c81591e51086e10d8b9086e30dc460b48bd8522364a3f5c7eb04ee054c0b48d66916710f41f348af82de05c46cc48a385b20aba3fac7f51dae066471647f58326063c70b47998f321fd244bc88711463e3229dc3eb0a751f4634591648f331e644598e968f331f443fa42778f3209da3facf611d8a05347cd47d182ca054c74344df915e1fd426f87d09027174c03541e5912e204c0f248bb9d8a379c0aa8f60907f3da40bc8f1e8887110c21f8433087a20fc33f44438052110a45cc16502d6054c74242a185424462456ceed0332390a453cee9031e3caa1d4d34d210d002e2fb800a810f0ea404348a58502509a443c887114e37740a78f5282e7057c0b98d90910f05440b588a4899f3a84267481d910e3b2c0b08df08b4b169440e816902ca35aa10dc8ad0436053c6b54885829a05846cd482d910a381a40ecdcb02c23ab21f1c5f10c020f8a156c2ad20b51d8636b882d0ec11bee1168022855b1bec156453b93a614ec4fb481384ba3f0a3a7c81d10250fae1f5874f09ca13745b848b582ae3cba459c1591e5522c6393905a915f1fd476d486990d206140bc8f428f331fac745814f1aed1d7609a82e284bf1d7412f8799132639fa456c21b1d0122ae6cb81611d0522a66048bef29aa2f9c0a68bec914f05a40a98d989113024c1518888914b059c6cf48a39b62056c79748a19b1a058473d489f9dda063c797489d996a329c0af8c78912f096c0f2488382c205946f245a59efe220c7474585857a41a2128c5f10c060942152c69d0b0a11142d2812f20ca0a940494895801e050a449d3130131223e2fa914c8bdf17bc9df438d91260e344478d6902e63a6a449c89302ce058c0b58d7691273e040b281691add223e0b893571b610e366d493571d250dbe1c6836e8887110c1f2488d82aa36b2444c12f21f1221e0b281691af522160b081651ac5220e0b78da4910305bc6da487d8376075a43cc01900fe496243ac289004521862fa93928ec31d8401143f59f3a38fc1fa8f92817f02fc43040c1840607f475140bf817e0302430c0c1018602ec6d642c5857a0b147e447ef90c21fba1bdc66906f5217642e8e3e90e717dca2d486f831e3ca2436c1891c151fbe3f78e1f03323b32434ced102fe3bf2433c1fd04063dca432c0351c351e160c981991da1151e2a3878484b3205412c486383063b62430c7ef030e060c705485f864a2a02060c85f017203046e4485f9b4a02f47be485d9dd2066c7ce4073822e01ca2e4c39b09510dae1ca8347035217241b54853822e214a42dd17704dd21660c481811cf9215e0c08d8e90a7046c0878eea909f044408f8e78909b095c12d8df88f2f490c3cb4129871a11c409484a890970be419d48498bf6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d40618e5e931f04644c74545825a51ca29ec5450a7a11aa40ac0351425192637593ae87cf187432483e68c0b181440a4a1384b640224c7c1131ced10b69f791b881d710b414480ea92971984333847e912f37745578f52910f4d9c443815d02b235b2443cd9702de3a0a0b9c897110e05cc4c7485387060ddc7ff481590a6284c08a8e748d871b0c9d046518ca235d40a78e888ca305840a68d9c822f045c40a8af68ba7174c328894a95fb019c07d46a38d463f3a57bcf830232047474c4205840a4e82409c037006a384a2e8c5d110252bd67a88ddb02aa3aea578c039006a392a577d28d194d2b9e12d8e4a87973d3c75c81551bb106fe1e582351d4906f60de82f4837306e40df4ae584220742571d27d088211fa38bc3830e2d2b866ff814d1c512b761c1849095a3108c2294acd9fe611847844ac79f82394255ecf551d7e05546ef4aaf82aa3af2556c12b21f12a967548dc702aa3cfa11fc1c70c2208fa270c4e309c22c1254bc1551d8d29b66d7816f1d3116a67638f9f02c237aa280c41d0a0216a24a2c9450e0a1c1c5734a3f95ce0c34513494b860a252a515c4e109ae2dda4a2caeb0e122ba2348c94506160c145364657862616b491c81d48ba719442e98acc8ca30c1c17e830b147d176e3288a5488c7195c274830b14550d6e34885db06b5117622e84631e092a5675b8dd502de3f8a528ca511d5d28a604d94250139196e9b8865b02d2054c6cb465b8cb63c9a3d0c7a11d6a3e140b08dd28f4350a40b281691ad9196e0ae8da68ca3022c5bb46318ca21e821fdc615201d0fa6207861d07d109b631883630f361f741fd826d20f91966188833e8caf2bac1838a68896f1a0c574868b17c1052e1cf814b060212da2f4c3a1073e2cb225bc651096d174e17e8301145116ee337845483cf079c2e985ba896f196432b865b0bd212da549c24d06412a4620d806a8d1f3fb47f4845f1e050d261a4868e8bcb179487a4a858c462a12547c6930d4a120a543c61f044240b41898a87049d2a3695d834095171a2c1c94a898baa00c44e584a6950b0d745424a87a78a0cfa542c69d1e69081e1b182068dcb1a649d945e98dca17a2227c66d089d2a0e31e92dc94f303b40bb488d8d661a4490147b9911a1ee253bc7eb1f29246648c864a94d718f49584a65863645aa42dc20310b5298617c833e94bf1b241a048c79972313c0b08c0a8f733a446d381551e4d1b863dc86e082a305443e988c701251ee63dc8db302c635e252ed0eb2372026403d947e8e2b19f438a48b3a46a18744594a5784b609747e24a519b9a05bc7ec4a4f9fee1afc7ed4a438ce21fc2520cdcf1d6205547a244cd886e489c2664a3b89060c8206bc01701ad28e6362864c946342fc96f8a258dd217d42fe83a726d9288e79481911dcd28860cb819d1d99287e71d81951e510f7e03783de942718144298e98940b06ec2cc47158e2a120a501c71d0999280601380251add113e332867b0cf2113a4e5c20f03a10f2e6b783cb1b75229e4e588a692232444718818f1c3527fe6fb81931cfd218e4318f2d031e3baa4eec9ff031e064c70c45478a8e28024e7c193031e3872312c559139d0876312821d24ad151e2a389dc9403151c7d085431f31076610881d88bb31764534870914cd1766383870514c909ce3b582728baf17642eb806a939b273471c4985930a3cb40c98e4093ff38bc0cc8ed893a315644e849f793ee02d40588d9493ef389405d8d588c9317d42fe864893c300ec01a8e6892e327844b849ef88a20e448a049eb9ed2063c78f48df8c3a237a4f3c3950d4d1416197850493cb4c0400d92f093c705f40c38e3293c305f40c1818b1db9277e36686c70cfd27762aa853f1f39274e2aa8ee893a314fc79849cf8aaa3caa4e6c1931e4d272e0be81831dad270e0bd81791c25218e0be8862930b05f40c38e2e930721647044909930a24244c149af84424eea42bcdb310ae35924d6c6eb22020ce4129888f0bde18940de46ef8b5a1bbc32649978c764bcc326428580ee0a124cac0db0e65264e1da8bb50a462e82484c98506160c3451148ad921222b24c8cab10e062aba4c7cda902ba3ca2346c68d130f2d3c1998af2930726b41848982930b2964502830715b90cf6826833c92ff03349a3912707b525c6798818f1ddd25b612d8e4692d3271c4da82fb1315259e199832d1371259690f833512c30cbc4e0495b942e13a44c64957a8ce2b3c1828aea92ab108c100485f90be134a3c7c78f1589254e8b18671203d253ea3389b68c871854321494d865a0ccc57d494b861a287a4a4c3030612268a4a3c953066a2a3a4a2c99d27d62a3a2a9c553294d250e349911a927f1c0c58b493d8e721b4249cc413081a01aa49bc067282d087e10f8022926b14cc26445538a9e154c2a58f98926703249d6493188260342450c8a11dd90abe4918441055d20b64168e4291f71c1c47d492d9b8a3a9c0b08f7891ef4f2c38188f717ad23ee38488fa92572dec26d8bbe92532dec0458a5a9247248c74e8db302aa3cc2492c925124f095c12d8d5c924b21340aa825704b6388a491c9231d1a053c6bc492382c205346d049198c762462490c291046a288248fcb1905922b7248dc91b0e121c1c50b491b94261c1450a46fb81d608ac37d8482923323fca24491780020efc1dc8c008703) (ReplayFast.packedGroup 6 0x450c19e4111822232940898c568223044408e8c628c8f17e42f886470682534c32547998dd214c239aca6701162e0a324d24312190c7696f8530862b01c4188831d0d1a11a41998325062916f630e88e70c15165e30c861d0b2e4994326445780e21a8422b454f92722cda234cb4b0e0a1c1c59343d7888e0d0218acb5b050b1c245ac424b8d62114a0e0cdeb152e3d9204ec4690db501c6038809d062a0a1204ec09d00e30704038828507ae230a04ec24b013a07049a0409d80e20a14189809c87af032c9f7424b8382096403881c104960a1494086dd0a6102768cf94890139092e1428313038201c48d9824b04b314c412c85328497467c514809d01364d1c3cc805f002e4fa4081818d09be153c1eb41c1850a01c40e093170b7a092c14491828b7b0a1403881c1262e0c4c5b28133285a428489941c180e20a1497b88dd068101c60e0867b00e20a1430184828b1f0af415d8d831d9e053c77044bb8bde094c447907f03a90e1659b82f4838307042de81c100e2097c0b9838500e201a49f4854526822d421c2c343038301c414281c1070a04ac07d947705121a8a1c2c28500e2070484f914309760c54298853308520e1225dc72b024a2cdca158102870b450c84f822b0dd60e14063919b25d60e04091863d044e099443c864d255620ca1c2c22b294223ec0f4838487af2c5c48f870316960b2456f4385924a0e120e0c285062a19241a08531097612f40388533038249f488187ef002e4fa405441c187ae089ca1f90a70aa24fa403484830416479c0e084190cd21d742c788328d472cdc241464980e20a1413b927d0fde0d04881828909061896113912c831b241c3128e39031a3b92312c17b02f23842042c085098a051219ed47d0c8d01c639a833d00e216f68a190ab06750cf6038833d071901c6038931b050a528418a83d791f60cd41978b4a879b0f5c1e6864880e301c4826834080e301c429843958c1e061c0cc88cf115901c625f828500e218945c54071897e0a142118625068219343518ad108a2475434e839503524afc31d85bd23ce01c2351c3410c9a084c3ae4625897e0c5499f94a10b4a23ec12d860f905a2c94466450f8d4621bc77344f18c4a1f12195c441146205ca142c4f1050a170c278828500d24fa419585310a1e12f4307864d042646cc01787ee80d3019c03482e28eeb2b8471d46fd921e111c240450fa17e289498f41819daa0604714432b867e13c429884bf098a0a14287831f2366434c195450fa62a4d8c1908063166e1934887850e8d47060c0be8ed489e30a1427891432155143e3ba92be89e3143c29886a309e24312351c50f050a14c435190b9025a4fa42a28b4105c51a8e28785310dd209dc454825f097a4cec18f832a8a1f0a1429884c5097e21b437e833727b2031c067923521b22cdc0fd93bb1396242428786a316611bf629884bf067e1ba42628b8128da1bf2409c12b25be51dc913443196f23d945318f9e879f19348ed864a850b0d04298828508620cec1e780cb2366489c586931f06560c7c279919e879f427c1e7860fa63e11361ec9252886314c49fa8285068211343078a2b0862174c50283cb1026031c0918af501471b0405148138ba62a941e580c31456080c5008a41102600d457b8af50706284a409c5d314821ff444b8aa50796030c51582031402427c8e8846f087a263c4098a1303260df47a54a419bfe357c0aa8e288ffb1ff46b7815d1d09281614283410a6251dc85c89368863183c2f792b10682183c2f7861f111e0a14226853128ee014409984310976094c9dd85ef0c3e4f745738a0508a9183e14283410a621ba4190860f097a1bf6520832a8c1f14cc98f8259244e24dca3b42858a620d0437e844d0eb6039c0658123278a4c5c84f91430c1e0a1449392b0971718749d446a38bb2153c35146fd86761bf45c0853094ef192c493c64d0c76178237ec33b068214c4262831f22861ba437e933b06552136493816f10991fae53b87eb1d2a05bc6d54b89872a11425c0d3f506412dd63dc811708d615541c18b74944b489c0668a249483187c31e93fd148230ba060c867040603040fe814d1e6511365b08533068204ac07d80dd28ee14c4278909f2286193491392df089a45cc2f086190fca0caa330c0db0eb516ee33085ba96f32de46ce81691e592de60a9815d1b5d2b9e12992c7049d290610e923c945728ac5204add82920174120838f005d2b1e5738ac6956f4a841b5824093230e0c86e8adc91f72adc4c88b1686570cac47d8882806740e401947a580ba172c35a84212542125c9ff427384e61e922d8c64d0b62192a5bac6c10921081635e82048ca310844a5915108f911ae328846a96e312542bc4b61a85a0d025afcf9f0d7a3e92484c9090bb20c1c4a24b55910a15542ad846a96a310643264b4b96562ca43848b1a968319340348418966f17dc5f84b31a802174c2ec8fb31fa12ade59b8b31156d2cde383870915752cc63828ab894c7053c6f548f7943a28dc0f08a628a1f2c5c47b850e95c710845714a2b9456056c0b68e82945735b40ab8d96925728ac49548c98842115a162c2c511923bfa597cec902da37ba596c94b22792c960b481651aa901e60668078961b434c89384588b1f243c22a42399fee3ed47f382390b1d2b9e12b8ae695ef048408c8eba955f)) (q (ReplayFast.packedGroup 6 0x2aa43f2855122aa089c32683410c3242c48f3834f0b42413436d41778276178c3e0874306660cd453f87e50aa219341a08619216228d4045817701da1b6c35086368ccb2e64525813b073e022c25a87c10e8605dc196833501da2cf454f86db0c7a455411382650d3a19341a090b10c6f479c2d0460386662c9a2bfc4ff0e0615fc300c333160515fe30087e50c9a18642df86030c6a18dc5298bc10afe1a1c40388ed26fe46145a2915515b118de09d8a8b065a2b04199915515f1180e5cb8ba302761a241c946018c020cd45538a1b027619942f146018c2629245cb8a9d02760e7c31b8217089e0e4a11dc4210af214a411d82f9015a4ac4a0085fb0c7619341a1809d12ae08f68f4854523f9027600082a9013902b62948d3d08c602b45d48b85179a29a41ce8617081253743de9155047a2aec9c88bde815b0be41868603149a22948aa823d050228740f888f7015a028471b81671ab908ee294823b0c3e4ac43f2863b0c9a16fc300866d0cf22f3455d8bdf08121ef43ee8d07165519e629486830de21a1c3098b7f16ee2a6c34e840902760ca436d87c1166a03b43a1949f01ed19b640387ff0fba1edc2048aab178e341c589460189fe2f2c5f08b83081204ec54586130e1e2ba440485c70c0108ee2948d3d0cda18c45d48b85179a29a44b78973073a185c204813b01161ef43e088ed0f261d7c3a183c702ee05d407681a50db61a8434e8aeb17ba071c8c2945101e208ea318c4ff0d0619cc33c8613073a1bc440387ff11da1edc2048a550cf62aac3f2864d0c3216fc5e2918515b64554318467b842e51449c492068cf32ddc5239071081119ce5cd87ab16cd19b629484ff1796299c5f08b83081204ec332c39301161f04340874314f21b6a329c31b067d191e00092d507af0f5c3f7463f8a4a2e1a295c001265a186434e8f35266614aa318c409091312245a44603861a537a300c6f10d0e1a0c5ed45f98c9a0d3e38a8341069e120a2f8c7c926f516263818a7c869f15141a74587878a145c35a879d287a1a4c210812d254114ae8d4814485e3440c06e82f0837b16b41898221037a0d0a28bc579096313ac29a4485844e193413291f929dd113e3298630889b03fc84e8eee885b04ec25985e3096a0e7c5ae440989fe04ec2f184b5073e2d9a14fd1a906221f14a20412d800204b414f89de87c7285c4ec89f513fa253c3e889b687b3260c9bb43b5942e27644fe89b71392253c9cf8a8a86ff271419389bc86fb0df49be8189030a38621becf1d1f410dd603e91ea820f4554189842d020d0dc60a889228657288c0bf81851da90c5e169897085ef3b746c7814f1ddd0bd64818e9c85a7062c51042cb8596065c0c5819f1c3d0b2e4f18f310326391214ed3751149054696a815105850946293852513b507de41489c883cf19a43524151821249dc085412f95ba344a08eca0305ed04463d887b4820f0c4c4d640f7862626ba04ac63f03cd01d6174814680db21f425840458f4e075a003c02128e9000e34987c6800352e40008003008a001a014c37d0ff600a201cc7030a2d00a61dc84088007000c03a4001800217e42f8864b29560194a3b80068007001c00180010239001e000864680070004a60856d0c8d00060368007000215bc01c4001812a00041a683e3005201b4027800f0006180424f8893106a20ac41383ff122e350a04ac00700da15ac01c406d80521c8c021803f000e000c339882f090a00e42b0844e807300a4001883503be00e4420402980da00a419d406d800e5304067806d072e0fda036c0070262530406782db1d8100e638282ca805300a4a6080070266033c3a640298cda199436a8337000f0d0400386cf2971001ea5f806d025a001c16c9050800f01b409694c11116001c67b86650006025401c80290be21bdc12886030cf60bd43a782d90e9a49f407b4039812a33dc30185f1049a077c15386030cf628ea014c00100563484642802917f6331c67d8ce106fe08d401c81f681ef03241b840cd80aa013c20c40959d8204b433983d9089d00a6653811f1a41000e33c829d000604cca3b94c080070a740148003012a45ac3684095800600a414e8441012a491c2cf80cd000645aa04ac0951139033614e8029298219e422080cd000619b4339927f06560542001c29d005204bc24b83170da203dc0838029053a0c5c36882a70222161c2c48497287649d4001800108820ed41ba82ab051a1aec1698867107a330c0b48bf8876b32b45ff81691a6d0b4e000802b0e321ddc1698cf9276a40ea18bc29d00520ed491b94e7062e19821dac029053a19e424b84410cda19cc85f8151876a09fc0a843b580520a7424b8679088242fc29640298052113429588c705960a7433c8497076914ae22688a9053a19e424b84bf0a55113614e867929820e5c22646d18882496a14ec6d90cda199436a806d053a0b64826429d8cda199436a806d19ee180c33d85f10da20a7415381df09062a4a368c673089e01b4096866d0cca1b44a6083d987b2033494082da8db31b6406794c08db319e4336866527b21b5233cc49f298219e433686650da21b544458213025a105c966916301f519e6000834d0cf21b6214ed28d15de2fbc0ad8c78813b1a8404e86db053a4472416c0cd07b252423e2c147236e418a19ec315067d04762fc85f1213e) (ReplayFast.packedGroup 6 0x52c10bc703066626f20a5c9d9142a27044db82c904f64bdc30989b7131a02744ad85ed100e0a5c506879301da1a7494983c0820f12ac1fe8515020e04443818217150e09d2083c4ab0a2a27644f489f50c261074a228cdd0f7a1c3c044879b101203dc2469455013900be27a814b020e00bc4a643cd9ece1b047a4414b805e041c0a58b5a800300041e64079800201e22dec0010b7916b60008aac8b37000487c45958002277a2c3c001288515fe000897e8127000404945458002234a25bc00110010f4600083d0888f000422344b5800250fa1c0c001070112c6000943289170004853448580024cea235c00120a9113e00085c088930004961443980024712216c00123dd102600091e287f3000436543db80020f6a1e4c0010fd90d3e000880c8693000430542eb800219fa0a5c3251655041e01781070002026c20b855f09560444375851f02961084126834f0d6e18ec8518ae308f620b437089230692038417591e30c061f7c7f0434f8956514c113863d23f24b941a0414ba8a65284877814a820f00bc5c2809b0abe0ff4268813b082e10541a78ba90a3a178c3de879b091a2aec08394a1103229a48779496869f12ac3ac8b7d17761074a1c92f714d100be27a802e85e704ec2f1412780021bac3498d130292049ca19402f8956026c2af83fd09a20bcc0a38353005e04ec381851f1e620cb42f48b3b096a18d43de879b030e0fe2017c4ab069e0bcc09d8353028e026c2af8417082a0f24204851d1ece0f5c35e86c11eda3d241098545005e4fe2204cb09064a2cfa1ebcf670d7a1b047b68f4905ae0b6a1e4cb59064a2ca21a7c09b0abe12ac1798147027609ac7b3834f06e2105c20a86bd0d823db42be8f4886af23bc63d43538222026a1a7c4ab028e04ec1a74351829201748b08ab6869f12ac268826b02a210b41b88f671e623684387844b2762059c4048f591dba0b0c343835113ca3d72179c09b09a2044417983fd02761c0c28f824d0c02184c1cf84b50f7a1c3c3c98809078e2f54044808b01ee289a179c3fd09a204ec12684b705e62d9c2f187bd0e1e1e6c404848d29162a6c0838a4685e7184c1cf82f30a3a2b5c88988070f260f1c044808b01ee2932179c39f096e04ec25a83930f7a0c2c231879b15ae041c2468a74849b45b410dc2d505ae1cb210bd15514f9026e27a809a81831c0c4fc409d931a45744db409b8136085c04e857909d6030431b832d138d030627f8a17076a194c2fc409d813a03042bc4217813a026c10b821b049a15e214fc333137d093626884eb09fe0934224843909d6113c4b2424d9a7a093414f89d713f627cc1cf841d20d61ef438788ed069a0a74a20898b136a185c2ca8a0b06ae26643368a0f243e2ad42c0871a853f093414e94410e0609d64fc89d513e226cc2c387d0849b27d450b89d913fa28543419165053a51044ad421b879215e210bc4eb013a026c843866d12c9052e16583170216042400b805f015104f609e814a820f0c4c08382f281830f14275843908920d3a04dc09b0af102fe00d802107561aaa04dc4d1013a085c7f784eb089610e422484090962026c30f92b10bf617fc31d864d25e6191c12640ad80020f5a04dc409069a14dc05688490002116c47082550c7a19b4326801b06a6166c04d825f110a11ac10d80bf06420e0c06082750ed22e942458b75088e1812060c1f301820f3c14d918a815b02b414f4409878a0d3a10bc09d09a213ac21c8449042e12c4204844f28a510261a6829f165629ac1978aba853f2e1414f861714d10f2604e8449087213ac375834f8a2e14d211ed2050c99085e04e84b1087211243758517089613ac2688217089e08f414ed2b1132e16b211ec4ff069e102414e83c9027608f2227c0010dd618f424286b70dfa0d0214ec311053a097a204c4ff026e421c336865904790f263818678847b1c0c19a867a842f0d3410b857f015b34f4056863117962e0c39a84090c260f2210bc137210e19b43778d3d09fe02b4318823d17962e0c55c8a67073a184c1c98639042e113a33dcaa714e22a2c54c4679866a2a9a336c5970fc914ae1138a8e853f2e145e68a6908120e7c14f451780021ad4689805d088e0dac240429f811641ca132c2d9094e458c16c89530ce20c6c11dc59b056505de18885c4813b13ac2bc81770a2e14d414f8a17065a271c375809d066a267431e823b044e528429591970c9a099406d80e12162168436d429f89fe0a7c31b83b50bf21a84958831b0db64f7c99a429f89fe027414f866d0ce71c0c4ea466d8e0627e43368a090d120cd44cd823b22aa04dc2c383928cdb18643f289bd0ccb0cbc90f429f93b20a7c4f4409d8dd64ac431d809d0c990a7e50a868313fa2634332829f133e08ec8aa813709d20e4a14fca0d131a18e410b83b3053e26da332c6190fca259231bc70306fd17e650a89d913fa27244c6813f0d060c0c1c9458793120c244d945178d260f1429a84210d6a4a84689812d00b90bfe4a4897b05fe25da11ecba70d0619ca0bbc5170b0e13440bb409d884216b41898343013a08f22bfd3750b5a0c4c326823d068508ee8aa82270bf105de2bc8529047629840bb434f8e060c2c182830d147a28fc8aa8335143505de0bb861f0fca514c3818a870d3505de2bf817706662c120bbc4ff0cca05dc1968b47066a))) (q (q (ReplayFast.packedGroup 6 0x2504a3090b91716050c14e94d683eb025c02180330c8e0044007803d007e03340fa85290ac205144a084dd122107d62e08096819b06dc01987030ca5025e028804f036a010e31f87790086033426890310c8e00cc02180cd09ca138c1d388fd206a025a066c043019a18fc027803d007e0e1c1f183f514ba013c01e803f00aa0d8c42b844b09de10640fa804f00aa1064323803d007e245447881a7011639147c88acb10b90fd6289852712290f8e260904486c7191c01e803f10ae0f640b09232808718fc25f8043007a00fc4564043819a004431f800f028613140218097096a194c01987030199025e323803309ca025c06640438c8e00cc27280110c7e003c1fa8529097e01440278043002a01542a08265013224041f188f106c6127c34987eb22360ffe07d869506bd0fd6323833d0b3e14ca066c63f07fe11ac3bc83f5097e03321fac3ff12a2191c0278055034e11ac4858043007a247420c83f488d72474323803307fe2544271863f0022003c01e81430ef20e9c0d38511096a22640508e45097e390a1ffc63f00a2013c008800f00a60154281861d081e24740a1877920b213b41d3892f275212d4a6b889908d6028431d896306c60ffa281c03d0c8e18fc3bc80331216139401f84eb1159025e3818904806700cc8418975007a00cca5085aa806700cc0ef88d08067234401981b7012e140a019d2c1001e004c029918928da0c7c94e9447250600ca04bc659012e0ca443b4097a582013c007822f012e014c02882e30022050c07d861b0b1e41dc0da458f8c8e010401f858f0f71196643d832f116d140e438850310a1194e19a88908a070c9c42a43ff808600f401f8e15030638f20fac1f50a050d5e31e835687eb0ffc1fa45c1892a1702323c8470666207a31fc03d007e1fba2cac59528e511ee8ea913d08a211ec34e81a881cf039c45f81428a3b149c28e8bcc8a031354280429f8ac20a7a31cc47d129610849fd911684d723841354637865a0ca454d41ab818e20ea066c0cd035517a678481791f1d062616191610311059e7988f5502c6059c7468da122c246cc16144738bd211cc8a44635862a442a09ec4db027918c618882811145185e1c181210e31182e3d489fd0a3a27a2302c01715f9087612985ef111e0872301c3990d4d180621089ee8af3036c03e8889028914660da84ed028a051c07391328a2f06cc0d8806a856314641f1424189321ad412087db0cce0ac4253864d082a105c1fb42418eaa1ad424c8265078a1a4ca1e84210af206a428b82408af3108434986b5093204b436d4265a7ca103c30086b50d8a09942bc857b09da14d2132c7b104ca032c9f286010cde1ad43628671081e003c0088097256217f4301944b2306050a301c53521f51806301849f08421802301c4f5081e127c2b88535074e08c4207849f0ae214d4261860184ca4f941e28693287a04b49114265881e13d424f8571171609942cf853484cb127c3d887ae8137026c2bd40318026005402a835f0baa00c454484a7055209922adc55b1dd50bfe2e982fe8bf31c244c445e9885a33f22f1c0730ae90fee36f83fa8abb15842ae802e8bb708c418a947e8b8300fc69c455f885a042a24dc49b07c640ac5b643e396de126c47a870307c62daa250d4a10fca3dbc245449b96d2128424d8b6c89ef09f410c9462840f042c071820689432da40ef8b6b0e0e2dba208c4d50821126e3828b6e89271ad4349842105d51236396864a854b43cc15288b888bb265456843e38f62044414b904887af2d5c3838b5a878f165432643c38cc619d422942238d421ad416c91630da6126c39c421f8446087a17fc2ff12d106260c48e9d1bee065473f4189831238240bd8e8c831306240bf8df4878301cc24a8044876f018488443b58a3a147c5d34371a73e272409d8b4886af2cdc133429f8aba01ca13ac20b26c10116039855d053e13ac2b4829709421104219864d04ea4cb41a091bb06220edc22786b913324fc40224353a2aa0bde8dd8340853f13ac039855d028e09d68a4831684d7141442f40b984d609d405c4297893e01ca13ac51f04d509363818aaa840f4584909905a835f00840f6415194d612147b790d2810302041a4414b8c960ff41e1407389ee00ba01cc68f08ba2b32017c02f007201cc275811f86662c42054c6ad040d01ce01c802f09d62f3201cc09b007200bc20b811f0abe13ac03980a8823f00e404d802f0abe1344275811f0e06105c039812f86662c3a08fc4891736103c5bb839d0c260ff41268adb17aa201c3c983c7011203dc2ed403989d600e2083c20319c60b4201cc353013600bc01c40c186ae23ac65d40b98a4e18fa01cc039015303044fe40398682484c20784170abe02e410d810702a20b0c01c94cf0151041e05c933f028e52842c440398072248a05cc26b17622c4c07f80b9266e051c84e844d1b1e176c0b383131e1102e60a8837127620bda039c05d1a26084c097402f805e01cc14f8a1680e713d4083802f0136157c268807312ce12ac0a389c9027e105c20a875913d2285428e83d7076901ce29b80730e0604441bf4073895614540a383fd13b20f8c4fa89c90c260a3409f841d288a3cc47b38cdd0f7a047c05c80730f2606bc746941d0e964ec45d282c3092603241eb4107805e026c2af83fd09a2041c2108127049a) (ReplayFast.packedGroup 6 0xeec1a280b281e33d847a08f6b020203c2102c537006e159c2b786031ed23d947b5811508be0812230c6c1216a012207dc0fb052b0a5405e43699ede489a14ad161113d085635a8d0084130e6c35340fb817a03ec05380d581aa0dc207dc0c710763a8411840a7818e04aca2080fb002e0a248c880a681ab04ec09c8214817b09dc05e818f016239ec0aa8d8c817b02f47458d9f02da225c0528277018e0cdc9b9888701aa08247b5839b1711082613b8d9f1d1602940b6889726e60cdc443811901761afc677810184aa466a06ac119040602ec01980d51e6e0a5411a8ce281ab08241088f3b1ed6095c35f8cee817b3a2c6cf80a504ee043409281311db6221c01b80d5017a040439d83690d2a4dca1b4c36904ee04cc0e0806719260e0c1c08f6086d306c413b40bd84ee04cc0e081251db6019c22d846106d2235a058c1250206005c97540a5811203b405e88af0162029205ec0ed011205b444b827702aa031c19b80bd110e06d415e81251db502f6076808904ee02f40e081550b3605b444b833726e6221c05d82bb0d820af419984af1e763b6c01d91ed11ae4aac253896a817b14dc076808902da225c13b8155004e15bc2b288bb0f760cdc05e9373110e0464101819d1db646742388cf51eb502960aa80ed011209dc45780a50d1e07042b2819f0f751a3e076808902aa0294457803504ee166c257c11b0a6e03b4044816d112e09dc0aa8027066e06cc0d89373110e080c36086c305764e6c7b58f3b13ce12ba052c8af04ee450c84f8911033e46743958f69014a11bc45d85550381166e22d80ff233a3b6a295d09f070107e62b6947683c70aec0fc875703c5130699892648487027450b41bb8376090ca3844b188124c3a23dc42108f512068e0802125550e262b58122868f3a340c78e7c8673125c29942a18d261ad42cd82d909260a8c19c4163a286427c09293072271029633f868f02c619fc8d982a104be09dc24b868d0d36089c241867d014a1a9435a848125424d048338389035200c444640a58d1a1a6c1138483051219f435a902d092e077c02f80a502061304240834725410a860b180c727b2048c0d2c68d0a561a6a0bec2032621058e22d867f09621fbc2378477130a1aac19e86bb0d9605f40d28187183237d4715816306f21dd424887b30eee1a4c249844727320a8435688391c411b2e4ff81df0d761fbc237898508ee11d423c845b0d26077402492230f6613f43bb86e9079219b49cc86ad10720ce41508f23032638d2358c693088e344a356c9cd02fa061c71346ab8cfe12c412f83150fde11bc34d868d0d4b1bac11384830cd2111c0f3469b8d360ccc1978ab08d3729ec19a8b1a8d2b080c3c544b18d2a1a4c0ee92a10d3604943cc84b08d37125c35a916700ba4d041b546958cfe1a3e03894410d19021e0058086889f1ad421081dd089e49f2344c141001d19fe5038333137519ee35985cb0fe119e6293852313e9198e24f86b322de198a336c4292422111c24046638dd250f424f84eb05c211244aa400593ea00144f9870313e21c144f6846b093e044404d465d893e026a002c1df13e240ac00246598ada01ca329c40f04ca249c857464fa8f645722afc55f229245848ea464782761dfa31ac6352019042e9d891490216042432e845308a2007c033913e8c7f127c022c24108d6044402246318c1e067c66043db848a0f6a2cec1571f1d156645a87d301da06221bec55906f912369ee839925610116022857a8013002431d859d00c21232004c63b082a00222f1c1110c99175e59b85ab294517468aa805b23660872073c6b500ba10843498d13025a0772007c00f01cd0a7e007829e8b83003c2f1409b801e026a28bc00f0a2d1576007855c8783003c1e04223801e088a10fc00f043d086e007821a852f003c14b448d801e1232039c00f00e501160078044805f003c01740bf801e02fa2a7c00f0a9d16ae007881a8497003c125459f801e17422cec00f1521163e00787148afb003c2eb411d801e04722adc00f1279140e00786fa89db003c45844c1801e21d2252c00f0ec10446007811088d7003c3d842b7801e0ada225c00f25f50b6e00782da8817003c2be43ff801e1ce21fbc00f0e6d0fd6007840a87c7003c3974387801e1cb21b1c00f0e4d0c6600792a883eb003c97e41b7801e1c820d6c00f0e3d03de007871c819b003c3274097801e1c4a035c00f0fc5015600784a480a7003c37c4051801e1bd2027c00f0db9010e00786d68083003c358403f801e1aaa01ec00f20c1008e00780228067003c0354031801e0fda00ac0150ab2274a00ac55b1e29004e1e484fc80233b740cc8e32801f025c020849f012e005400784eb0ef1003e027804300a2025c020800f04ca026401980f700a6004c00a80310b3a074c318801101f6158401e8097008209040d6891d0a4624ba01ec647007a00fc4e7889b03323b72019c097008600542b6831904d5005600a8033001e004401e803f028a244200ac097008209940288011002a01540664033812e010413280330c8e0144008801500aa134427284dd11f2127c066c95507fe250a020c0cd03ea06dc01e803f113224bc020891d0142148c70e80ff11a9010602181b71132025c020803d0ac2079404b80430ace1584027864700a200cc008800f00a6015427284dd1216)) (q (ReplayFast.packedGroup 6 0x39ec0b6808d00de208c05489cb05263bca037c2ef220244b2023c04f008e0cfa02dd12b247208741db84ba80af3c1c77d804f02820b9470d88ad00ae01bc02d408d9dfe3c1c73d85c5051e09b2037c04f1e0e08dc6c69317229622b202dc0b5008e4ba473d8d8d02da01bc1ef808d1dee1c943c1830f051a0a4c91e8ef280af3c1c1178efb1c3602d40238e7b04b6043406593c500ae18ac0488eff02320a3c101826d04de1da43b9904f058a06e406c91430f9e408402d86908123386c12d822f016a04c42e192630a6e0ec418c83f506e63c5c139878880af011c73d810d1c363bec12d912b2702024400b80e900ae13b40e681310d421e4418c410d9c363bec12d8f071b1a17bc0b6917f243d0246783875b028636342f7816d1022487a023d42d01b607440238f071df6386c08680911dfd043670d825b100636340238f07046e02ec101826f021a3c5c2a4819f1e3d011e02388031b19011ea1682ab1de60a9c77f8efb046a0c443a9804704b6386a023cefb040650b4146812b1c3602d413787650e5246d40868f170a9247c4a3b8f1f1e3614dc291804708c104363b3895d0ed6009470d83032566185c78684451e350246a16828d1df602d43e68ef3100607f4119825b1b1a02440cf826f07623c7c3b487650ece15243a8872912ba3c5c0e591b525660fc42c681a91e19011e77d80bb090e0434023812103d6414477f80db25760a3435082a91e0e3bcc11b81d11c36096c048826f033e0ec43b487650f8a3c7c3a88729223615240e591b51e2e16341f881a983523c420e8c0c706e9024605d825b24120242047c08f03a214c41b6837b08460f2422b41d188a204cc0479477213e450c22583e506b2489c81888430a761eec1de8a511bde2cbc7648ff5028e4cb419b831106262a540e889211f7d023e228813306f6159424a856f093a023c3269227166e16fc81881b3006608242e790a9233642a405c826b0626120c1b0931707c90d868cf83bd14a2126c233884d03c9023e1ce8451093a15bc24a856506b20dec9138b372062023c2b78385026606cc01985650ade02e43dd8361256242bc8cf4361a6d20d8499a82110c990e76228849d06f604cc2b781b300661e7c326435988a21a6481588c903be0b3a198c52509350c9e23582a5082e10540184303806e2192173c11109a250c4290400f80fa003a152c0730af50a8e1109183224240b482890a085332634002829928620994353898a8533262438190bd131500360068299000a19fc37490bd21d614cc073891a85330034a548359000a0a6485c93ab262a0184329429988461ba43c38623054904fe24982a303b9003600690bd13f500364fe87050e0619fc13289f8800b13bc002832713f90016002800d027e090e8aa85d3243d04fe27a867f09f6246a006c13f04da1a2c371832709ea19fc27d84d104861ffc3db800d13ea10743eb85e7242a2702006c32709a213d433f8005027e09b44c684e909f6090c3848a15100a1db434586eb092609e41438a85141a00340e3834d053203b4950413f89f60c9c50b4005864e13ec0028a16809743043c0917c800b0b9c27a867f09a204fc00284f50661001600284970d6a0b9c19384fb09a253844c6884524022834343804b22c609b2002c32709f6134400294e113d2410c387880924021a1c50642e7864e272209fc2190606141c09f903d08220b9c38786551012100a198c5f90cfd0c9e27a867f0e0a0c9c27d89c70dd613d427d84d30ede089c31e85bc864f13d427d832709a509b605489a3136e0c9c4d040a984da2b040548331136a4c9c2dc433184da2b0405489b704ca1a9a054c0a9158209b64db8703089d02a605489a9048216e2054c9a5089e0e7433f80a9135626dc198921f0c7a089c4d3851b074241d43de85e304da172c4d84331936e0cc44d0444fa10626d20a4c44f029116e61ce867e8a4311ac32e439d936e1c143838695136906b62358296815302a44da8695136e06b4383867e835b02a481589b4815302a44d489b7265e2b0412086a6815326dc35389b70d56269c4d2839d09d626dc29086ed0e062b042358693093e198c568809b13620ff420a8417015206b42df85b88d5709943818ac08d4f1c1433f46a5836206cc2be864c8d2b077c560423f84320bec388823e8d1f159c038466d80c601840678a768ba70b6419d83110a0912be29990ea885f00c41a0404586821b3c022434b885e0d2a182c305095d167e374866c8ae7118c4ad4413882615ca27bc0b3115d0bee17d84f68ad315a432c423984a608e22cdc5f510c115ce06588b289a727044dd8705137d0f5e48d867e850b0f5c382828488d311a458c893f1635129645e84a486170cd453f830b0c5d12be4dc89bf060625e2182c4af060a513a257ca2d061a2bea238ca7314de1c1453a445f865e0c9426943bb866a0cbc59443618ba6467c1a2c7fd112d0a568b092f92271081609d8139168904062b98197033a3b5207dc66906c102560ce819f1c25015604a859f00aa129a078c0b31926064c61940b3a36602ca05ec4950c7102ce07d80bd052a02cc078807f80fe42a48cd40f1a5d60a52059c0c7025620ec8b08edb1b3e00947a080bb040a02cc7b282090c9902ce01291611db6031c095883b1e8202ec1028f610a6e00dc08a80f10d4e279c1c78f571eb6) (ReplayFast.packedGroup 6 0x1a8489e40a5809610142b3847708de157422d813b110e14dc05284dd00923a240b78d9c80931b0402487b30fd21c2a052c0b31176236c0e093731b3e3a2c4fb88530d82080c05288c48603012c1f482b485ff1144300801b210e4b4c13b42a3809629ac151894685fb012c51b82fd145e28d43818a330222012c51a8a370e0628cc17e8521145d0bf60258a350e0a28da16ec04b05ba2f5c2868bba85bb012c289852517650a6e02580ff165508ee16e84a301f20a6c253823b00050a6614c897c837706ec159429b8536079a17bc46513250bce8d8807885e3144c28689f4843f087c8934239845608e424142ef84e20cea112c2250691012e815804a85d7192c8ec865885cb14745cc851f17510836326838f0b6a08348e083cf004216ca0dbc49f036d001e0038a1685c7180c13142dba1fa02ca16bc4dd027643d425942d5825a0cea166c2f70c990b06326820d06ad0ac6063931b099d07f62949059092a13ac0fe42af88ba12e213ec0db056500464e78010847f06440ca8e1a83bf02cc72141cb826a1b3c2e441858d420a6c1754005800a13f20a5c0390675012e841868d000e1c1c1604007a582001c16a90830d3240aca02918927664fd433f89c904da263417c84d113fa09f410c839f0095001e8158006827b06146be4007800e0b541d89083169e1a649fa892b177e4b0430d918915be4f5452d8929047e0bec10c813d17a21df4316814a800f001c0ef8537258201c416a83b121061a6431a918906e2051c8cf93470fcd001e0ef8537258201c4841863506e2051c00389d110860abc7b34007a1064b040ef85370c6a051c1b882d50dca5014379831f00e2186c1d882c1066e0b5c8498007056216c43f28843233636847a18f491ec638cc4f0878f004a022c166840103950ac629b9143213e051c1b8866b28ee1cac1e6812b0a120ac423e42d78a6e450c84f866d083229da16ac2d5217a2dfc86d82d5217a2dfc9e190bd16f627640ef807105ae18d45bb42d7a17a27640d382d702720b545bf862121060b042558507028e3cc401c83cd0cd61f9431b42d785aa420c5a98b350d2e0b5c86f8b4885af1a5c27c93c3210612ac4e4814706e2077c5a7807109ae141c27d8f6885ab420c0ef82d5166a0b6c16b92c1169e2d244e484d706e201c427d81470a0e3da216dc2d709e6420c0ef90d90fe60c544e442d78c4e41da16ad0bd13b24b04569827d05fa0b0434c9189148e18443bd82fa858342f4160902b03be18d484181df20562c5c34c918905aa4b040388147040a523c0d38f31233e36840458a3d065a299a16ac1df20562c5c34c918916e62ccc522830104324b0426b8ac104fa012c1d08b628583077c841837f14290ade2eb833a8563419c36d429384c61e5c30181fa85032c7c590828105262c52147cb2105022c541478b1f0527077c3838b1c851f0a3c3828b20851f2c541408b20851712642e04281850218fc58e4281a0561c0c58f427989ba0bca13acf6f0192122c055427386760cfc2eb906284e30b5c16a803284af418c19d895905ae0b6ca51424b94ae393c12b8e54847308b401141f7801a2762096c12d0263259c0fb412d866e04c42eb846b20c6424417181b912c903ee35a805d0d26124c24b836b025a03ea119c3ff0c99087628386470e7a447a107d161227907f605e916108f500e6098803883df502432941cb816a080c0e541a5834a1b0435e8dd6834b374435f8dec80cf064c03340a387064c44291840680cf04c4092818f1b0a06c46ab81331b162fac09b8067070236240518555034907ae34f8b668397096c13840df833a067c0cb8e0a80a738c40cd8eda80730cdc0468039262e032c9e28b6500ee146406f8053056e4f92029c62b28be5134439814700a60bba06fc08d00722d9420793c480730234a16803928ee07e420785ab070e044434783a9041e13040474039811a433419b864d0072037c0e586cd0d8e10e40f5846b285a14c491c9157097e092a0f5d0cd028e21b4261828b0b29072e3268039011a50b403881b3053e0adc04740df8d9e1594038403981be193410985bf0bae11640e5808d219a0cdc16382e3080a46ec0ef846b243a172c2ee86cd0d8e07ac0f7842b0872475c01c81fd05de09e45638471143214e455141fd828e21b414583c883eb159ca3b41eb83d6118a0e8d2390975037e98d808d811a170c19b80df0c9a4f941c3919f041e500206fc08d0b8611aca39408d866e074404681cb0bae424417f834503f219341e5821323760b8c57a846b01bb1554346408d83a20cdc04680dd03960bfa06ec0dd2206007c93e8337041e450c10982df0c9a4fb49f2866b03f21a3c82284c10c7202e42d1823881bb440c06f80dd05c611ac1e29477078d07ae199830a83a30cdc0ef82e3255e450a0e5c3370bde4f742d592b08373018413a41a983d241bc8404167935e08840b3909101964b3c9e2923922560cec927835b0061059e1109091135e032c11092cf067604c4107912b05c5043610881f481b3088406c82ee81d33c7c7e582c11fc5036606c89af205a19a437582810ce20d3c143828900ee12949e240d9935e032c1c440a986620ac45bb4091a6ee21646f9818507b1023682682f080df4da4856405b82ce06240a6859c80af0a7c19e4047a47231c402b91b31b1a013c783805b008e)))) (q (q (q (ReplayFast.packedGroup 6 0x127c01981f3007a02e47a48f631e863b747ac80f30226030c015802886e74ec40918565071201ac06f838902461594035801086db0e24091856500d60dae0598910854f279c13140d7854e00e204cd19f019604ac06b8098857700e409641e9a47207a41b5836d1e123bf477c8f01046e0aec17e436d8332395472d8e65046e0af417e436b9b1e06646b241eb8a22144c0f5425d9d4243bc11841e384ba078a1b2c39b026a00ca1b0c8850a7a248a025c32b0bd23d52002c04b00090b9602582e486b7012c5be4359809619721abc04b07ad004e0258012869f012ca70430580960c12142c04b05090cc602585728643012c4a6431f809623ea18cc04b08d10c3e02584e08617012c4ab43038096251217fc04b08c50b6e02585d885a3012c45542cd809614ea160c04b07d50ad602582b48393012c0e442bf80964e0a15cc04b1a950a8e0258bdc853b012c591428380962c42128c04b1315093602589be8417012c4eb420980962eba102c04b163107fe0258bd683bf012c53f41c380962caa0e0c04b169906860258b2682ff012c5f0417d80962e7a0bcc04b157505960258bba82bf012c5d4414d80962e1209ec04b14d104be0258bcc823f012c190411d80962b0a08dc04b15d5045e0258b0481fb012c52c40f1809613f2077c8c101de05fc09e40ef9b1e05e46d0405180a208ac08e848307560eb405bc2890045029606487490ab500be025802f09f9026e33c825113d101ae06d942d06221cca034c133041100f6025837111021c0c102402f80961254017403b9d9a05746bf402da19a03c2004c04b0aba14a401d809b007a090405280b700d21374272802d16ee159c2b281b10366108430e93e5215e0ca459b800923a64da45a4912120ce01ac14e85a101de488a05bc04b0aba2aac5508ab909ba09e434182db0e1e22b448888090ace051ca459227143a2a1c14e944c814b026c01e82410b1101a60258529007a00ec2ae82db03ca22b44888567265a44543264049862209ca016c241013614a427284950f5e00b201ec04b0aba00f4294809b048218f40248069036206cc1494069a63602ca01ec04b0076157429482410c7a00f40a380a1013614a4024c4dd009100f6a5084a122aa46cc1a0855127d201a410590ef007a09da050c0b309bd026e025808527ce157429480a1179a2e1459584db064a2d6ca509155013502860258333010a4f9c2ae85291622253458294a122aa136c04dc0b3025e019498d82cc810b012c0428abb066629fa042c04b066a0cbc5954065a67e4c6c2bd403ba2c200ea024c4e5215e00b6016870316ed00ee025846f0aba14a402481170076027c032857b024a077422881b3010a19344f383570142093455340858096027c050864d15520b04035406588de012c2b3855d0a521ebc17f403b809611bc2ae85290076159c0328677267e183a01dc04b010a012423b846f0aba14a422d85370af6029401d8405016237d201dc04b0a5211bc29b845b0aba11dc05280b708ea009c08d845303ba1a8401c81b3080a00ec8d98ea1110e1b04180403b9c5638947138e2d00760de4061809a816f02dc0b780fd1ac219dc71740fda3664c6c6ce40b79d124c6c70240a582ba056405b80a51aea46cc70240b78f8646cc70180c31bf502960ac815d014a02c46aa40a5809605640af91b31c0637fc6fd8e01070600ec19b8dfd0d82048410189912622139449d4085809611dc237855d08b614dc04281370166236c0528e671c0e39b4013814d02ae046c1bc81df1cc6159c7358e53066e030c04d8e58814b012c04281370092045c23b846f0aba14a422d80a50ace0192052c1370166236c29b857b014a3ffc7618ffd1faa009c0ab811b10a602dc7f583371fba080c40a40a587e202948014085809611dc2ae8529010a3d6c33b80e122721faa042c04b08de157407e80850af610147b04085809614a423780fd023e15742b3808500cb019413b40858096159c04f804908de157429490cd028e19dc07091b7010a169412d824129421024553818716bd047e025855d023e159c0978e310cee183a097d33f0165047e2bd8f61263639aa07ec049022e0ff41f8804b0aba11bc2bd81a3009203f429484ff025e047c38186830c9a1a940d085bf178a1d1c3a2860d11da1c3488685930de2522c1a681c305f229540379400823f012c08f8bcc825f01242948165025e2f2a0b2c04b08de11d42ae8200822f012c2948b9917361c0c1208b96814b3b147eb8379016a009c0ab811b1fe20cdc7ef809b8d8205f2024c04b009211bc2ae85290136012c237855d08ea114c3508049236611dc05288db0a5219dc22d85370ace00e409d8f651c623a2c7b08f471e82048405b802704061c5a052c04b0a52012433b846f08ea157426e80a50ace049422990a107861a8401c804b01960a0c19d832105462d6c1948151157502960258529009211bc2ae809b8136019622883d505fd0126025847708de11e423a85291a7a157427f845b0a6e02943f58277071a051c996854503821e8408b806509ba0124536816502d235d2032c68104ee04dc22d85a90d820de424887b30f5a1ddc3c6903f00ca07fc15d82b9057e24b40f685a706ca160c20f865f074507fe87282d1103a07fc10185991f510706025855d014a423c13b40a5809611bc2ae80a50072) (ReplayFast.packedGroup 6 0x2b7a09dc13105ee068c09d8adf0a4e2b5209dc84309fe1ba48758351013204ea0d1cb4f0a4e2ce209dcb7b17aa1ffc81980a986520bec558815114b501be03787050d1901be0d1806f03462b3c098830b02762d3c2838a8b015213749008b530d0e1ffc3db8279167d068e0d183251589068e098830b09ba04ec345868d0a0e40f489a85e50821061e9f389d8830708bc0d1931b285a0cdc143921f03ca48f40c3825b0306358a0c3c8d91d59060e11a896c82eb08bc30986df026e0bfc0458c0503060a1c322817515ae29d48d0873e8307061c0c18d631b1a43bc02f903e850f18f4a50804d263648f47ba428382e209dc1ed824905e50a06854849729de490213ac2c70cf5099e13a89988453205c112d23d21510206341868b1581010622883c30c7a45041af8619008208a40404041884601041d7822484c34bac43f40e181c20bf205bc287016d078e37581e284a70c4412b423f84260d9210ec1a306f9027604e8006842b135426e867e83f7002414541e9887e11ca0f1c3130ba107560ea818b030e39920eace3b033e3e3a0e8c27313f245944ea416b85b6296a0a7c33b00720cfa07ac6b5092e46aa036d213290d019e4658ee28087010c25a402380460cb419983190dfe0f1434d820515e62a0c0a8915509420a3c32182fd157e187458083b30cfe17ac2728bd50116193c40385bf0f264f02011c33306320cb4373870506660cd4380802306662a0c31e815106420bf414091550942528408e806d0c3a46540e38117049a069c10e830f03e60a0c6e08da31b8612fc063883b007206d4033816a81af053c8b080d7035603cc05381d1035615b4063838903aa067476b8ed31db203d476841d5835615b406383891ece3d8c7a180f51e910746235803c829f02348b08100811b298417c81ab0af246cc19d812b05f20234154915904a604ce193830481eb0e0c0d5853704061b049758017204a0a3495b40f3911206aa070c333065e287206cccbb192e053c60640bf854604f40e3811a815f19a41a081e7042a002a04dc30315bd02663819484812f03848cb4087801601a4099849728ee06d406381fb063e0cbc18c4075807a325a037c285169d00a61c780988017002c09880290dd601a409981b5018e450ca3b806f084601d414380f480eb002c034867f026606d40638131228606a42998263243e0bc4125406f826214b428a91f90352098c1d8402980d20b3a005c0690a66002a011ca810e0a077a005c029001610cc1cf400b805204cc0349477036a031c06582cf01b2452417b80bf25b6026c04b80f30d7602bc8a1802b00464cb40d4800b152a080c03a82cd00de401c764900106ee231203ac6eb22924cb40d4817707da22e48f2826703aa098403a83f911bd01d603a81e88017036403482cf229204cc0da80c72286025c014947701960bdc05f92db00464cb40d4802b02ee10f407883ed0016099c043807503a207a2043c6eb07f20f9a011c0690f7610f407880870a060a1c01140bf812e01a417b8133036a032c01490870f7603c41d28412812f01a416780d905ee1bac8a4802b005205dc09981b50196031c8a1909f0846025c01083ab269a02fc21e834b06de471c35982e905da08fc13481e8812f01a421182cf01b204cca3b81e30d12025a0f1c6eb01eb0fe432640d9826601a40da80c7059e00ac135867b0c91026e77e81991ca901a604d85650ad615bc9139031028e125401481310c9a127428b8211036601a424f802b00c60db401e8e8d1e923cf479c87e11c6604640f1409b892a0e741d1802901b206cc2b2856b0ade00ac07a809b0c9a01a49b092310763092c90f40f5a33a05dc1368051045614544f5825101ea1a940eb40f58fc21efc0c780f4874715bc326856b0aca00a41ce83a3075200a42b5856f011e489c35283e924090e8e3dd805101710e7606c81b30ad64c548d98051017246742b2801080570e740d9802b05750e7e21a808e873b12b4326821306ca1b3c2eb80c703f60d5c01c912104d50e3e2a683bf077236220f9c1f305f90dfe11a885a86f70b6401c4379a13a011a11ec6a109d615ec88d86a5258a08f21bac31302cd07be91390a503dd0dce19d82bb067d036618980d8830320c44e1818086db411405c423f84a617bc907923a80a7244c11f8052864f0ccc1a7430d867604b419f411182220d620fbc67f000e13540e481f68533127c19342519302094426c8298853729f41dd8ab884e72ee41998b0a84e3137457f420ba11e50ac3ef40238cfa0a243b1802283e7022c08b41c58a1a48b20b2c62521fa120a089c061271503a63fb8a1081532bb41998b3480ff122409789fd01520be4186807f22562952054c0a9062629541888adb179616fc0978709177e06cc0d8857d178a46143ea877100b22c4a054c27300ff052c4fe406380fe4baa014c02900c604ac05481b3095102a607483c50152024c367833a821b0a6c0b240e9815200a40e280cf0256212422440a98052033c51c40999e2e1aa4786406f859a09fc07440299076127c41d856b088a15bc03783e5005210dc2b29227098e14541de89d90ce6082a037c83b088a15ac2b7864d00de04348cf8099280101ae054835a805300a4091833b007200ae24e82708053035c21b812b024619ac9d883890a6e159403584c906da0dcc0538445093a)) (q (ReplayFast.packedGroup 6 0x8ac0d482630aaa1a6a08cc27f0a5e02d2083c37525ed03f6202942b227103b60c691b30cb5030e8268b608183489c11840bd8c5e2b141978a7481530c6c05440b58a1648ca054c3130029028e00a831b0146170c19d40a3802a0c6c84f80a3019e0bba051c015063617bc95840998c3e0c6c2e3833b24c6086c48c82a4812b05ac16d809901f9024e189833a806b108c27590eb075227bc2b84015802a00d408f826b219a054201ac0a90069024625f895503ba002a03dc0951e1206647324035806a0cfa03cc8cf114100d600a803500a7423c1a04035823e00d400a8147219a04c41a0904d02a243f41ca84bf0122014c0b0802710ad014e0139232806b46cc08f90d304d5009e0ce818b033e383200ac027006a052c00a4035826200d43748188806b005427f8035023e0914124807b0262014c03c85fd00b5023e00481c080f7005427f8035023e09141248131062a014c037c3c50a6601e4320805c80a713fc01a811f008329ac1354015804e04c402982770082005401382ca802b04c40138053002a13fc076806e80eb07fc283812e80df210c1e08276808313fc14f804080a7009c93e805305a60052029c02724fa1fba020c027002a1fbc0988027006a0c540208693088e0d02020c015004e04c43748189018100560138131002a1ba40c480d8802b009c09880150276248a00ac035023e0054029804080b708c40c440418262002401383590a6a489c2ed40158262009c00a8277062a016c32680410aa61a32020c6c5012500560138131053e0c5400a927d00820e049808399072e005c3ef84a6808301043464015853e1a3414f811f004e04c400a804100a7435c7b7848480830c5419c8b54802b0a7c013844100b613c40c78014806b009c0be8131008200d47948ca91f1e04e414f806f00a6097c93e844103023e2402dc3810c0a4c02029c131004e05f401a80411f1e0a7c0388ca9236601d40c040358082009c0be813100a6097c01a91b300b61dd414f817b00e2321c03ac33b0d62484a01ac02702fa00d2029c02702fa49f42874041804e05f4098817302e249f401ad1b30301009e0be807b00ea0104098803900a600d40ca819b1e8a3cfc76a8203016a49f40928e8503f2009c08c8f4f07e6150c69184071e9a0e0c7a8856b03d604a2029c17d00f601d40298041026200e472b8e511c52080c0c88e1324fa04946ff81f9004e04640aa8aaf1cbe357c326854301960ffc1f783891cba398410686c115e2028a03dc07500a601040988039023e021c06f812503f2067c04780bd018601ec0cb8e268187065c71240bd832e38ba047c1971c5901ee0618121045e1b04869845f020d01d60298041034604c401c817d00ea3d247aa8e33023e00d411780871e863d9c0cc825b040602d476e826f24fa04943b58e8d03f2009c30b8f6280eb014c02081a3026200e404389cf24fa04940fc81931136396c73780cb0d820a4c119888280a7068c098807b011e014c374807480a7023c02081a302fa04c48d9805301ae2af2047c041011e17cc2fd86e905d6210a047c07b0082031c1c481a3026200e40be91b300a6035c5008af514562a9429f86c10242080c58b8ac10ada2cdc32686a507964eec06180a303b206fc435407b8082031c1c481a3026200e40be83c5094e0ffc092810100a7031c08f8151015501060d18053018e01ec0928041036901ee02981a300f601060348571081e10548cd92eb0036005c812804080f7014c06381a30262048c0d592d1165a46cc13f87ba80a7021c0d1807b011e15c405e8053081e105423d9141003e4862029c0bd011e08040f481a3026200e40298b2d0ae2103c10f40bd8346023c2b8820103d204c401c927d00a6103c05e821f856a02e401e83cc811f01ec10081e9034604c4047927d1076014c06782c1244e48d2047d09f2286114c047869d046a1cac407821e846b427c8a18a771086187430f919f0f7501ee10081e9034604c433386750cde16b403d9143213e44f404784b700a60b041ae821f101e0f8453b407b8cde19d433385ad040207a40d18131007205f42b88235227a023c2128427096e01ec10fc0df0f7501ee06792d307aa087c03d82b524ca467c25884090172091c5274235807a38c40cf8f688403068c96841eb826200e4689800a83d3021c0d181310072129c0f4805313ba152c346826b0ae206cc0d882e283d304c401c932524fa08020d1c1310346079600485670383489c1188534834704c403880391a2614ca01bc0370b0905f6098817d14c1062629880090a6905f601c884a80df01bc0e040ed867e03b40a5d1b3059503b6076813ba4fa0c5a076c2f9097204c449180ed027605f429381fe81db03b427f813125a2052c2888513034604e459f414b89fe1444289814b023d03b627f8131034e079408f81e901da0624a3f92d11ede11042a341e989fe069c29b81e9058646cc7c585430a7e06447958f2d217224ca0f4c4ff03d2091ca3f859b25a107a627f82cb04ee13fc374947f1ede07a41b041e582620cac50f927d2366097a0d1c1a71e5213fc85c947f0bea18241e8824f03d636620a5c42328fe2cfc15885fd22fe0ca455040a9829604c2037c06f01522d0c1968bbe8153261c374813103460cb405490c710162f545bd86e9026243ac277807101ce14ca0d1cac9065a) (ReplayFast.packedGroup 6 0xa42df85d50bbe28343278657131900c600589fd00aa2704098824304da09ec4af90930c3e28344c682750bd900a69f6800b13fa01544e08131048609b413d868b078a1abc014921f090a178c04e867f00ba14044fa40299382078400589fd13d216bc02e89f4801b201c47489e8801700a405580290262090c136800d09a2002c2df85d5141a193c4c681e312c9002e0588047079219344fa89c10262090c33f8031094e002c1a040318a1a0b8490986c928ee013c01883910b7614cc8268004809f14340648533043a11340024047826219344e086690ce2290c16f82e1014a52843324029801a02c41ab400d801a1ba4073800d03fa0d5a006c04f06ae00a40988107131a27d42558025084600349db89c1021602cc07f80470bea0c4496f826d03060192014c131020e07dc01289f50956108c00693b713b2270408580ff016617d496f806300ca193401481b1036600d41538964816712844b0921e809f013c17381c9095e2762027c9f5138204c407f8243009e0be405480b3013a19fc40380250fba27a406685bf0b9603a2027c379009d02ce29b8131048627044fa86e901fe108c49a80c30d26157c4aa8f0701661b242a240b3838a02441a040b1853e009202ac2e7042900ce11381b1006606cc25381e700aa120ca779360815710a437480e70d6a1a4c689849709de03ec2cf40a7a7c21fba04fc341011b15ec47f864d047e07bc3fc4065853e018c2bd864d073612540988107068208fc0f7935301a201f401b826080c700fc098933f2942259201fc567067e002499f8567053e02a49b1803d951a0e548928340806f01240128369053e09741188061082e01941a083590eb900d6063825c80670dec0964025804a01a400884eb006600d42b88253285900ce00a86a109d60aba012c1fd004a004499f8032804b009400d403389d615da012c011255a170200fc2d104e2045a00ec5cf0b9a00ca00dc0270169005e1c583808023006c0cb80058096004409291610036001400e801f002a00948d980c70f7615a4119803d002e07f410340258036064c00e801b0022458406e815902ae007c0028e711cca15a400b81b70079007e00e801122c2006c025806301fa0374116822102aa4ba40c98d64803b0044025813100c60044025812501fa089c90f824b166e528c06786028023006c0c78005003e012c0968131002200941a38f01003a0404054817704da25941488227044a3bd2012c01b009603cc053809f1041007e00d80112366007c025815d02aa27ac06b8346803f063c6c7401d809600448d9801b000a007c0ad801c803f0be416a401d82ae02346bc401b803a00448d98005009601a400f80a7002a0a3400d8f431dba3d9c6d081310a0a045405d808d1eaa0cdc1558f49079a0dfc79c401b803e0074008803f000a012c034860b01ae15c405c842108fa4f8c980801b2641007e01f80250c16012c00e80112366009400f803f000a01a40ce87011db235f4739816f02da02cc0808569066e1934769807f0d820ed2012c04b1e86007400891b31b4202ec01283471dba043c00280691ece02ac3dd816d0ad23d547b1833707063d241e68203006d02ae0258f43003a00448d98da101763b740028069025a25947a483cd04aa0af4677401f809611ac002401d8096007400a800522720394071801f22c2037a00ec04b01564584a2086a10162467489c80e3085a1adc00e83370566410406c401da272007414a923f01b102c6058804a80c7466c11380fc807f12e400240178152012c19b800503fa018c0089219003a005c913803e80c70fdc002801507c6012c07982b30d4a417403140ab81561bac37480ef01aa325a077c0ab0dd60054374800501de02e48ba803c81df012c0ce8c55033e02c460c40ab8dd2182c37588210dd2325c04fc32d06e1012e47182cb0096458418b404b813e012c00285692165027e0258b710009012e02580150c4a0c5c9f084828097001404f85750d4211cc04f91b304ee02ac0989375107e09440778869046e0c4402540eb9d420fa2055c00509963dbc2bb409f862e00148a48072800b02ac1658121000a02ac04f91612366210c4914005826202ac1658005013e04149f09190800b03ac05480ab013e458409080f9000a210c0a5892281f302ac090814906ae210c2ac40eb867e02ae04f9143213e049439580ab01d6040c071838481d702ac04f9143213e1cac0908087066e521c09380eb0cd21a8a075c58f213e450c3959161041e115407883dd06ba29da055c09f015604940b19143002a0424081801d01c6462c0f680d984c609aa055c1210dd619d400a8849015623cc37581212366210c06c8c970cfe20841b88705057d00b607882cd0059027e09080eb002a0c5c04f8675109202ae35094770cd603e422a845307a603c204fc31701d60484008809f018e06ac8d98123026202ac30e80f1059a13da055c7e50155048e18b852b002103ae09483170022031c0d5812301d619448d282388253163c090827f062e004402f800b035604a485089eb08a2140c1aa82cc82530c5c008812101e23a8425a919a824351fc9138f6f074e24dca3b82ca81bf120c2ff85f700d21a8c17590af13dd037674681931c11004606f801080bf031c02f8109019e1fd400589dd01ba017c08480c70016277406787f500c2))) (q (q (ReplayFast.packedGroup 6 0xbe4002800b0022009400081b100d206cc98b846b0576007404280e1017a0a6c04086150e0600842df857d00fe0b5c26e864f176d008601293e5034a3f84045806a803b002c0088405001e0c44005801101864fe2007c04906e50036002801b0c6200bc892400b80160004006810700920d04002829f00124fa49098085001e1fbc050928f01d61394001400f853e018c884808c801b0444005c46b000a00242b38561036606c40008107006a014498b83672756193459b829b010a000c00e91210e0613940ba93c905760b1417e4003906e2a6c1978b068003002c000800303565282001c001010e455400280390016450c1138003001a42a4250931d035e165a006d155001a0012001c00122aa00140058003001b01c40184003800245540028039010e000a000c00b000a4554113800100e214cc006834104161e92006c0050016455400080710a661bac15082e10681001e1a082e104650006003801105d200140549155044e0d04061820b0036452c00080371981000600382f90016008c1138341058e02a400086eb09a2003431e90a90b7a128400986b314be16ec91f80210b2d00368aa80950632026c250861904f617b45ed870917a1002e01480270022002c14b800e8017001c0548027004a00a4008800d000a002c03e8097028a036c01980378316067403c400b800e02a40138025005200440068005001645843184027853e001c0028009005202a48aa834100da04449f48043001600dc0134043800a455402890ef01864c541ca402980620a7c01a802900a100c60088029a6365282003c00522aa053a000c007000200c400281fb00120044007d1550b820d040dc875c800f0004003803106b6003c013807d0052034c8a5814501b600cc01bd33f053e19341a9857a8067001466080730ad20d4c3264029801e001c013807d09cd009e29a8010801f00c4113800f014e120a007c0070062427429a801a8003001c018804f001e000484e8118801f003c0188007009e4bdc0199155008e000484e8027000a47e418389cb004600a2013c031000e013c03e800f25ee00dc8aa8047213a14bc00291f9028a036c17a8cc101e22a140eb8026801f00c4003804f25ee4c541138061018a47e41344001800a00c4003804f22aa011c0f1908700660c1c02a800f001a0002007d101001e0752000d1550062001c01b804f00aa00046609161246e18e2000d1f901e218f402180db08420ba411386eb02264204026800103da025c35b844308fd01560038188809f00d40084029821a07fc0d38066800f013c003802900620154058805100c60d6202ac04f000e00a41138533092e015411584830cd216dc1404055800e00a4018834105c200140279155029e1bac07b814105d21654a5093010c99013e8aa8047000a078c0198307000e00a4018802500220d0484782df01ea0b74011863d25ba08a408680bf1de900c6018804f000a455401c80070052021c99282b12941013e0189155000a00e40038029044e02bc241942d0121011e08d8333023900de15c807480670bf4199813c80634554002803923f2089c0438031094e00cc0579143090609a4063936109021504a774031a3f200d41728030806b062400240318052455400280390676021c17c81e300223f84a1693170b7e2b940188333027a046c164827b094218642ab82a28063455408e87bf03e652841b484b4805305fc19981a0804f1e14472400d800a452c33b800b804e062405a40078d76041c00280070016089c8aa94a10052001409e8587029a0bfc012801103fe04dc809873f0f2642540af400b800e05e419781c2800f0cd419981df0d76041c002822722aa52848548587236648f40f9811d05fa001c005828f038e0034014c071006a00da006c0251b86144c102400b8c32099a003c10705fa455408e82272152076c14e800d051e18642504005800a002c003400d8be24ef2005c3330499001600586a70052002c0188131001a11ac034870313f214d4002400d82620c34188826d0d160be4005800d243e4f9c1a082990e0600a400580310f2a0742018c00b0d4e00940588131001a487ca50803500ca1cc2014c00b0e0a19fc1208216801b0cd40054005801a147c00285752636528419a921e801b147c039829f066a06cc002921f21de5282005c02906ae002c0068a11005228548498a0d00622634023804904da0cc404e88050eda01644e04047801a284401880151042011c41240318c76187c05481072562123420d80150436145c1a1400b801a284431d800b13fa085426c90af13b100360148a150d06002c4fe800d09a2085426c89d9030e4f9420790af243e16fc9139369214a0d34506860d0b221f2c3d1804e801b00a41ab8031131a003450680290b4e5294327826d008e487c4f48633006226340068a0d0052160450a800b13fa0e8431487d9009f4cf44e0404780522854341800b13fa061c8aa8821069e4e7c3058392801b00c44c68581001627f430c800d002a027440389e907420fec250921e801b0124018898d0c2a00a450a8683001627f44108219001a100a018c0a9020e00540e78029020e208400a85a7008e073401883570c9a105428b8098808f02a430f9403243e0c8c4e04031820e208430f82110bc20e643f288248053002c4fe8131048609b402a80311422) (ReplayFast.packedGroup 5 0xc54008401d800609dc00dc0570021001e00d80110026008414f801d0c32001c25e81888043006c00b801322be000c0998344803b000c00d825f002e004c8af914300420ab2003c00304be005c8af801d0046001c1a4863d0c76466c0f880d88047016c008401d8022007414f83e8803b004400b915f005a14ca00dc0170036032c8a5801322be2c34135401b8022004c001817122d6015a00bc0130036327400b401b802e000c2ff8013056e0b64a5192dd015e06ea00bc01700220c540388023166d005e00b85ff0bee11b400840178bfe181c2fb8003002e0bac00e8b36802f0cf400840038036000c00d80110062015c21d9161078a00cc22087ef10c615544538533002e162a019c0010d1900c600d883b00020054018844122d2017a018c001001500be16c800a805b4894005402186f6002a00dc01b0042213c00d812b002207d4047401ba2c2008400d80a1005a452c3f7402d85ce041c04c80148037006c008833d078a039a010c021002200a412c801080534eac0c4402180220084003802905824b7c29983ad075600b40b9833d027e124c05b8014805b00840148813058100a68b0836a8043458401082e706d500868b0836b0022079401040279b16057476c4021802200248b081730042007c01482a50862105420b802701da102c9f685da804f002400f802701fe1b0458184e5034100a62b184cc804f002413986c10862158c060402384ae002a010c03b02a605a46be401f803e03fc24d84db09ca082200ec277050615fa00dc5330021004e0008014801f00440128146801b02a4000811e80171a3418c83250509001e374802c80070a7c00840018002003c04280a901c2185418880bd000a002c34d84e3222620243a081a705f20034009813705d21914809808900060594498800700a6006a003c0050016003419e8007081a10ba009c00b0002003c34d800506220034025833d06820b7c170801d0512120c30494a30a9e1b1c009831c803b001488187df0fde4a3c86b8b550c9a125c0e5400f867e0036007800b0002003419d80a90622021c0028071094e175405e869b010a03842df84e30c9e0a3c199832f156500362eb91210019003e0078125207e0042007c00b0002003c19d809306220014008923106760be40118087017a1a6c04280e10e121a2c271829b2916346498e84a705ee175440386850b7e23b412594c4801f000419b85d702ce44848489231017a0214070830900f5003601c80048017002c01280010022003c0548311018600741a085c1004219349f29363112a0032010c13500220094109823f070e43f400d867701a1007600783110152)) (q (ReplayFast.packedGroup 4 0x2a404383370006129c23585d5001a020c03e845904d5003600a800310da4e048a1814306c6074c13e400980060024054931700190026001800900ee003600184c51fde005400580690ace0fa411e400980064e042618fef002a1a840a180db09da00ac2294007802a001c0178340800f0f04001800701b6000433092e1001e002401e833e800f0004001800f007e19340228003001e00fc0a384c300124e0486680150d420264003838d00520d040c286b921265032003c0032296027a001c013001a001c00180990022001c0099375001a159c0204003801a11ac0068011053e000a006c013000e00349ba80a2801b00340084003800e000c0548170801b0cf4003861f002e29940548015277606f4037921c800f003400c8003000e11ac0d68276800f0044003853109de0962003c019000e000400a82d9244a0d0402f823b036900360098019078a001c008800d22961a84056400da33e032c132800d044614ca00cc01b000e005c19b8087001a448400c800b000606c400881f500120a7c913919d110e0fa41b582310602007c36080268033006c0038011062a159c003864d25d200648cf800d066e000c352947100220624159829f0cfa408a00dc01d2296008c01082a5003615dc24787ee804300840034023803a001c9a3840f0043) (ReplayFast.packedGroup 1 0x50002001c00a800b229e000c00481468017000c0a3800d00130024012800a801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28859 : (runProg 6 (evenMask 217) (s28859,get4 s28859 0) p28859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h31 h64 h78 h79 h88 h91 h95 h96 h103 h106 h120 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28859 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3874,Z7827,(R u1 Z9 1)⟩,⟨(R u4 Z986 4),(R Z4884 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2041,Z6006,Z2041,Z2041⟩,⟨(R u117 Z2747 117),Z6894,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4218,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),(R (R Z5221 u91 91) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,(R Z6246 u88 88),Z2239,Z2239⟩,⟨Z2946,(R Z7056 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z517,Z4496,Z517,Z517⟩,⟨Z1508,(R Z5447 u91 91),Z1508,Z1508⟩,⟨Z2402,(R Z6468 u88 88),Z2402,Z2402⟩,⟨(R u64 (R u31 Z3221 31) 64),Z7245,(R u64 (R u31 Z3221 31) 64),(R u64 (R u31 Z3221 31) 64)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4760 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1834 4),Z5705,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6750,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3596,(R Z7431 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3994 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),Z5076,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6050,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2784 117),Z6918,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4278,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1319,(R (R Z5267 u103 103) u127 127),Z1319,Z1319⟩,⟨(R u106 Z2281 106),(R Z6302 u88 88),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7082,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4592,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1551 u78 78),(R (R Z5498 u91 91) u127 127),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2418,Z6550,Z2418,Z2418⟩,⟨Z3375,Z7290,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4784 u78 78) u91 91),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u53 Z1885 53),(R (R Z5737 u103 103) u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2609,Z6776,Z2609,Z2609⟩,⟨Z3691,Z7480,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4044 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1102,(R Z5114 u127 127),Z1102,Z1102⟩,⟨(R u106 Z2175 106),Z6118,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u120 Z2891 120),Z6941,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4342 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1349,(R Z5324 u91 91),Z1349,Z1349⟩,⟨Z2330,Z6351,Z2330,Z2330⟩,⟨(R u64 Z3071 64),Z7148,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z645,(R Z4648 u127 127),Z645,Z645⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R Z5558 u127 127),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨Z2461,Z6654,Z2461,Z2461⟩,⟨Z3456,(R Z7339 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1945,Z5825,Z1945,Z1945⟩,⟨Z2668,Z6802,Z2668,Z2668⟩,⟨Z3741,(R Z7568 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4164,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1174,(R Z5182 u127 127),Z1174,Z1174⟩,⟨Z2198,(R Z6188 u88 88),Z2198,Z2198⟩,⟨(R u121 Z2930 121),Z6996,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4398,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1439 96),Z5406,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2363,Z6410,Z2363,Z2363⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7189,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z663,(R Z4706 u127 127),Z663,Z663⟩,⟨Z1765,(R Z5656 u103 103),Z1765,Z1765⟩,⟨Z2484,Z6726,Z2484,Z2484⟩,⟨Z3533,Z7384,Z3533,Z3533⟩⟩,⟨⟨Z935,(R (R Z4853 u78 78) u103 103),Z935,Z935⟩,⟨Z1969,(R Z5872 u127 127),Z1969,Z1969⟩,⟨Z2716,Z6859,Z2716,Z2716⟩,⟨Z3801,Z7724,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,Z7846,(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R Z4891 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2056 u56 56),Z6016,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u117 Z2751 117),Z6898,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,Z4230,Z228,Z228⟩,⟨(R u121 Z1280 121),Z5228,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2263 u42 42),Z6262,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u57 Z2951 57),Z7063,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4510 u127 127),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1518,(R (R (R Z5463 u91 91) u103 103) u127 127),Z1518,Z1518⟩,⟨Z2406,(R Z6478 u88 88),Z2406,Z2406⟩,⟨(R u64 Z3276 64),Z7254,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4765 u78 78),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u68 Z1848 68),(R Z5718 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6758,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3637,Z7447,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4005 u78 78) u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1065 117),Z5086,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2121 121),Z6074,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2788 117),Z6922,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4290,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1328,Z5290,Z1328,Z1328⟩,⟨Z2293,Z6312,Z2293,Z2293⟩,⟨(R u57 Z3011 57),(R Z7108 u88 88),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4610,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u31 (R u15 Z1567 15) 31),(R (R Z5507 u91 91) u127 127),(R u31 (R u15 Z1567 15) 31),(R u31 (R u15 Z1567 15) 31)⟩,⟨Z2428,Z6606,Z2428,Z2428⟩,⟨Z3382,Z7297,Z3382,Z3382⟩⟩,⟨⟨(R u15 Z765 15),(R Z4790 u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u117 Z1907 117),(R (R Z5752 u103 103) u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2623,Z6783,Z2623,Z2623⟩,⟨Z3719,(R Z7508 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4122,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1122,(R Z5145 u103 103),Z1122,Z1122⟩,⟨(R u106 Z2179 106),Z6142,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u120 (R Z2908 u88 88) 120),Z6956,(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4350 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1398,Z5333,Z1398,Z1398⟩,⟨Z2344,Z6364,Z2344,Z2344⟩,⟨Z3088,Z7167,Z3088,Z3088⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4664,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u65 Z1698 65),(R Z5565 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2465,Z6674,Z2465,Z2465⟩,⟨Z3470,Z7350,Z3470,Z3470⟩⟩,⟨⟨Z885,(R (R Z4825 u78 78) u127 127),Z885,Z885⟩,⟨Z1949,Z5835,Z1949,Z1949⟩,⟨Z2694,(R Z6823 u88 88),Z2694,Z2694⟩,⟨Z3763,Z7584,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4178,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5192 u127 127),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2216,Z6208,Z2216,Z2216⟩,⟨(R u121 Z2934 121),Z7019,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4410,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1479,(R Z5416 u127 127),Z1479,Z1479⟩,⟨(R Z2374 u42 42),Z6424,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7196,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z667,(R Z4726 u127 127),Z667,Z667⟩,⟨(R Z1813 u103 103),Z5673,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2491,Z6733,Z2491,Z2491⟩,⟨Z3547,Z7392,Z3547,Z3547⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4858 u78 78) u103 103) u127 127),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1974,Z5962,Z1974,Z1974⟩,⟨(R u53 Z2732 53),Z6871,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3809,Z7749,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3978 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R (R Z4897 u78 78) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2071,Z6030,Z2071,Z2071⟩,⟨(R u53 Z2760 53),Z6906,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z251,Z4244,Z251,Z251⟩,⟨Z1302,(R Z5234 u127 127),Z1302,Z1302⟩,⟨Z2267,Z6278,Z2267,Z2267⟩,⟨(R u121 Z2974 121),Z7071,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4522 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1527 96),(R Z5486 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u15 Z2410 15),Z6502,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3341,Z7274,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4769 u78 78) u91 91),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1857 68),(R Z5723 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2581,Z6764,Z2581,Z2581⟩,⟨Z3674,Z7465,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4018 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1079,(R Z5096 u91 91),Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z6086,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2818 53),Z6928,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4310 u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1337,(R Z5297 u127 127),Z1337,Z1337⟩,⟨Z2316,Z6330,Z2316,Z2316⟩,⟨(R u57 Z3015 57),Z7118,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4622,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u31 Z1571 31),Z5526,(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6622,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3413,Z7304,Z3413,Z3413⟩⟩,⟨⟨(R u96 Z803 96),(R Z4794 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1924,(R Z5795 u127 127),Z1924,Z1924⟩,⟨Z2645,Z6789,Z2645,Z2645⟩,⟨Z3729,Z7525,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4132 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1127,Z5166,Z1127,Z1127⟩,⟨(R u106 Z2184 106),Z6162,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2916 57),(R Z6972 u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z384 u88 88),(R Z4364 u91 91),(R Z384 u88 88),(R Z384 u88 88)⟩,⟨(R Z1419 u32 32),Z5356,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2348,Z6382,Z2348,Z2348⟩,⟨(R Z3099 u128 128),(R Z7176 u88 88),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z655,(R Z4672 u127 127),Z655,Z655⟩,⟨(R Z1736 u42 42),Z5575,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2469,Z6690,Z2469,Z2469⟩,⟨Z3491,Z7357,Z3491,Z3491⟩⟩,⟨⟨Z911,(R Z4843 u78 78),Z911,Z911⟩,⟨Z1959,(R Z5842 u127 127),Z1959,Z1959⟩,⟨Z2700,Z6834,Z2700,Z2700⟩,⟨Z3780,(R Z7648 u88 88),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4188 u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1205 u56 56),Z5205,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2224,Z6220,Z2224,Z2224⟩,⟨(R u121 Z2938 121),Z7031,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4472 u103 103),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1496 u95 95),(R Z5423 u91 91),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2380 106),Z6434,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3183,Z7205,Z3183,Z3183⟩⟩,⟨⟨Z671,(R Z4730 u127 127),Z671,Z671⟩,⟨(R Z1817 u103 103),Z5680,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2501 u128 128),Z6741,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3570,(R Z7399 u88 88),Z3570,Z3570⟩⟩,⟨⟨(R Z969 u91 91),(R Z4873 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1984,Z5972,Z1984,Z1984⟩,⟨(R u117 Z2738 117),Z6879,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3835,Z7755,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3987 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),Z5064,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2078 u103 103),Z6040,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6912,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4252 u127 127),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1313,Z5255,Z1313,Z1313⟩,⟨Z2274,Z6286,Z2274,Z2274⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7077,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4546 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1535,(R Z5492 u91 91),Z1535,Z1535⟩,⟨(R u15 Z2414 15),Z6524,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3357,Z7280,Z3357,Z3357⟩⟩,⟨⟨(R u31 (R u15 Z722 15) 31),(R Z4778 u78 78),(R u31 (R u15 Z722 15) 31),(R u31 (R u15 Z722 15) 31)⟩,⟨(R u68 Z1863 68),(R Z5730 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2601,Z6769,Z2601,Z2601⟩,⟨Z3683,Z7474,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4030 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1093,Z5108,Z1093,Z1093⟩,⟨(R u106 Z2167 106),Z6102,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u53 Z2822 53),Z6935,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4322 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u31 Z1342 31),(R Z5311 u127 127),(R u31 Z1342 31),(R u31 Z1342 31)⟩,⟨Z2321,Z6338,Z2321,Z2321⟩,⟨(R (R Z3050 u91 91) u127 127),Z7131,(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R u15 Z602 15),Z4638,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z5535 u103 103),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2456,Z6640,Z2456,Z2456⟩,⟨Z3422,Z7317,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4799 u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1935,(R Z5815 u127 127),Z1935,Z1935⟩,⟨Z2660,Z6795,Z2660,Z2660⟩,⟨Z3735,Z7543,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4143,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1135,Z5176,Z1135,Z1135⟩,⟨(R u106 Z2188 106),Z6178,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2926 57),Z6988,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4386,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1433 96),Z5394,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2356,Z6394,Z2356,Z2356⟩,⟨(R Z3103 u128 128),Z7183,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z659,Z4688,Z659,Z659⟩,⟨(R u106 Z1749 106),(R Z5585 u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u64 Z2473 64),Z6715,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3505,Z7374,Z3505,Z3505⟩⟩,⟨⟨Z916,(R (R Z4848 u78 78) u127 127),Z916,Z916⟩,⟨Z1965,Z5855,Z1965,Z1965⟩,⟨(R u120 Z2705 120),Z6842,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3786,(R Z7682 u88 88),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4198,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1235,(R Z5210 u91 91),Z1235,Z1235⟩,⟨Z2234,Z6234,Z2234,Z2234⟩,⟨(R u121 Z2942 121),Z7048,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4484,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1500,(R Z5428 u91 91),Z1500,Z1500⟩,⟨Z2388,(R Z6450 u88 88),Z2388,Z2388⟩,⟨(R Z3207 u128 128),Z7224,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4753 u78 78) u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1827 4),Z5691,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2505 u128 128),Z6745,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3589,Z7419,Z3589,Z3589⟩⟩,⟨⟨(R u4 Z978 4),(R Z4880 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2001,Z5986,Z2001,Z2001⟩,⟨(R u117 Z2742 117),Z6888,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3861,Z7805,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3875,Z7833,(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R Z4886 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2052,Z6010,Z2052,Z2052⟩,⟨(R u117 Z2748 117),Z6895,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4222,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),Z5223,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,Z6250,Z2240,Z2240⟩,⟨(R u57 Z2947 57),Z7057,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4502,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1509,(R Z5451 u91 91),Z1509,Z1509⟩,⟨Z2403,(R Z6470 u88 88),Z2403,Z2403⟩,⟨(R u64 Z3265 64),Z7250,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u31 (R u15 Z711 15) 31),(R Z4761 u78 78),(R u31 (R u15 Z711 15) 31),(R u31 (R u15 Z711 15) 31)⟩,⟨(R u4 Z1836 4),(R Z5706 u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6751,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3603,Z7439,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3996 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),Z5081,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6052,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2785 117),Z6919,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z304,Z4282,Z304,Z304⟩,⟨Z1320,Z5279,Z1320,Z1320⟩,⟨(R u106 Z2284 106),(R Z6304 u88 88),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z3000 57),Z7084,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4594,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u31 Z1564 31),(R Z5501 u91 91),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u15 Z2419 15),Z6552,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3376,Z7293,Z3376,Z3376⟩⟩,⟨⟨Z758,(R Z4785 u78 78),Z758,Z758⟩,⟨(R u53 Z1888 53),(R Z5740 u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2610,Z6779,Z2610,Z2610⟩,⟨Z3692,Z7483,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4046 u78 78) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1107,Z5132,Z1107,Z1107⟩,⟨(R u106 Z2176 106),(R Z6122 u88 88),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u120 Z2897 120),Z6942,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4344 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u31 Z1352 31),(R Z5325 u91 91),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2334,(R Z6354 u88 88),Z2334,Z2334⟩,⟨Z3072,Z7154,Z3072,Z3072⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4650,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z5559,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R u64 Z2462 64),Z6658,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3458,(R Z7340 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z864,(R (R Z4815 u78 78) u103 103),Z864,Z864⟩,⟨Z1946,Z5826,Z1946,Z1946⟩,⟨Z2669,Z6803,Z2669,Z2669⟩,⟨Z3743,(R Z7574 u88 88),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4166,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5186 u127 127),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2207,Z6190,Z2207,Z2207⟩,⟨(R u121 Z2931 121),Z6997,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4400,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1444 u91 91),(R Z5407 u127 127),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2364,Z6412,Z2364,Z2364⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7190 u88 88),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z664,(R Z4708 u127 127),Z664,Z664⟩,⟨Z1782,(R Z5660 u103 103),Z1782,Z1782⟩,⟨Z2485,Z6727,Z2485,Z2485⟩,⟨Z3534,Z7385,Z3534,Z3534⟩⟩,⟨⟨Z938,(R (R Z4854 u78 78) u103 103),Z938,Z938⟩,⟨Z1971,Z5899,Z1971,Z1971⟩,⟨(R u53 Z2724 53),Z6860,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3803,Z7727,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R Z4892 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2067,Z6018,Z2067,Z2067⟩,⟨(R u117 Z2752 117),Z6901,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z248,Z4232,Z248,Z248⟩,⟨(R Z1282 u91 91),Z5229,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2264 u42 42),Z6266,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z2953 57),Z7064,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4512 u127 127),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1519,(R Z5478 u91 91),Z1519,Z1519⟩,⟨Z2407,(R Z6484 u88 88),Z2407,Z2407⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z7266,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u31 (R u15 Z715 15) 31),(R Z4766 u78 78),(R u31 (R u15 Z715 15) 31),(R u31 (R u15 Z715 15) 31)⟩,⟨(R u68 Z1851 68),(R Z5719 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6759,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3641,Z7448,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4008 u78 78) u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5087 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2123 121),Z6076,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2789 117),Z6925,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4292,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1331,(R Z5291 u127 127),Z1331,Z1331⟩,⟨Z2295,Z6318,Z2295,Z2295⟩,⟨(R u57 Z3012 57),(R Z7112 u88 88),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4614,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u31 Z1568 31),(R (R Z5508 u91 91) u127 127),(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6610,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3384,Z7301,Z3384,Z3384⟩⟩,⟨⟨Z771,(R Z4791 u78 78),Z771,Z771⟩,⟨(R u117 Z1914 117),Z5789,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2634,Z6786,Z2634,Z2634⟩,⟨Z3722,(R Z7509 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4124,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1124 u88 88),(R Z5146 u103 103),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u106 Z2180 106),Z6146,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),Z6961,(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4352 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1404,Z5334,Z1404,Z1404⟩,⟨Z2345,Z6370,Z2345,Z2345⟩,⟨Z3092,Z7168,Z3092,Z3092⟩⟩,⟨⟨(R Z650 u78 78),Z4666,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1706,Z5566,Z1706,Z1706⟩,⟨(R u64 Z2466 64),Z6676,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3471,Z7354,Z3471,Z3471⟩⟩,⟨⟨Z890,(R (R Z4838 u78 78) u103 103),Z890,Z890⟩,⟨Z1950,(R Z5836 u127 127),Z1950,Z1950⟩,⟨(R u120 Z2697 120),(R Z6825 u88 88),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3775,Z7627,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4179,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5193 u91 91),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2220,Z6210,Z2220,Z2220⟩,⟨(R u121 Z2935 121),Z7023,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z436,Z4414,Z436,Z436⟩,⟨Z1481,(R Z5417 u127 127),Z1481,Z1481⟩,⟨(R u106 Z2375 106),Z6426,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7197,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z668,(R Z4727 u127 127),Z668,Z668⟩,⟨(R Z1814 u103 103),Z5677,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2493,(R Z6736 u88 88),Z2493,Z2493⟩,⟨Z3550,Z7393,Z3550,Z3550⟩⟩,⟨⟨Z966,(R Z4868 u78 78),Z966,Z966⟩,⟨Z1975,Z5964,Z1975,Z1975⟩,⟨(R u53 Z2735 53),Z6874,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3823,Z7750,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3980 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),(R Z4901 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u120 Z2072 120),Z6034,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u53 Z2761 53),Z6907,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z254,Z4246,Z254,Z254⟩,⟨Z1305,(R Z5247 u103 103),Z1305,Z1305⟩,⟨(R Z2268 u42 42),Z6280,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7072,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4524 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1528 96),(R (R Z5487 u91 91) u127 127),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u15 Z2411 15),Z6508,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3352,Z7275,Z3352,Z3352⟩⟩,⟨⟨(R u31 (R u15 Z719 15) 31),(R Z4770 u78 78),(R u31 (R u15 Z719 15) 31),(R u31 (R u15 Z719 15) 31)⟩,⟨(R u68 Z1859 68),(R (R Z5724 u103 103) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2582,Z6765,Z2582,Z2582⟩,⟨Z3675,Z7468,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4022 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,(R Z5099 u91 91),Z1087,Z1087⟩,⟨(R u106 Z2163 106),Z6088,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u53 Z2819 53),Z6929,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4312 u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1338,(R Z5302 u127 127),Z1338,Z1338⟩,⟨Z2318,Z6332,Z2318,Z2318⟩,⟨(R u121 Z3027 121),Z7123,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4624,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u31 (R u15 Z1572 15) 31),Z5529,(R u31 (R u15 Z1572 15) 31),(R u31 (R u15 Z1572 15) 31)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6630,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3415,Z7309,Z3415,Z3415⟩⟩,⟨⟨(R u96 Z804 96),(R Z4796 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1929,Z5800,Z1929,Z1929⟩,⟨Z2646,Z6790,Z2646,Z2646⟩,⟨Z3730,Z7527,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4134,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1128 u88 88),Z5169,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u106 Z2185 106),Z6170,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2917 57),(R Z6978 u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z387,(R (R Z4366 u91 91) u127 127),Z387,Z387⟩,⟨(R Z1420 u32 32),(R Z5362 u127 127),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2350,Z6384,Z2350,Z2350⟩,⟨(R Z3100 u128 128),Z7177,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z656,Z4676,Z656,Z656⟩,⟨(R u106 Z1740 106),(R Z5576 u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u64 Z2470 64),Z6694,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3493,Z7358,Z3493,Z3493⟩⟩,⟨⟨Z913,(R Z4844 u78 78),Z913,Z913⟩,⟨Z1961,(R Z5846 u127 127),Z1961,Z1961⟩,⟨Z2701,Z6835,Z2701,Z2701⟩,⟨Z3782,(R Z7649 u88 88),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4190,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5206,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2225,Z6222,Z2225,Z2225⟩,⟨(R u121 Z2939 121),Z7037,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4478,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1497 u95 95),(R Z5424 u91 91),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2382,Z6438,Z2382,Z2382⟩,⟨Z3203,Z7211,Z3203,Z3203⟩⟩,⟨⟨Z672,(R Z4731 u127 127),Z672,Z672⟩,⟨Z1818,Z5684,Z1818,Z1818⟩,⟨Z2502,Z6742,Z2502,Z2502⟩,⟨Z3583,Z7400,Z3583,Z3583⟩⟩,⟨⟨Z970,(R Z4874 u78 78),Z970,Z970⟩,⟨Z1986,Z5974,Z1986,Z1986⟩,⟨(R u117 Z2739 117),Z6884,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3837,Z7760,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3988 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),Z5070,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6913,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4254 u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1315,(R Z5257 u127 127),Z1315,Z1315⟩,⟨Z2278,Z6294,Z2278,Z2278⟩,⟨(R u121 Z2979 121),Z7078,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4550 u103 103) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1537 96),(R (R Z5493 u91 91) u127 127),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2415,Z6526,Z2415,Z2415⟩,⟨Z3359,Z7283,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z723 15),(R Z4781 u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1864 68),(R (R Z5731 u103 103) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2602,Z6773,Z2602,Z2602⟩,⟨Z3684,Z7475,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4032 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1097,Z5109,Z1097,Z1097⟩,⟨(R u106 Z2169 106),Z6106,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6936,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4334 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u31 Z1346 31),(R Z5312 u127 127),(R u31 Z1346 31),(R u31 Z1346 31)⟩,⟨Z2322,Z6340,Z2322,Z2322⟩,⟨Z3052,Z7132,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z603 15),Z4641,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R Z5539 u103 103),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R u64 Z2457 64),Z6642,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3427,Z7328,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4806 u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,(R Z5816 u127 127),Z1937,Z1937⟩,⟨Z2661,Z6796,Z2661,Z2661⟩,⟨Z3737,Z7549,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4154,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u31 Z1137 31),(R Z5177 u127 127),(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R u57 Z2927 57),Z6989,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4388,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1435,(R Z5396 u127 127),Z1435,Z1435⟩,⟨Z2357,(R Z6402 u88 88),Z2357,Z2357⟩,⟨(R Z3104 u128 128),Z7184,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z660,(R Z4690 u127 127),Z660,Z660⟩,⟨Z1750,(R Z5586 u127 127),Z1750,Z1750⟩,⟨(R u64 Z2474 64),Z6716,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3527,Z7379,Z3527,Z3527⟩⟩,⟨⟨Z917,(R (R Z4850 u78 78) u103 103),Z917,Z917⟩,⟨Z1966,(R Z5861 u127 127),Z1966,Z1966⟩,⟨Z2706,Z6843,Z2706,Z2706⟩,⟨Z3787,Z7694,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4200,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1239 57),(R Z5215 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2236,Z6236,Z2236,Z2236⟩,⟨(R u121 Z2943 121),Z7049,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4486,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1505,(R Z5429 u91 91),Z1505,Z1505⟩,⟨(R u106 Z2391 106),(R Z6454 u88 88),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3208 u128 128),(R Z7234 u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4754 u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1828 4),(R Z5692 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2506 u128 128),Z6746,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3593,(R Z7423 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u4 Z980 4),(R Z4881 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2003,Z5990,Z2003,Z2003⟩,⟨(R u117 Z2743 117),(R Z6889 u88 88),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3866,Z7812,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3876,Z7834,(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R Z4887 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2053 u56 56),Z6013,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2749 117),Z6896,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4226,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),(R Z5224 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z6254,Z2241,Z2241⟩,⟨(R u57 Z2948 57),Z7058,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4504,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1510,(R Z5452 u91 91),Z1510,Z1510⟩,⟨Z2404,(R Z6474 u88 88),Z2404,Z2404⟩,⟨(R u64 Z3267 64),Z7252,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4762 u78 78),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1837 4),(R Z5707 u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6753,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3613,Z7440,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4002 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),Z5082,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6054 u88 88),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2786 117),(R Z6920 u88 88),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z310,Z4286,Z310,Z310⟩,⟨Z1322,(R Z5284 u127 127),Z1322,Z1322⟩,⟨Z2285,Z6306,Z2285,Z2285⟩,⟨(R u57 Z3003 57),Z7085,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4596,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u31 (R u15 Z1565 15) 31),(R (R Z5502 u91 91) u127 127),(R u31 (R u15 Z1565 15) 31),(R u31 (R u15 Z1565 15) 31)⟩,⟨(R u15 Z2420 15),Z6554,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3378,(R Z7295 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z759 15),(R Z4787 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u117 Z1903 117),(R Z5741 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2611,(R Z6781 u88 88),Z2611,Z2611⟩,⟨Z3694,Z7484,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4047 u78 78) u127 127),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1110,Z5135,Z1110,Z1110⟩,⟨(R u106 Z2177 106),Z6126,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u120 Z2906 120) u128 128),Z6943,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4346 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u31 Z1358 31),(R (R Z5326 u91 91) u127 127),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2336,Z6358,Z2336,Z2336⟩,⟨Z3086,Z7159,Z3086,Z3086⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4652,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u1 Z1663 1),Z5563,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z6662,Z2463,Z2463⟩,⟨Z3462,Z7343,Z3462,Z3462⟩⟩,⟨⟨Z877,(R Z4823 u78 78),Z877,Z877⟩,⟨Z1947,(R Z5827 u127 127),Z1947,Z1947⟩,⟨Z2675,Z6814,Z2675,Z2675⟩,⟨Z3749,(R Z7575 u88 88),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4167,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5190,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2212,Z6202,Z2212,Z2212⟩,⟨(R u121 Z2932 121),Z6998,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4402,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z5411 u127 127),Z1447,Z1447⟩,⟨Z2368,Z6418,Z2368,Z2368⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7191,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z665,Z4722,Z665,Z665⟩,⟨Z1789,(R Z5661 u103 103),Z1789,Z1789⟩,⟨Z2487,Z6728,Z2487,Z2487⟩,⟨Z3545,Z7388,Z3545,Z3545⟩⟩,⟨⟨Z940,(R (R Z4856 u78 78) u103 103),Z940,Z940⟩,⟨Z1972,Z5954,Z1972,Z1972⟩,⟨(R u53 Z2725 53),Z6865,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3806,Z7730,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),(R (R Z4893 u78 78) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u120 Z2068 120),Z6020,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u53 Z2758 53),Z6902,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z249,Z4236,Z249,Z249⟩,⟨Z1288,Z5232,Z1288,Z1288⟩,⟨(R Z2265 u42 42),Z6270,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z2955 57),Z7065,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z546,(R Z4518 u103 103),Z546,Z546⟩,⟨Z1520,(R (R Z5480 u91 91) u127 127),Z1520,Z1520⟩,⟨(R u15 Z2408 15),(R Z6486 u88 88),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3331,Z7268,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4767 u78 78) u127 127),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1853 68),(R Z5720 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2560,Z6760,Z2560,Z2560⟩,⟨Z3642,Z7449,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4014 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5088 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2125 121),Z6082,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2806,Z6926,Z2806,Z2806⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4302,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1335,Z5293,Z1335,Z1335⟩,⟨Z2299,Z6322,Z2299,Z2299⟩,⟨(R u57 Z3013 57),(R Z7114 u88 88),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4618 u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u31 (R u15 Z1569 15) 31),(R Z5521 u103 103),(R u31 (R u15 Z1569 15) 31),(R u31 (R u15 Z1569 15) 31)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6614,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3388,Z7302,Z3388,Z3388⟩⟩,⟨⟨Z773,(R Z4792 u78 78),Z773,Z773⟩,⟨(R u117 Z1917 117),Z5793,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2635,Z6787,Z2635,Z2635⟩,⟨Z3725,Z7512,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4126,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1125 u88 88),(R (R Z5147 u103 103) u127 127),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u106 Z2181 106),Z6154,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),Z6967,(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4358 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1410,Z5338,Z1410,Z1410⟩,⟨Z2346,Z6374,Z2346,Z2346⟩,⟨Z3093,Z7173,Z3093,Z3093⟩⟩,⟨⟨Z653,Z4668,Z653,Z653⟩,⟨Z1712,Z5570,Z1712,Z1712⟩,⟨Z2467,Z6678,Z2467,Z2467⟩,⟨Z3475,Z7355,Z3475,Z3475⟩⟩,⟨⟨Z901,(R Z4841 u78 78),Z901,Z901⟩,⟨Z1952,(R Z5837 u127 127),Z1952,Z1952⟩,⟨(R u120 Z2698 120),(R Z6826 u88 88),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3776,(R Z7639 u88 88),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z175,Z4182,Z175,Z175⟩,⟨(R Z1181 u95 95),Z5194,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2221,Z6214,Z2221,Z2221⟩,⟨(R u121 Z2936 121),Z7027,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z440,Z4416,Z440,Z440⟩,⟨Z1490,(R Z5419 u91 91),Z1490,Z1490⟩,⟨Z2376,Z6430,Z2376,Z2376⟩,⟨Z3158,Z7198,Z3158,Z3158⟩⟩,⟨⟨Z669,(R Z4728 u127 127),Z669,Z669⟩,⟨Z1815,Z5678,Z1815,Z1815⟩,⟨Z2495,Z6737,Z2495,Z2495⟩,⟨Z3566,Z7395,Z3566,Z3566⟩⟩,⟨⟨(R Z967 u91 91),(R Z4869 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1976,Z5966,Z1976,Z1976⟩,⟨(R u53 Z2736 53),Z6876,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3830,Z7751,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3984 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R (R Z4902 u78 78) u127 127),Z1023,Z1023⟩,⟨(R u120 Z2073 120),Z6036,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u53 Z2762 53),Z6910,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z258,Z4248,Z258,Z258⟩,⟨Z1310,Z5250,Z1310,Z1310⟩,⟨(R u106 Z2269 106),Z6282,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z2976 121),Z7075,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4528 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1530 96),(R Z5488 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2412,Z6510,Z2412,Z2412⟩,⟨Z3353,Z7278,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4773 u78 78) u103 103),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1860 68),(R Z5725 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2585,(R Z6767 u88 88),Z2585,Z2585⟩,⟨Z3677,Z7470,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4024 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,(R Z5100 u91 91),Z1088,Z1088⟩,⟨(R u106 Z2164 106),Z6092,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u53 Z2820 53),Z6932,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4314 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1339,Z5305,Z1339,Z1339⟩,⟨Z2319,Z6334,Z2319,Z2319⟩,⟨(R u121 Z3028 121),Z7124,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4626,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u31 (R u15 Z1573 15) 31),(R Z5531 u127 127),(R u31 (R u15 Z1573 15) 31),(R u31 (R u15 Z1573 15) 31)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6634,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3417,Z7310,Z3417,Z3417⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4797 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1931,(R Z5801 u127 127),Z1931,Z1931⟩,⟨Z2649,Z6791,Z2649,Z2649⟩,⟨Z3732,Z7528,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4136,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1129,(R Z5171 u127 127),Z1129,Z1129⟩,⟨(R u106 Z2186 106),Z6172,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2918 57),(R Z6979 u88 88),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4368 u91 91) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1431 96),(R Z5366 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2351,Z6386,Z2351,Z2351⟩,⟨(R Z3101 u128 128),Z7178,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z657,Z4682,Z657,Z657⟩,⟨(R u106 Z1743 106),(R Z5580 u127 127),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u64 Z2471 64),Z6713,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3501,Z7359,Z3501,Z3501⟩⟩,⟨⟨Z914,(R Z4846 u78 78),Z914,Z914⟩,⟨Z1963,(R Z5851 u127 127),Z1963,Z1963⟩,⟨(R u120 Z2703 120),Z6836,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3783,(R Z7669 u88 88),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4194 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5207 u127 127),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2228,Z6224,Z2228,Z2228⟩,⟨(R u121 Z2940 121),Z7038,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4480,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1498,(R Z5425 u91 91),Z1498,Z1498⟩,⟨(R u106 Z2385 106),Z6440,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3205 u128 128),Z7212,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z676,(R Z4732 u127 127),Z676,Z676⟩,⟨(R u4 Z1822 4),Z5685,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2503 u128 128),Z6743,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3585,Z7407,Z3585,Z3585⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4875 u78 78) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1995,Z5978,Z1995,Z1995⟩,⟨(R u117 Z2740 117),Z6885,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3840,Z7763,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3990 u78 78) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R Z5072 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2095 57),Z6044,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6914,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R Z280 u78 78),Z4258,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1316,(R Z5265 u103 103),Z1316,Z1316⟩,⟨(R u106 Z2279 106),Z6296,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7079,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4552 u103 103) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1539 96),(R Z5496 u91 91),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u15 Z2416 15),Z6538,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3372,Z7284,Z3372,Z3372⟩⟩,⟨⟨(R u31 (R u15 Z724 15) 31),(R Z4782 u78 78),(R u31 (R u15 Z724 15) 31),(R u31 (R u15 Z724 15) 31)⟩,⟨(R u53 Z1874 53),(R Z5732 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2607,Z6774,Z2607,Z2607⟩,⟨Z3686,Z7476,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4038 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,Z5112,Z1098,Z1098⟩,⟨(R u106 Z2173 106),Z6110,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6939,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4336 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u31 Z1347 31),(R Z5313 u91 91),(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨Z2323,Z6342,Z2323,Z2323⟩,⟨(R u64 Z3069 64),Z7133,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z609,Z4642,Z609,Z609⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5540 u103 103),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2459,Z6644,Z2459,Z2459⟩,⟨Z3451,Z7329,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4810 u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1939,Z5821,Z1939,Z1939⟩,⟨Z2665,Z6798,Z2665,Z2665⟩,⟨Z3738,Z7554,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4158,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u31 Z1146 31),Z5180,(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨Z2194,Z6184,Z2194,Z2194⟩,⟨(R u57 Z2928 57),Z6994,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4390,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1436,Z5401,Z1436,Z1436⟩,⟨Z2358,(R Z6404 u88 88),Z2358,Z2358⟩,⟨Z3105,Z7185,Z3105,Z3105⟩⟩,⟨⟨Z661,(R Z4692 u127 127),Z661,Z661⟩,⟨(R u106 Z1755 106),(R Z5654 u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2481,Z6718,Z2481,Z2481⟩,⟨Z3530,Z7380,Z3530,Z3530⟩⟩,⟨⟨Z924,(R (R Z4851 u78 78) u103 103),Z924,Z924⟩,⟨Z1967,(R Z5862 u127 127),Z1967,Z1967⟩,⟨(R u120 Z2709 120),Z6844,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3789,Z7714,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4206,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1242 57),(R Z5219 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2237,Z6238,Z2237,Z2237⟩,⟨(R u121 Z2944 121),Z7050,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z493,Z4488,Z493,Z493⟩,⟨Z1506,(R (R Z5430 u91 91) u127 127),Z1506,Z1506⟩,⟨(R Z2398 u78 78),(R Z6456 u88 88),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3209,(R Z7235 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u31 (R u15 Z708 15) 31),(R Z4756 u78 78),(R u31 (R u15 Z708 15) 31),(R u31 (R u15 Z708 15) 31)⟩,⟨(R u4 Z1831 4),Z5696,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2507,Z6748,Z2507,Z2507⟩,⟨Z3594,(R Z7428 u88 88),Z3594,Z3594⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4882 u78 78) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨(R u117 Z2744 117),Z6890,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3868,Z7819,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3877,Z7837,(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R (R Z4888 u78 78) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2055 u56 56),Z6014,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2750 117),Z6897,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z225,Z4228,Z225,Z225⟩,⟨(R u121 Z1279 121),Z5226,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z6256,Z2242,Z2242⟩,⟨(R u57 Z2950 57),Z7062,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4506,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1517,(R (R Z5453 u91 91) u127 127),Z1517,Z1517⟩,⟨(R u15 Z2405 15),(R Z6476 u88 88),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u64 Z3270 64),Z7253,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u31 (R u15 Z713 15) 31),(R Z4763 u78 78),(R u31 (R u15 Z713 15) 31),(R u31 (R u15 Z713 15) 31)⟩,⟨(R u4 Z1838 4),(R Z5717 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6756,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3620,Z7441,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4004 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1064 117),Z5085,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6070,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 Z2787 117),Z6921,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4288,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1326,Z5289,Z1326,Z1326⟩,⟨Z2287,Z6310,Z2287,Z2287⟩,⟨(R u57 Z3010 57),Z7103,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4598,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u31 Z1566 31),(R Z5506 u91 91),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R u15 Z2421 15),Z6602,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3380,Z7296,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4788 u78 78) u103 103),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u117 Z1905 117),(R (R Z5751 u103 103) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2613,Z6782,Z2613,Z2613⟩,⟨Z3696,Z7491,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4048 u78 78) u127 127),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1119,(R Z5137 u127 127),Z1119,Z1119⟩,⟨(R u106 Z2178 106),Z6138,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),Z6955,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4348 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1394,Z5328,Z1394,Z1394⟩,⟨Z2342,Z6362,Z2342,Z2342⟩,⟨Z3087,Z7163,Z3087,Z3087⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4656,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),Z5564,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2464 64),Z6666,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3464,Z7349,Z3464,Z3464⟩⟩,⟨⟨Z882,(R Z4824 u78 78),Z882,Z882⟩,⟨Z1948,(R Z5831 u127 127),Z1948,Z1948⟩,⟨(R u120 Z2693 120),(R Z6819 u88 88),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3756,Z7578,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4168,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1178 u88 88),(R Z5191 u127 127),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2215,Z6206,Z2215,Z2215⟩,⟨(R u121 Z2933 121),Z7018,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4404,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1472,Z5415,Z1472,Z1472⟩,⟨(R Z2370 u42 42),Z6422,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7192,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z666,Z4724,Z666,Z666⟩,⟨Z1790,(R (R Z5662 u103 103) u127 127),Z1790,Z1790⟩,⟨Z2489,Z6732,Z2489,Z2489⟩,⟨Z3546,Z7389,Z3546,Z3546⟩⟩,⟨⟨Z950,(R (R Z4857 u78 78) u103 103),Z950,Z950⟩,⟨Z1973,Z5958,Z1973,Z1973⟩,⟨(R u53 Z2731 53),Z6870,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3808,Z7745,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3891,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R Z4896 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u120 Z2070 120),Z6022,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u53 Z2759 53),(R Z6905 u88 88),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z250,Z4242,Z250,Z250⟩,⟨Z1300,Z5233,Z1300,Z1300⟩,⟨(R Z2266 u42 42),Z6274,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2973 121),(R Z7070 u88 88),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4520 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1521 u32 32),(R Z5485 u91 91),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2409,Z6494,Z2409,Z2409⟩,⟨Z3337,Z7269,Z3337,Z3337⟩⟩,⟨⟨(R u31 (R u15 Z717 15) 31),(R Z4768 u78 78),(R u31 (R u15 Z717 15) 31),(R u31 (R u15 Z717 15) 31)⟩,⟨(R u68 Z1854 68),(R Z5722 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2576,Z6761,Z2576,Z2576⟩,⟨Z3671,Z7450,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4016 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,(R Z5095 u91 91),Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z6084,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2817 53),Z6927,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z334,Z4306,Z334,Z334⟩,⟨Z1336,Z5296,Z1336,Z1336⟩,⟨Z2302,Z6326,Z2302,Z2302⟩,⟨(R u57 Z3014 57),(R Z7115 u88 88),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4620 u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u31 (R u15 Z1570 15) 31),Z5525,(R u31 (R u15 Z1570 15) 31),(R u31 (R u15 Z1570 15) 31)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6618,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3412,Z7303,Z3412,Z3412⟩⟩,⟨⟨(R Z784 u32 32),(R Z4793 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1919 u103 103),Z5794,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2639,Z6788,Z2639,Z2639⟩,⟨Z3727,Z7518,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4130 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1126 u88 88),Z5159,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u106 Z2183 106),Z6158,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),Z6968,(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4362 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1415 u32 32),(R Z5339 u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2347,Z6378,Z2347,Z2347⟩,⟨Z3098,Z7175,Z3098,Z3098⟩⟩,⟨⟨Z654,(R Z4670 u127 127),Z654,Z654⟩,⟨(R Z1734 u42 42),(R Z5571 u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u64 Z2468 64),Z6682,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3489,Z7356,Z3489,Z3489⟩⟩,⟨⟨Z908,(R Z4842 u78 78),Z908,Z908⟩,⟨Z1954,Z5841,Z1954,Z1954⟩,⟨(R u120 Z2699 120),Z6829,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3778,(R Z7646 u88 88),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4186 u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1203 u32 32),Z5201,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2222,Z6218,Z2222,Z2222⟩,⟨(R u121 Z2937 121),Z7028,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z461,(R Z4418 u127 127),Z461,Z461⟩,⟨(R Z1495 u95 95),(R Z5422 u91 91),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2379 106),Z6432,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u64 Z3174 64),Z7199,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z670,(R Z4729 u127 127),Z670,Z670⟩,⟨(R Z1816 u103 103),(R Z5679 u127 127),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2498,Z6738,Z2498,Z2498⟩,⟨Z3568,Z7398,Z3568,Z3568⟩⟩,⟨⟨(R Z968 u91 91),(R Z4871 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1982,Z5970,Z1982,Z1982⟩,⟨(R u117 Z2737 117),Z6878,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3833,Z7754,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3986 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),(R (R Z4903 u78 78) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u120 Z2076 120),Z6038,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u53 Z2763 53),Z6911,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4250 u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1311,Z5253,Z1311,Z1311⟩,⟨(R u106 Z2271 106),Z6284,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2977 121),Z7076,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4542 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1531,(R Z5491 u91 91),Z1531,Z1531⟩,⟨Z2413,Z6518,Z2413,Z2413⟩,⟨Z3355,Z7279,Z3355,Z3355⟩⟩,⟨⟨(R u31 (R u15 Z721 15) 31),(R Z4777 u78 78),(R u31 (R u15 Z721 15) 31),(R u31 (R u15 Z721 15) 31)⟩,⟨(R u68 Z1862 68),(R Z5729 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2598,Z6768,Z2598,Z2598⟩,⟨Z3682,Z7471,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4026 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1090,(R (R Z5101 u91 91) u127 127),Z1090,Z1090⟩,⟨(R u106 Z2166 106),Z6094,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u53 Z2821 53),Z6933,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4316 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1340,Z5310,Z1340,Z1340⟩,⟨Z2320,Z6336,Z2320,Z2320⟩,⟨(R u121 Z3039 121),Z7125,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z599,Z4628,Z599,Z599⟩,⟨(R u96 Z1644 96),(R Z5534 u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2454,Z6638,Z2454,Z2454⟩,⟨Z3418,Z7316,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4798 u78 78) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1933,(R Z5806 u127 127),Z1933,Z1933⟩,⟨Z2658,Z6793,Z2658,Z2658⟩,⟨Z3733,Z7540,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4142,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u31 Z1134 31),Z5172,(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨(R u106 Z2187 106),Z6174,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2920 57),Z6982,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4374,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1432 96),(R (R Z5372 u103 103) u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2352,Z6390,Z2352,Z2352⟩,⟨Z3102,Z7182,Z3102,Z3102⟩⟩,⟨⟨Z658,Z4686,Z658,Z658⟩,⟨(R u106 Z1746 106),Z5584,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2472,Z6714,Z2472,Z2472⟩,⟨Z3503,Z7373,Z3503,Z3503⟩⟩,⟨⟨Z915,(R Z4847 u78 78),Z915,Z915⟩,⟨Z1964,(R Z5852 u127 127),Z1964,Z1964⟩,⟨(R u120 Z2704 120),Z6837,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3784,(R Z7674 u88 88),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4196 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5208 u91 91),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2233,Z6226,Z2233,Z2233⟩,⟨(R u121 Z2941 121),Z7043,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4482,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1499 u95 95),(R Z5426 u91 91),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 Z2386 106),Z6442,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3206 u128 128),Z7223,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z677,(R Z4752 u78 78),Z677,Z677⟩,⟨(R u4 Z1825 4),(R Z5686 u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2504 u128 128),Z6744,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3586,Z7408,Z3586,Z3586⟩⟩,⟨⟨(R u4 Z976 4),(R Z4876 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1998,(R Z5982 u88 88),Z1998,Z1998⟩,⟨(R u117 Z2741 117),Z6886,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3854,Z7766,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3992 u78 78) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),Z5074,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2100 57),Z6046,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6917,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z281,Z4266,Z281,Z281⟩,⟨Z1317,(R Z5266 u103 103),Z1317,Z1317⟩,⟨(R u106 Z2280 106),Z6298,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z2981 121),Z7080,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4590,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1541 96),(R Z5497 u91 91),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u15 Z2417 15),Z6546,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3373,Z7287,Z3373,Z3373⟩⟩,⟨⟨(R u31 (R u15 Z725 15) 31),(R (R Z4783 u78 78) u127 127),(R u31 (R u15 Z725 15) 31),(R u31 (R u15 Z725 15) 31)⟩,⟨(R u53 Z1879 53),(R Z5736 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2608,Z6775,Z2608,Z2608⟩,⟨Z3690,Z7479,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4042 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,Z5113,Z1101,Z1101⟩,⟨(R u106 Z2174 106),Z6114,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u117 Z2845 117),Z6940,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4338 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u31 Z1348 31),(R Z5320 u91 91),(R u31 Z1348 31),(R u31 Z1348 31)⟩,⟨Z2325,Z6350,Z2325,Z2325⟩,⟨(R u64 Z3070 64),Z7134,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4646 u127 127),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R Z5541 u103 103) u127 127),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨(R u64 Z2460 64),Z6646,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3455,(R Z7333 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4811 u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1942,(R Z5822 u127 127),Z1942,Z1942⟩,⟨Z2666,Z6800,Z2666,Z2666⟩,⟨Z3739,Z7561,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4162,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1167,Z5181,Z1167,Z1167⟩,⟨Z2196,(R Z6186 u88 88),Z2196,Z2196⟩,⟨(R u57 Z2929 57),Z6995,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4394,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1438 96),(R Z5402 u127 127),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2362,Z6406,Z2362,Z2362⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7188,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z662,Z4702,Z662,Z662⟩,⟨Z1761,(R Z5655 u103 103),Z1761,Z1761⟩,⟨Z2482,Z6721,Z2482,Z2482⟩,⟨Z3531,Z7383,Z3531,Z3531⟩⟩,⟨⟨Z926,(R (R Z4852 u78 78) u103 103),Z926,Z926⟩,⟨Z1968,(R Z5868 u127 127),Z1968,Z1968⟩,⟨(R u120 Z2710 120),Z6845,(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3791,Z7719,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4212 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1248 57),(R Z5220 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,Z6242,Z2238,Z2238⟩,⟨(R u121 Z2945 121),Z7053,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4490,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1507,(R Z5446 u91 91),Z1507,Z1507⟩,⟨Z2401,(R Z6462 u88 88),Z2401,Z2401⟩,⟨(R u64 (R u31 Z3220 31) 64),Z7244,(R u64 (R u31 Z3220 31) 64),(R u64 (R u31 Z3220 31) 64)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4757 u78 78) u103 103),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u4 Z1833 4),(R Z5697 u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6749,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3595,(R Z7430 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u4 Z984 4),(R Z4883 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2032,Z6002,Z2032,Z2032⟩,⟨(R u117 Z2745 117),Z6891,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3873,Z7823,Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28859 ok28859)
