import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s37756 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408175) (lf 7305658328797149446158) (lf 90117)) (node (lf 29140078370853) (lf 98965106933812) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047159881) (lf 139650057617460) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642341) (lf 1144031965579231290) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1384593) (lf 3490145) (lf 7231817313704694988822) (lf 1384593)) (node (lf 90673421184014633310388236) (lf 139651667558405) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 936862535504150670) (lf 1080989265498603620) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1957999) (lf 139653278367834) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 8925921308) (lf 96767761055776) (lf 14026940557)) (node (lf 103916265447573) (lf 10603560988) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269854691476) (lf 136347495645228) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8389599349) (lf 15235022880) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738724379) (lf 98964972404780) (lf 7305757431078695960632) (lf 50031738724379)) (node (lf 1433759) (lf 1117005965339246620) (lf 1433759) (lf 1433759)) (node (lf 192420978016334) (lf 7600977391653600460852) (lf 192420978016334) (lf 192420978016334)) (node (lf 1139548161054703836) (lf 82472767504396) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335431) (lf 3227961) (lf 127552879132686) (lf 1335431)) (node (lf 56628540203047) (lf 102263507337270) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 102265185321018) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803241) (lf 8412643151291691417676) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624270987) (lf 3391851) (lf 103364159832086) (lf 13624270987)) (node (lf 131403519221903) (lf 139652339114070) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553310987325458780586000) (lf 918829986595848236) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040714415) (lf 1144050660095754340) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 138547391594524) (lf 7969741127546529169444) (lf 12013756563)) (node (lf 31339772813337) (lf 95660598984732) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441649815) (lf 8264952088618760306734) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 11811971120) (lf 2023543) (lf 2023543))) (node (node (lf 33537319477275) (lf 125353251864620) (lf 1044956072446328892) (lf 33537319477275)) (node (lf 12416589985) (lf 139653009899548) (lf 12416589985) (lf 12416589985)) (node (lf 1013430876934635680) (lf 1080962874132348980) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293449) (lf 6493992581253686394892) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1613957) (lf 3162439) (lf 6936696429023057936404) (lf 1613957)) (node (lf 3825541157) (lf 927843786745823290) (lf 3825541157) (lf 3825541157)) (node (lf 112713566560397) (lf 139651668230220) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941731) (lf 1144046260438564940) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 3375481) (lf 6789149501329412243482) (lf 1171471)) (node (lf 16174686383) (lf 1080987064797626464) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353681) (lf 102258474139692) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587504) (lf 1130506869958737932) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10256777044238889312262) (lf 102265185058823) (lf 107763145932836) (lf 10256777044238889312262)) (node (lf 1531963) (lf 927840484519739420) (lf 1531963) (lf 1531963)) (node (lf 12691792317210438467608) (lf 9150503890549486485550) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13872496543863466164312) (lf 16845865020) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805829783) (lf 95666437537838) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 113260301500460) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132901) (lf 139650459451446) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162391) (lf 6936804511016068513804) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204817) (lf 3342673) (lf 6936804515414115024916) (lf 204817)) (node (lf 1400875) (lf 1116994970222804997) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 1135024764445753430) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389533805) (lf 8855446079352376918102) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140973581) (lf 9060057093) (lf 990906277566218266) (lf 1140973581)) (node (lf 33538930286613) (lf 1080990363332509798) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832836819) (lf 1008918473160097836) (lf 14832836819) (lf 14832836819)) (node (lf 2056437) (lf 1022405086409916438) (lf 2056437) (lf 2056437))) (node (node (lf 5972893717) (lf 131951999623280) (lf 14765309990) (lf 5972893717)) (node (lf 68723570860085) (lf 963872580610506780) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711885001) (lf 1144046258425298990) (lf 16711885001) (lf 16711885001)) (node (lf 1121530463204868280) (lf 990869992742436876) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 123705863954577) (lf 1135002772535476270) (lf 123705863954577) (lf 123705863954577)) (node (lf 118211393151171) (lf 1008901984646594606) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608413863) (lf 139653412601910) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277089) (lf 118756651761676) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 155655) (lf 3211569) (lf 7305739393590442262542) (lf 155655)) (node (lf 88255274378863047984037892) (lf 1026919677798285317) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012103) (lf 117658348077110) (lf 15638012103) (lf 15638012103)) (node (lf 136904835916005) (lf 1116994970223067194) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1646761) (lf 3424613) (lf 84672461881366) (lf 1646761)) (node (lf 1433647) (lf 113255738097669) (lf 1433647) (lf 1433647)) (node (lf 1071970524325265550) (lf 1117019162029260902) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449927759) (lf 139654620708954) (lf 7449927759) (lf 7449927759))) (node (node (lf 7674638256168252850316) (lf 112159112134684) (lf 990895282852429856) (lf 7674638256168252850316)) (node (lf 6936804533563976614036) (lf 102265185058844) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 139653009899564) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 1022418281489170468) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404368996933625331722) (lf 9060139052) (lf 114361557975096) (lf 10404368996933625331722)) (node (lf 17114292383) (lf 1035945568885194780) (lf 17114292383) (lf 17114292383)) (node (lf 6510223393) (lf 8486421107193269551156) (lf 6510223393) (lf 6510223393)) (node (lf 9335178535360133824700) (lf 6936669403027247153164) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597579) (lf 3391803) (lf 7305586274501646270484) (lf 1597579)) (node (lf 127005338427555) (lf 125353251864630) (lf 127005338427555) (lf 127005338427555)) (node (lf 927853687049044106) (lf 1080966175754420282) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9150634525732254580904) (lf 8855401037858544992332) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1155085) (lf 3539307) (lf 14765178902) (lf 1155085)) (node (lf 11745419407) (lf 125353251864666) (lf 11745419407) (lf 11745419407)) (node (lf 114912858316945) (lf 139649654046764) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129722499121) (lf 1144050660229972070) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 29139004497941) (lf 17046757404) (lf 7231916400593078714404) (lf 29139004497941)) (node (lf 66524279119913) (lf 113254932512796) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108004270019068102) (lf 9150395804158429397038) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7986798679) (lf 846777891659677752) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888187405) (lf 131950321729580) (lf 114362363281476) (lf 18143888187405)) (node (lf 13356277955) (lf 1117019159478976540) (lf 13356277955) (lf 13356277955)) (node (lf 811043) (lf 9298167918430513791028) (lf 811043) (lf 811043)) (node (lf 3244301) (lf 7969732107153134878732) (lf 3244301) (lf 3244301)))) (node (node (node (lf 581639) (lf 3342663) (lf 8560009907512451268628) (lf 581639)) (node (lf 7046897705) (lf 102260621656069) (lf 7046897705) (lf 7046897705)) (node (lf 114912724033677) (lf 1026933975342153806) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958115) (lf 1144031966921408590) (lf 1958115) (lf 1958115))) (node (node (lf 81605370723237347941498886) (lf 3473785) (lf 7674638252865355120666) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 1035953267547095140) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 17046093868) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085497268139327664) (lf 1022408384407977998) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 711652314142883974) (lf 117658348077061) (lf 6789194543922755797030) (lf 711652314142883974)) (node (lf 94905178115550791936065562) (lf 1026919677798285340) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272279) (lf 8265105211006091182126) (lf 15101272279) (lf 15101272279)) (node (lf 136905775456473) (lf 16845946950) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10671579279) (lf 837765197262700590) (lf 10671579279) (lf 10671579279)) (node (lf 15369609413) (lf 125354929586220) (lf 15369609413) (lf 15369609413)) (node (lf 9003074085041039229092) (lf 139651667558454) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293463) (lf 7969840193544191967244) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598057) (lf 3277145) (lf 990895282047123476) (lf 598057)) (node (lf 3959775267) (lf 1135009369739460666) (lf 3959775267) (lf 3959775267)) (node (lf 7449747535) (lf 126454441230426) (lf 7449747535) (lf 7449747535)) (node (lf 7315693645) (lf 9298194958719975735382) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731789) (lf 17046757381) (lf 127553684439066) (lf 2214731789)) (node (lf 93091568025198314593337380) (lf 139653412855910) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832787605) (lf 1135019264605519916) (lf 14832787605) (lf 14832787605)) (node (lf 2056439) (lf 16845553686) (lf 2056439) (lf 2056439))) (node (node (lf 10268893333) (lf 136350046150776) (lf 990895283926171696) (lf 10268893333)) (node (lf 33538661785629) (lf 1080966172666970140) (lf 33538661785629) (lf 33538661785629)) (node (lf 9150593986187843141784) (lf 918833285130797108) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1007675) (lf 6051198665889813790732) (lf 1007675) (lf 1007675))) (node (node (lf 1008894837821472912) (lf 139649654775854) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8486466154191170060422) (lf 1135002774213197870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 7600977394952135344186) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326245) (lf 81373390077966) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 103363622961166) (lf 286739)) (node (lf 810740302977712260) (lf 1080962874132037637) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14564335817) (lf 126454441230390) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404841) (lf 9298167921729048674362) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1812045835) (lf 3359079) (lf 90170020102166) (lf 1812045835)) (node (lf 11142328842871013457934) (lf 1135020364855738446) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 53331750412361) (lf 1135039058096914544) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114734831) (lf 1144040764222521440) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812127763) (lf 123151744991239) (lf 108862389141536) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 10603937820) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401623) (lf 139653412601900) (lf 5973401623) (lf 5973401623)) (node (lf 2040053) (lf 16845668388) (lf 2040053) (lf 2040053))) (node (node (lf 837756402512576650) (lf 112155286667269) (lf 107764756545596) (lf 837756402512576650)) (node (lf 1548465) (lf 126450683035676) (lf 1548465) (lf 1548465)) (node (lf 123709890961569) (lf 7896134304032744914996) (lf 123709890961569) (lf 123709890961569)) (node (lf 3416479) (lf 84671790792716) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 6789095454835348815892) (lf 7158066364012550996100)) (node (lf 1035923583082487942) (lf 138547391594550) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12249124497688531386436) (lf 927853684028194892) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893003) (lf 8412724216084984234060) (lf 893003) (lf 893003))) (node (node (lf 81000833945388945089052676) (lf 3441009) (lf 7674566195271317061658) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 17046388741) (lf 1450033) (lf 1450033)) (node (lf 123709085573265) (lf 963869282075574316) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510795824) (lf 1144052860461219960) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10182836931263069331460) (lf 98966650126341) (lf 8560081973902582349860) (lf 10182836931263069331460)) (node (lf 12416622761) (lf 125351036813340) (lf 12416622761) (lf 12416622761)) (node (lf 1108004270018969750) (lf 1008901980485500974) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16712130791) (lf 16845832248) (lf 16712130791) (lf 16712130791))) (node (node (lf 10478020867438799962132) (lf 138547391594540) (lf 114362497499206) (lf 10478020867438799962132)) (node (lf 8338874188302428700867) (lf 139654083772444) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 1144040761269731380) (lf 1859747) (lf 1859747)) (node (lf 3244303) (lf 6936723446222775697420) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1630343) (lf 3457357) (lf 990882087907393556) (lf 1630343)) (node (lf 15637749927) (lf 1008908580172857402) (lf 15637749927) (lf 15637749927)) (node (lf 121509793800333) (lf 1135020366399242318) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859787) (lf 1144037464479629390) (lf 1859787) (lf 1859787))) (node (node (lf 113811198697611) (lf 3391869) (lf 990893083426488346) (lf 113811198697611)) (node (lf 12550840499) (lf 1117018059967332357) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 1026922976333217836) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 1022401787740766228) (lf 974947) (lf 974947))) (node (node (lf 963857191810515078) (lf 123155906297861) (lf 8560118003799113007142) (lf 963857191810515078)) (node (lf 103916399648923) (lf 102258474139676) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622509769) (lf 139649654407214) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641238713) (lf 16846094424) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1297054836503805968) (lf 1008901980485435397) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 56630687899719) (lf 138549069316140) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 123151745499190) (lf 1892455) (lf 1892455)) (node (lf 3277083) (lf 990899679556829196) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253511) (lf 3440987) (lf 108861583835156) (lf 1253511)) (node (lf 12550758539) (lf 112156226453509) (lf 12550758539) (lf 12550758539)) (node (lf 100949364581849158054887438) (lf 17046945882) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315497005) (lf 1144050659156230230) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 8925839388) (lf 90170691190816) (lf 5436088337)) (node (lf 93091568025198314593222676) (lf 139654083960944) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443449541) (lf 1008919572671741996) (lf 16443449541) (lf 16443449541)) (node (lf 2056419) (lf 1022420479841370138) (lf 2056419) (lf 2056419))) (node (node (lf 10805780629) (lf 17046945797) (lf 107763951239216) (lf 10805780629)) (node (lf 12685107381) (lf 927853678659469340) (lf 12685107381) (lf 12685107381)) (node (lf 16980386013) (lf 139650056765492) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 7231790286609372577804) (lf 2072701) (lf 2072701))) (node (node (lf 11208532131) (lf 837768495663366196) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 927840489888661556) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243941) (lf 9150503897146556252218) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309863) (lf 990876589946519566) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 990906276760911886) (lf 1204357)) (node (lf 1026919682362613892) (lf 1116991671687872519) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5302231115) (lf 17046945846) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388457) (lf 9298239979323086733370) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476770955) (lf 3228009) (lf 101165136543766) (lf 11476770955)) (node (lf 97318524510351) (lf 139651802259534) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192781) (lf 139654889455740) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 9298194966416557129828) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 126452897726492) (lf 1044956070567280672) (lf 14161191059)) (node (lf 11437512781245968695334) (lf 131951999451164) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 5839052823) (lf 139654889177132) (lf 5839052823) (lf 5839052823)) (node (lf 16980549813) (lf 1022435873809694758) (lf 16980549813) (lf 16980549813))) (node (node (lf 102264984453258) (lf 8926216236) (lf 990906279847919676) (lf 102264984453258)) (node (lf 1450145) (lf 17046388764) (lf 1450145) (lf 1450145)) (node (lf 1013430876934635680) (lf 8855401024664405458996) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178761) (lf 7969714092754625363980) (lf 3178761) (lf 3178761)))) (node (node (node (lf 565253) (lf 3195205) (lf 990876590349172756) (lf 565253)) (node (lf 3288670247) (lf 17046757430) (lf 3288670247) (lf 3288670247)) (node (lf 12249124496039062568972) (lf 1035940075085283404) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811051) (lf 8855464088253328293964) (lf 811051) (lf 811051))) (node (node (lf 79174300680324) (lf 3359091) (lf 6936714446720102334490) (lf 79174300680324)) (node (lf 62125695672361) (lf 1026943867054456837) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353741) (lf 1080962874132037676) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856689) (lf 1022401787203895308) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237015) (lf 10603642887) (lf 8560118002699601379364) (lf 1237015)) (node (lf 136901614280857) (lf 1026916379263352860) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426882073) (lf 1144016571610906670) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 1130522266342981692) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521357615255) (lf 17046757420) (lf 14765654096) (lf 88521357615255)) (node (lf 97926681079912863791333380) (lf 98966650126380) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 1144052855897817140) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195157) (lf 6936768482219049484300) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598023) (lf 3178833) (lf 6789194534027151147028) (lf 598023)) (node (lf 12416589993) (lf 1035930177802911802) (lf 12416589993) (lf 12416589993)) (node (lf 8117504253868195217548) (lf 1026938373388664918) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1663147) (lf 1144050658619359310) (lf 1663147) (lf 1663147))) (node (node (lf 7600842263877932630150) (lf 3506557) (lf 990895282449776666) (lf 7600842263877932630150)) (node (lf 12550824083) (lf 1135032459483644004) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 139650459451436) (lf 1728707) (lf 1728707)) (node (lf 811059) (lf 1022420479438716948) (lf 811059) (lf 811059))) (node (node (lf 3825410071) (lf 125354929872996) (lf 103365233573926) (lf 3825410071)) (node (lf 9224218816401005428890) (lf 123151745204252) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136903762043033) (lf 1144037462332145710) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521933496) (lf 15571116136) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1297089471455625232) (lf 1026916381478387758) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98531217821732469624815622) (lf 918829992099020846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563297027211302) (lf 1135030259721961526) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490077) (lf 990906276626694156) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1253509) (lf 3162463) (lf 127553281785876) (lf 1253509)) (node (lf 33538393350157) (lf 1026932874152804428) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858267791) (lf 1117015863494377568) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 1080987063388209242) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456911) (lf 98959536390149) (lf 6789194540624220913696) (lf 11879456911)) (node (lf 103915996995749) (lf 139654620708871) (lf 103915996995749) (lf 103915996995749)) (node (lf 16443482261) (lf 139652338729004) (lf 16443482261) (lf 16443482261)) (node (lf 1859763) (lf 1022413883174158368) (lf 1859763) (lf 1859763))) (node (node (lf 14563942553) (lf 95660598984709) (lf 114361021104176) (lf 14563942553)) (node (lf 138551150198964) (lf 113255738097692) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510305367) (lf 8412553066105004310580) (lf 6510305367) (lf 6510305367)) (node (lf 1711436586065690684) (lf 8559955859918876213260) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12013854883) (lf 927840488210939956) (lf 12013854883) (lf 12013854883)) (node (lf 5973286981) (lf 1035926880945750068) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243913) (lf 8855364999165921312826) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457325) (lf 87970459942926) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3440943) (lf 91268994875406) (lf 155653)) (node (lf 55528894308389) (lf 1008905279020367877) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 102265185058870) (lf 13490512069) (lf 13490512069)) (node (lf 108807751456828358694338600) (lf 1008908577555562554) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1646737) (lf 3514795) (lf 7305604289999667413014) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 139651668025420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781587041621250719886) (lf 1117018062517633124) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211047) (lf 1080990361923141722) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879587985) (lf 102258473926661) (lf 101165807632416) (lf 11879587985)) (node (lf 101716973625493) (lf 95668115193884) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098997070428668052) (lf 17046388780) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8121131109) (lf 16845635616) (lf 8121131109) (lf 8121131109))) (node (node (lf 50031738707987) (lf 98965106622508) (lf 990895284463042616) (lf 50031738707987)) (node (lf 2089135) (lf 1135020364117164060) (lf 2089135) (lf 2089135)) (node (lf 1843297) (lf 918833286070501428) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703804) (lf 5903651734897633214476) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597575) (lf 3277113) (lf 5682272796012252938260) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 102263641554998) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980235) (lf 1008908581716361274) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 8486430127586663841868) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476885643) (lf 3441003) (lf 107762206408726) (lf 11476885643)) (node (lf 11745452199) (lf 139652339130454) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 963865983540641836) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9372026984762097385646) (lf 1144052859119042660) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161240211) (lf 17045880837) (lf 91270471270436) (lf 14161240211)) (node (lf 66524279136309) (lf 98959536521244) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804250415255) (lf 8412526041208705155118) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147495) (lf 15235153968) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 126452763508780) (lf 14765490236) (lf 15944730714125)) (node (lf 103366442483872) (lf 1035953265466703900) (lf 103366442483872) (lf 103366442483872)) (node (lf 827491) (lf 139650057060404) (lf 827491) (lf 827491)) (node (lf 3326217) (lf 6789140486433576091660) (lf 3326217) (lf 3326217)))) (node (node (node (lf 122887) (lf 3211591) (lf 7674566191972782178324) (lf 122887)) (node (lf 7046766629) (lf 927843786880041018) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849485) (lf 963883580558852174) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056429) (lf 1144050658485141580) (lf 2056429) (lf 2056429))) (node (node (lf 43433863553039) (lf 3408249) (lf 990883187821690906) (lf 43433863553039)) (node (lf 16174686377) (lf 1135030260460388448) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609906966728) (lf 112155286749228) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8892402629997261095088) (lf 138003474382860) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118207768879251) (lf 102265185689658) (lf 114360215797796) (lf 118207768879251)) (node (lf 11585104750433446281258) (lf 963869282075574300) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 12691900407449987498008) (lf 1144026467215704110) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 13872496543863466164280) (lf 13154148420) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805829775) (lf 95666571755566) (lf 10805829775) (lf 10805829775)) (node (lf 15369543875) (lf 117658348077100) (lf 15369543875) (lf 15369543875)) (node (lf 128108474179749) (lf 927853678659469366) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211543) (lf 990893082486964236) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598033) (lf 3178841) (lf 101165002326036) (lf 598033)) (node (lf 3154485291) (lf 1116994971095728186) (lf 3154485291) (lf 3154485291)) (node (lf 1695823) (lf 139652339318870) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 1144037465016500310) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731791) (lf 98965106622469) (lf 114359544709146) (lf 2214731791)) (node (lf 31339638464533) (lf 1135033558861054054) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564352197) (lf 1035940071326973996) (lf 14564352197) (lf 14564352197)) (node (lf 2007267) (lf 1022408384944848918) (lf 2007267) (lf 2007267))) (node (node (lf 3825475609) (lf 131951999639664) (lf 990893084902883376) (lf 3825475609)) (node (lf 33539064438813) (lf 102260621656092) (lf 33539064438813) (lf 33539064438813)) (node (lf 16711884953) (lf 1144050656471875630) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 78074720927756) (lf 2056315) (lf 2056315))) (node (node (lf 15100813471) (lf 1135002772669693998) (lf 15100813471) (lf 15100813471)) (node (lf 127008023109831) (lf 1035923582410866734) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 139654083772470) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326241) (lf 1044956069225103372) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 155659) (lf 3260721) (lf 7674674275065304383502) (lf 155659)) (node (lf 88255274414891845003001860) (lf 1026919680013271092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399365) (lf 10603937846) (lf 14027399365) (lf 14027399365)) (node (lf 128108608659657) (lf 1135009369000984634) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7379454317793767374980) (lf 3457381) (lf 6789122477532624715798) (lf 7379454317793767374980)) (node (lf 26941189349415) (lf 1026933973664432206) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 1135033560538775654) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 139654889177178) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 113254932381701) (lf 8560136014899087638560) (lf 1204243)) (node (lf 9002857885867424759972) (lf 112160789856284) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 1135032458745249836) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852564533) (lf 1022420480512458788) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404369013426299748362) (lf 102258474057733) (lf 118759604551736) (lf 10404369013426299748362)) (node (lf 17114194079) (lf 139652338728988) (lf 17114194079) (lf 17114194079)) (node (lf 53332287299617) (lf 8855355988668131672116) (lf 53332287299617) (lf 53332287299617)) (node (lf 140204511772910) (lf 7674539165976971395084) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1335443) (lf 3440955) (lf 82473304375316) (lf 1335443)) (node (lf 783718705347707014) (lf 126452763508790) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1679437) (lf 1116994972773449786) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 1144031966787190860) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 42333143965709) (lf 3285391) (lf 127553416003606) (lf 42333143965709)) (node (lf 16040452263) (lf 131948912263173) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 837768490630152236) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129454063665) (lf 1144052859253260390) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83417800140907063963435012) (lf 10604306476) (lf 7674638258362913259556) (lf 83417800140907063963435012)) (node (lf 11511025036863824265240) (lf 117653515894812) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 972895731106496662) (lf 1144013273075974190) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798647) (lf 1022420481854636088) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537319477269) (lf 136347495268357) (lf 14765555780) (lf 33537319477269)) (node (lf 13624713411) (lf 139653412601884) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 1144037462734798900) (lf 1876195) (lf 1876195)) (node (lf 3260685) (lf 990882087370522636) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1171591) (lf 3375437) (lf 87970862596116) (lf 1171591)) (node (lf 11342766245) (lf 102263507599418) (lf 11342766245) (lf 11342766245)) (node (lf 130306960662733) (lf 1035941174596911182) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056431) (lf 1080977167783510094) (lf 2056431) (lf 2056431))) (node (node (lf 113810124972175) (lf 3187075) (lf 990888685379911706) (lf 113810124972175)) (node (lf 3691421747) (lf 1080989262411497477) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609906933904) (lf 918836583665713196) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958563) (lf 1022420479036063758) (lf 958563) (lf 958563))) (node (node (lf 7895918115861830975622) (lf 117658348077063) (lf 8560081975002093977638) (lf 7895918115861830975622)) (node (lf 11585104749883086422042) (lf 1080962874132037660) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564384969) (lf 9298122879135705120814) (lf 14564384969) (lf 14564384969)) (node (lf 136905775456441) (lf 15235416144) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10671546511) (lf 918829986595848197) (lf 10671546511) (lf 10671546511)) (node (lf 8412634141899923931268) (lf 126454441230380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8707908163813707907236) (lf 139651801792566) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326231) (lf 990895281510252556) (lf 3326231) (lf 3326231)))) (node (node (node (lf 79791760605869320014184452) (lf 3342681) (lf 8560136008302017871892) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 139650459451397) (lf 3959775243) (lf 3959775243)) (node (lf 5436465167) (lf 131951999451226) (lf 5436465167) (lf 5436465167)) (node (lf 7315693613) (lf 1144040763551432790) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 10604290076) (lf 6493992592248802672672) (lf 3288473613)) (node (lf 93091568025198314593337364) (lf 139653412872294) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832836805) (lf 139651667558444) (lf 14832836805) (lf 14832836805)) (node (lf 2023651) (lf 1022405086678351898) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 138549069316101) (lf 103365904662576) (lf 10805780631)) (node (lf 68723570810925) (lf 1116994970222805020) (lf 68723570810925) (lf 68723570810925)) (node (lf 6107586635) (lf 98962086740020) (lf 6107586635) (lf 6107586635)) (node (lf 2072827) (lf 6493920523659648335884) (lf 2072827) (lf 2072827))) (node (node (lf 1335331) (lf 98964972421172) (lf 1335331) (lf 1335331)) (node (lf 8486466157489772093574) (lf 139649654964270) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076843046387410583718) (lf 8265060181606887161914) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162407) (lf 6124994650483552600078) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3473717) (lf 107761669537806) (lf 548883)) (node (lf 1026913085091496068) (lf 1080962875541815348) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638077641) (lf 131951999451190) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915977) (lf 1144037463137452090) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1812062219) (lf 3408231) (lf 96767089967126) (lf 1812062219)) (node (lf 11142328842320922066958) (lf 139651801792517) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62127843434569) (lf 139654084149360) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194319) (lf 1144046261780742240) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 123154362794012) (lf 990906277968871456) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 123155906297884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 1135039055815114796) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114357) (lf 1022420480646676518) (lf 16712114357) (lf 16712114357))) (node (node (lf 86871821664394) (lf 112159112134700) (lf 7969885255928744820796) (lf 86871821664394)) (node (lf 1548449) (lf 131948912263196) (lf 1548449) (lf 1548449)) (node (lf 123709890896033) (lf 927840485325258804) (lf 123709890896033) (lf 123709890896033)) (node (lf 3482023) (lf 6493974566855176880140) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106501) (lf 3350935) (lf 6936669407425293664276) (lf 106501)) (node (lf 1035923583015338118) (lf 17046093829) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12248998395249496195084) (lf 963882481047224396) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 892971) (lf 8486511192379956658252) (lf 892971) (lf 892971))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 7969714100451206758426) (lf 81000834017446539126980612)) (node (lf 26941189365777) (lf 17046741082) (lf 26941189365777) (lf 26941189365777)) (node (lf 132505178595473) (lf 98962086723628) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312604388730732592) (lf 1022398488668962828) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12147925139) (lf 98966650789940) (lf 96768029491236) (lf 12147925139)) (node (lf 12416622745) (lf 131948911886364) (lf 12416622745) (lf 12416622745)) (node (lf 1108003719927611542) (lf 139649654112302) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712130775) (lf 1130511271226540092) (lf 16712130775) (lf 16712130775))) (node (node (lf 10478020867438799962124) (lf 17046011909) (lf 14765572166) (lf 10478020867438799962124)) (node (lf 1613893) (lf 139654620708892) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 9298239976024551850036) (lf 1876069) (lf 1876069)) (node (lf 3260687) (lf 990883186882166796) (lf 3260687) (lf 3260687)))) (node (node (node (lf 139271) (lf 3490125) (lf 90169885884436) (lf 139271)) (node (lf 11879653541) (lf 1026922976333217797) (lf 11879653541) (lf 11879653541)) (node (lf 130305886822541) (lf 139651802447950) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859755) (lf 1144039663502917710) (lf 1859755) (lf 1859755))) (node (node (lf 113811198828687) (lf 3416479) (lf 101165404979226) (lf 113811198828687)) (node (lf 12148170915) (lf 1117018060839911524) (lf 12148170915) (lf 12148170915)) (node (lf 6107586627) (lf 1080966172666970156) (lf 6107586627) (lf 6107586627)) (node (lf 974931) (lf 1022405086275698708) (lf 974931) (lf 974931))) (node (node (lf 1253401) (lf 123155906297863) (lf 101166210285606) (lf 1253401)) (node (lf 103916399583387) (lf 113254932594716) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930391) (lf 8412724199592309817390) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641107641) (lf 1802339) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10625756950164750401552) (lf 1008901982968873006) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 56630687948871) (lf 17046945836) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 125351037190198) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375389) (lf 107761535320076) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1384583) (lf 3473755) (lf 114359142055956) (lf 1384583)) (node (lf 837765199679471754) (lf 112159112249420) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912858300615) (lf 1026943870946803808) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177957) (lf 1144052858179518550) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 9060057116) (lf 6789149504627947126816) (lf 5436219409)) (node (lf 103916265447603) (lf 1135043454465704056) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564237461) (lf 139651801792556) (lf 14564237461) (lf 14564237461)) (node (lf 2056403) (lf 1130506870898262042) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 17046945925) (lf 8560181059691454447664) (lf 12416393365)) (node (lf 16980091067) (lf 1008918473160097820) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218701) (lf 7527109350565335220276) (lf 139103322218701) (lf 139103322218701)) (node (lf 1711436586065756268) (lf 7674512144379207122956) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11476967587) (lf 837768495797583924) (lf 11476967587) (lf 11476967587)) (node (lf 5973286983) (lf 963869286907691060) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755045) (lf 1144026468021010490) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375405) (lf 84671925010446) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 114358739402766) (lf 1335429)) (node (lf 1368103) (lf 1135006071070359604) (lf 1368103) (lf 1368103)) (node (lf 6107537483) (lf 918836589168787514) (lf 6107537483) (lf 6107537483)) (node (lf 136904835899593) (lf 1144046259230605370) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624254603) (lf 3260777) (lf 7305757412386998288406) (lf 13624254603)) (node (lf 11879702695) (lf 117653784674309) (lf 11879702695) (lf 11879702695)) (node (lf 62127843418129) (lf 810743593928343596) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911023) (lf 1144040764490956900) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 131948911755269) (lf 14765260832) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 136350046027804) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441748167) (lf 810743594062610478) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007269) (lf 15235072038) (lf 2007269) (lf 2007269))) (node (node (lf 837756402512576650) (lf 123151745122309) (lf 114361826410556) (lf 837756402512576650)) (node (lf 12685090993) (lf 1035951066443415580) (lf 12685090993) (lf 12685090993)) (node (lf 123709823844512) (lf 9298122882434240004148) (lf 123709823844512) (lf 123709823844512)) (node (lf 3211529) (lf 990879888347234316) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155205) (lf 3227973) (lf 84672327663636) (lf 1155205)) (node (lf 3825541159) (lf 918836583665713157) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531337228) (lf 1080976071359070284) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 614443) (lf 9150611993433217990732) (lf 614443) (lf 614443))) (node (node (lf 918813498284261508) (lf 3391859) (lf 7969732114849716273178) (lf 918813498284261508)) (node (lf 11215841098488869093392) (lf 1026943869269082208) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556881) (lf 1116991671687872556) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057660081) (lf 1022405085738827788) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256632912558071889926) (lf 10604306486) (lf 101166076067876) (lf 10256632912558071889926)) (node (lf 16711622825) (lf 139649654046748) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769417) (lf 7600977388355065577518) (lf 66526963769417) (lf 66526963769417)) (node (lf 1144050661371723990) (lf 138003474776124) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 88521357615247) (lf 810743593928343557) (lf 127557308317776) (lf 88521357615247)) (node (lf 11953940559313576148996) (lf 10603642924) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598382910851810972958756) (lf 918836583665713206) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227925) (lf 7674638245168773726220) (lf 3227925) (lf 3227925)))) (node (node (node (lf 139269) (lf 3211601) (lf 7674638249566820237332) (lf 139269)) (node (lf 15637815465) (lf 1080966172666970117) (lf 15637815465) (lf 15637815465)) (node (lf 8707800064226900869260) (lf 1035945572643422294) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023323630321834) (lf 1144052857642647630) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7600842271574581174406) (lf 3539325) (lf 103364428267546) (lf 7600842271574581174406)) (node (lf 837768498751226002) (lf 139653278367749) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728659) (lf 927853678659469356) (lf 1728659) (lf 1728659)) (node (lf 679987) (lf 1130511268542185492) (lf 679987) (lf 679987))) (node (node (lf 5972893719) (lf 126454441230341) (lf 108862791794726) (lf 5972893719)) (node (lf 1548349) (lf 125351036895260) (lf 1548349) (lf 1548349)) (node (lf 15101272265) (lf 1144039661355434030) (lf 15101272265) (lf 15101272265)) (node (lf 1121531563521802424) (lf 16846225512) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805829785) (lf 1035923580733145134) (lf 10805829785) (lf 10805829785)) (node (lf 98531217821735768226848774) (lf 927837191353778222) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726957799) (lf 139653009899574) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178785) (lf 8560226075896518934540) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384581) (lf 3318163) (lf 5903651740395191353366) (lf 1384581)) (node (lf 33538124849165) (lf 1080976068271767557) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405666967695) (lf 1135030262003892320) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676941) (lf 139653009899610) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940559) (lf 98964972404764) (lf 6936768493214165762080) (lf 14026940559)) (node (lf 103915996995733) (lf 139654889177093) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443285653) (lf 123151745499180) (lf 16443285653) (lf 16443285653)) (node (lf 1728691) (lf 1022418281220735008) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 95666437472300) (lf 118759067680816) (lf 14564139161)) (node (lf 1532079) (lf 1008919572671741980) (lf 1532079) (lf 1532079)) (node (lf 6510305359) (lf 8855274923874838855732) (lf 6510305359) (lf 6510305359)) (node (lf 14020088513050675347516) (lf 81373255860236) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013887651) (lf 963869285364187188) (lf 12013887651) (lf 12013887651)) (node (lf 7047028805) (lf 1080962877219536948) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243881) (lf 1144027567532654650) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506477) (lf 7969732108252646506510) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 548869) (lf 3457327) (lf 7674638246268285353998) (lf 548869)) (node (lf 55528894341157) (lf 1008905281503756340) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399367) (lf 112160789856310) (lf 14027399367) (lf 14027399367)) (node (lf 108807751488355205353373736) (lf 1026922976333479994) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1384601) (lf 3375461) (lf 990876590483390486) (lf 1384601)) (node (lf 90673421238057828838834188) (lf 139651667558407) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071971074416656526) (lf 139653278842980) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584211023) (lf 139653412601946) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027071633) (lf 102263507337244) (lf 7674692299359418548256) (lf 14027071633)) (node (lf 134702591025317) (lf 98966650126364) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269451923604) (lf 1035951066443415596) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121131061) (lf 1022408385884373028) (lf 8121131061) (lf 8121131061))) (node (node (lf 50031738707979) (lf 3624239109) (lf 103366441533496) (lf 50031738707979)) (node (lf 2089119) (lf 139651801792540) (lf 2089119) (lf 2089119)) (node (lf 6510288977) (lf 8265060178308352278580) (lf 6510288977) (lf 6510288977)) (node (lf 1139548161054572732) (lf 6493947545257412608012) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1204363) (lf 3309881) (lf 5903633724897170210836) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 112159112134710) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198019) (lf 1026922980225876026) (lf 13893198019) (lf 13893198019)) (node (lf 9150666052579048063144) (lf 8855365009061525962828) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624369291) (lf 3457387) (lf 114359276273686) (lf 13624369291)) (node (lf 96218744414351) (lf 123151745499141) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085573325) (lf 95663551791148) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974385) (lf 1144046262183395430) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 17046741020) (lf 6789194542823244169252) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 102258474057756) (lf 66524279136297) (lf 66524279136297)) (node (lf 118211661586583) (lf 8486313017503677579310) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 11812167728) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537051025429) (lf 126452897726508) (lf 127555966140476) (lf 33537051025429)) (node (lf 1597507) (lf 1117018059967332380) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 8412724202890844700724) (lf 843875) (lf 843875)) (node (lf 3178765) (lf 6936714439023520940044) (lf 3178765) (lf 3178765)))) (node (node (node (lf 188423) (lf 3227975) (lf 7969714097152671875092) (lf 188423)) (node (lf 3825606697) (lf 963872580610506757) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301381) (lf 113260301598798) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941707) (lf 1144052857508429900) (lf 1941707) (lf 1941707))) (node (node (lf 9961448974183116652550) (lf 3424633) (lf 91269800181786) (lf 9961448974183116652550)) (node (lf 16174686353) (lf 139653010202720) (lf 16174686353) (lf 16174686353)) (node (lf 8265082710607389065360) (lf 6040240172) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367919390896) (lf 16845471756) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 118208171548823) (lf 112160790339660) (lf 14765293604) (lf 118208171548823)) (node (lf 11585104750433446281242) (lf 98962086723612) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12691900403601495359512) (lf 8265069182209072152622) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543863466033208) (lf 16845930564) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 87421577519247) (lf 837765192095219717) (lf 87421577519247) (lf 87421577519247)) (node (lf 13758963909) (lf 10603937836) (lf 13758963909) (lf 13758963909)) (node (lf 130307497435301) (lf 112156226453558) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227927) (lf 101164465455116) (lf 3227927) (lf 3227927)))) (node (node (node (lf 335897) (lf 3211609) (lf 7674692292762348781588) (lf 335897)) (node (lf 3959791659) (lf 1116994971229945914) (lf 3959791659) (lf 3959791659)) (node (lf 5436465223) (lf 123155906297946) (lf 5436465223) (lf 5436465223)) (node (lf 7584194605) (lf 8855464093750886432854) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473615) (lf 112159246352389) (lf 118757591285786) (lf 3288473615)) (node (lf 33538661720085) (lf 1135033558995271782) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564352149) (lf 1080976068271767596) (lf 14564352149) (lf 14564352149)) (node (lf 2007251) (lf 1130494776001740822) (lf 2007251) (lf 2007251))) (node (node (lf 5972959257) (lf 136350046027781) (lf 8560118009296671146032) (lf 5972959257)) (node (lf 68723570860077) (lf 1008908577555300380) (lf 68723570860077) (lf 68723570860077)) (node (lf 136904298930377) (lf 1144052855495163950) (lf 136904298930377) (lf 136904298930377)) (node (lf 1024123) (lf 5682263784414951669772) (lf 1024123) (lf 1024123))) (node (node (lf 15100813465) (lf 139649654046725) (lf 15100813465) (lf 15100813465)) (node (lf 7896134315035445444742) (lf 1080959578684653614) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805189808295) (lf 139654620708918) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195173) (lf 14765096972) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286731) (lf 3309873) (lf 101164599672846) (lf 286731)) (node (lf 125906229436579) (lf 1026919677798285319) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270277) (lf 123155906297910) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803303) (lf 139650459713594) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1138699) (lf 3506533) (lf 87970996813846) (lf 1138699)) (node (lf 26941189316623) (lf 1080977169327194190) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 139653413060710) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 8486529217773582450784) (lf 7449731119) (lf 7449731119))) (node (node (lf 1543675923) (lf 117656804573212) (lf 103364830920736) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 113260301500444) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587159) (lf 139653278367788) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980582645) (lf 1130506871569350692) (lf 16980582645) (lf 16980582645))) (node (node (lf 102815008776339) (lf 102263507337260) (lf 14765457464) (lf 102815008776339)) (node (lf 139650460401822) (lf 123151745499164) (lf 139650460401822) (lf 139650460401822)) (node (lf 1585320401054597152) (lf 9150503893848021368884) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162371) (lf 7969687071156861091852) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3473723) (lf 5903651739295679725588) (lf 1597587)) (node (lf 8486285992611741450374) (lf 131950321729590) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 42336231399437) (lf 1135009371282964538) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052578913616040) (lf 1080976068271882316) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 42334217805837) (lf 3375473) (lf 6493974574551758274586) (lf 42334217805837)) (node (lf 16040452239) (lf 136347495645189) (lf 16040452239) (lf 16040452239)) (node (lf 132505178595529) (lf 918833285130780716) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992464) (lf 1144050660901060720) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10182728842672787832836) (lf 95668115906606) (lf 7969786163542802956324) (lf 10182728842672787832836)) (node (lf 11511308765289750265880) (lf 6040158236) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1108004270019068054) (lf 837765192095285294) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986667575) (lf 1130506872911527992) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537319477261) (lf 136348368306220) (lf 127556503011396) (lf 33537319477261)) (node (lf 13624729795) (lf 1117024657037197340) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 9298185932829023305780) (lf 1892579) (lf 1892579)) (node (lf 3162383) (lf 90169349013516) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1237127) (lf 3391821) (lf 6936714443421567451156) (lf 1237127)) (node (lf 11879653543) (lf 102263641817146) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301325) (lf 1080977170870698062) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958091) (lf 139651801890894) (lf 1958091) (lf 1958091))) (node (node (lf 113811198713999) (lf 3219847) (lf 96767358402586) (lf 113811198713999)) (node (lf 3959857203) (lf 1080989263820882020) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609772716176) (lf 102260621656108) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958547) (lf 15234875406) (lf 958547) (lf 958547))) (node (node (lf 963853893275631750) (lf 117658348478550) (lf 96768163708966) (lf 963853893275631750)) (node (lf 12685107379) (lf 1135006070465789980) (lf 12685107379) (lf 12685107379)) (node (lf 16711885015) (lf 1144031964773924910) (lf 16711885015) (lf 16711885015)) (node (lf 136905775325369) (lf 16846028880) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 720663361889681550) (lf 918829990421299246) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1630279) (lf 131951999451180) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 1135024762163740726) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162395) (lf 8560136003903971360780) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1106053) (lf 3359067) (lf 103364025614356) (lf 1106053)) (node (lf 12550791339) (lf 139650460065850) (lf 12550791339) (lf 12550791339)) (node (lf 43435743043599) (lf 136350046027866) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501005) (lf 9298239994716249522262) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957261) (lf 10604306460) (lf 6789140497428692369440) (lf 5435957261)) (node (lf 93091568007182266614972436) (lf 139654083772421) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443482329) (lf 963883575726948396) (lf 16443482329) (lf 16443482329)) (node (lf 2023635) (lf 1022407285701640218) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 138549069389948) (lf 7969876242132420296752) (lf 12416393367)) (node (lf 68723570810909) (lf 1135009369000722460) (lf 68723570810909) (lf 68723570810909)) (node (lf 12765696388194831515674) (lf 1008905279020384308) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089211) (lf 6789068428839538032652) (lf 2089211) (lf 2089211))) (node (node (lf 2617548835) (lf 98965106638900) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 837768497341087796) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 8412634134196832010298) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227943) (lf 7305586271203111387150) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 990900779202691086) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1116991671687872517) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638143177) (lf 136350046027830) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803301) (lf 1144039662160740410) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9597722763) (lf 3424615) (lf 6936804516513626652694) (lf 9597722763)) (node (lf 97318524510375) (lf 139651802243150) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192783) (lf 1135043456143425656) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 1144050659827318880) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094675) (lf 125351036682245) (lf 114359947362336) (lf 10403094675)) (node (lf 31339772796967) (lf 125354929586204) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839151127) (lf 139654083772460) (lf 5839151127) (lf 5839151127)) (node (lf 16980549861) (lf 1130506871703568422) (lf 16980549861) (lf 16980549861))) (node (node (lf 102265185853586) (lf 113254932512773) (lf 990900782289698876) (lf 102265185853586)) (node (lf 1515697) (lf 136347495645212) (lf 1515697) (lf 1515697)) (node (lf 123709622460577) (lf 8265069185507607035956) (lf 123709622460577) (lf 123709622460577)) (node (lf 3514795) (lf 6936696424625011425292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 3547567) (lf 7674539170375017906196) (lf 172037)) (node (lf 1384489) (lf 17046741046) (lf 1384489) (lf 1384489)) (node (lf 100344827885064449117683724) (lf 112160789971020) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909355) (lf 8855446073854818779212) (lf 909355) (lf 909355))) (node (node (lf 81000834017453136398098436) (lf 3482023) (lf 990879889286758426) (lf 81000834017453136398098436)) (node (lf 62125695688749) (lf 17046388743) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085556937) (lf 1008905279020367916) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074417) (lf 1022399588180606988) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12147957909) (lf 10603642885) (lf 6936804524210208047140) (lf 12147957909)) (node (lf 16711622837) (lf 138546786959388) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 7527109347266800336942) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 1022425979681292348) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478020865789331144716) (lf 17046741036) (lf 127556637229126) (lf 10478020865789331144716)) (node (lf 55530505183301) (lf 139654889177116) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 1144046258827952180) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326223) (lf 8560036924712169029644) (lf 3326223) (lf 3326223)))) (node (node (node (lf 204807) (lf 3539277) (lf 6789149498030877360148) (lf 204807)) (node (lf 12416524453) (lf 1026922978548154426) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629901) (lf 117658348109910) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056395) (lf 1144040763014561870) (lf 2056395) (lf 2056395))) (node (node (lf 6420178585566483398790) (lf 3441021) (lf 7674692296060883664922) (lf 6420178585566483398790)) (node (lf 12148170899) (lf 1117018059967332359) (lf 12148170899) (lf 12148170899)) (node (lf 6107586579) (lf 1116994970222805036) (lf 6107586579) (lf 6107586579)) (node (lf 1007667) (lf 1022407285298987028) (lf 1007667) (lf 1007667))) (node (node (lf 1677910037) (lf 125354929586181) (lf 7231970444888118886438) (lf 1677910037)) (node (lf 12550824091) (lf 117653515976732) (lf 12550824091) (lf 12550824091)) (node (lf 123709622509721) (lf 8486511175887282241582) (lf 123709622509721) (lf 123709622509721)) (node (lf 136904835801273) (lf 1859804) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1297089471455658008) (lf 1008901983103090734) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 98530627489893313900199942) (lf 95668115259438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 17046388790) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440925) (lf 990900779068473356) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1646727) (lf 3490139) (lf 118757188632596) (lf 1646727)) (node (lf 33538393350181) (lf 1008918475643289676) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858300559) (lf 1035951070201561184) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517101) (lf 1026943867054456922) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956877) (lf 95666437472284) (lf 7674593220167616217120) (lf 9731956877)) (node (lf 101716973740197) (lf 139654620708869) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443449493) (lf 1117010363385823276) (lf 16443449493) (lf 16443449493)) (node (lf 2056371) (lf 16845586458) (lf 2056371) (lf 2056371))) (node (node (lf 14563877013) (lf 17046945799) (lf 108863462883376) (lf 14563877013)) (node (lf 139100906021045) (lf 1135019264605519900) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980353229) (lf 837768492777685044) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347516) (lf 7969660049559096819724) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013838499) (lf 918833285130780677) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 98966650437684) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498697) (lf 927843783860142138) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391789) (lf 6493974567954688507918) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3473719) (lf 118756785979406) (lf 1138823)) (node (lf 56628540153895) (lf 139650056749061) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107553867) (lf 927843788423544890) (lf 6107553867) (lf 6107553867)) (node (lf 136904835899561) (lf 1144050657277182010) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403045515) (lf 3309929) (lf 7969840199041750106134) (lf 10403045515)) (node (lf 131403519221927) (lf 1117010364258517078) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192777) (lf 95661135872044) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718415) (lf 1144046262049177700) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013723795) (lf 136347495137285) (lf 127554087092256) (lf 12013723795)) (node (lf 1515577) (lf 138549069316124) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 6862999539014284247086) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443547829) (lf 16845684774) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888236565) (lf 123154228576300) (lf 990910677894496316) (lf 18143888236565)) (node (lf 12685090977) (lf 1080987063388209180) (lf 12685090977) (lf 12685090977)) (node (lf 123709823778976) (lf 1144031965176578100) (lf 123709823778976) (lf 123709823778976)) (node (lf 3227913) (lf 8560009903114404757516) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1220741) (lf 3293509) (lf 6493974571253223391252) (lf 1220741)) (node (lf 7046766631) (lf 918836587491065914) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301387) (lf 1117004868378099788) (lf 121510062301387) (lf 121510062301387)) (node (lf 109412288176133264657432618) (lf 1144039663368699980) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 112159649513604) (lf 3424627) (lf 990882088310046746) (lf 112159649513604)) (node (lf 11216124826914795094032) (lf 1026943869403299936) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178579089) (lf 1135006070465789996) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 1022407284762116108) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10256777027746147745798) (lf 102265185058821) (lf 990895283120865316) (lf 10256777027746147745798)) (node (lf 16711622809) (lf 98959670804508) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769369) (lf 918829987535618094) (lf 66526963769369) (lf 66526963769369)) (node (lf 2039929) (lf 1044959920737026108) (lf 2039929) (lf 2039929))) (node (node (lf 10805829787) (lf 810743599364210734) (lf 14765719640) (lf 10805829787)) (node (lf 11953940561512800755716) (lf 102265185058860) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 107598678076771388835266596) (lf 102260621656118) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277077) (lf 990888684440387596) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204805) (lf 3244369) (lf 990888684977258516) (lf 204805)) (node (lf 15637881001) (lf 1080966174076698682) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132620) (lf 1080981568917209174) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 1080981565830021206) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574514024582) (lf 3383707) (lf 107762474844186) (lf 7600842271574514024582)) (node (lf 1482805) (lf 139653278638180) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 963882476215304236) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 9932922900) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797333) (lf 126454441500774) (lf 114360350015526) (lf 2214797333)) (node (lf 33539064504365) (lf 17046093852) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711950553) (lf 9298194936729743179822) (lf 16711950553) (lf 16711950553)) (node (lf 9187586568371679461560) (lf 5903597691702104670220) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 123705863954585) (lf 1080959577006932014) (lf 123705863954585) (lf 123705863954585)) (node (lf 118211393167559) (lf 963865988372807726) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407277777095) (lf 139653278367798) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211553) (lf 114358605185036) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646725) (lf 3342687) (lf 6051225692985136201750) (lf 1646725)) (node (lf 90671650296583557193433100) (lf 1117004865827602437) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 131405532684431) (lf 139653010407520) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484301) (lf 1035953265466703962) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715085) (lf 98965106622492) (lf 7674638256163890004000) (lf 10805715085)) (node (lf 99517816152213) (lf 139654889250940) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269854691524) (lf 126450683035692) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9224480056518695862450) (lf 1022420480244023328) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7969822190145161576596) (lf 95666571690028) (lf 14765391920) (lf 7969822190145161576596)) (node (lf 1532063) (lf 1035941170838618140) (lf 1532063) (lf 1532063)) (node (lf 6510272591) (lf 9297996781644673400884) (lf 6510272591) (lf 6510272591)) (node (lf 139104664395965) (lf 5903633720499123699724) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8338730055520019054755) (lf 98962086723589) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352521) (lf 1116991674238566452) (lf 5973352521) (lf 5973352521)) (node (lf 66527500755017) (lf 9150548933142830039098) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522861) (lf 90169483231246) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 90119) (lf 3178801) (lf 96766553096206) (lf 90119)) (node (lf 88253503491431971867082756) (lf 1008905281637974068) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270279) (lf 113260301500470) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404901) (lf 1080966172667232314) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1646745) (lf 3391845) (lf 8559982887014198624278) (lf 1646745)) (node (lf 90673421238059478307602444) (lf 963883579015348302) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1071971074416623758) (lf 1080990365010231398) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7584210991) (lf 139654083772506) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027202705) (lf 112155286536197) (lf 7969840204539308245024) (lf 14027202705)) (node (lf 103915996881045) (lf 10603642908) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269854576788) (lf 1135030259721961516) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8389566565) (lf 1022413883442593828) (lf 8389566565) (lf 8389566565))) (node (node (lf 10404224881745549475850) (lf 8925921324) (lf 7969885253729721565240) (lf 10404224881745549475850)) (node (lf 12550791327) (lf 117653784674332) (lf 12550791327) (lf 12550791327)) (node (lf 6510288929) (lf 8412634130898297126964) (lf 6510288929) (lf 6510288929)) (node (lf 1139548160517701820) (lf 6789095450437302304780) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1335435) (lf 3359035) (lf 6789077440436839301140) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 123154362794038) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197963) (lf 1035930179480633402) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 1144027568740614220) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7453250302387237781643) (lf 3506539) (lf 118757322850326) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 125351037190149) (lf 11745452175) (lf 11745452175)) (node (lf 132505178595533) (lf 1116988373152940076) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856716849) (lf 9298276032309361573990) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 17045880839) (lf 6936768495413189017636) (lf 1220629)) (node (lf 66524279136281) (lf 112155286667292) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804116066455) (lf 8855247898978539700270) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 16845766704) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537051025421) (lf 131948911886341) (lf 108864805060676) (lf 33537051025421)) (node (lf 4765294659) (lf 139653278367772) (lf 4765294659) (lf 4765294659)) (node (lf 811075) (lf 8855446060660679245876) (lf 811075) (lf 811075)) (node (lf 3195149) (lf 7231862344203410636812) (lf 3195149) (lf 3195149)))) (node (node (node (lf 319495) (lf 3260743) (lf 990879888884105236) (lf 319495)) (node (lf 7046832169) (lf 963872583899070522) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323589) (lf 1008919576832639054) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941675) (lf 8855401038958056620110) (lf 1941675) (lf 1941675))) (node (node (lf 9961593089371192508422) (lf 3449251) (lf 6936768489915630878746) (lf 9961593089371192508422)) (node (lf 1080961229026295952) (lf 139653010219104) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855378520966094717072) (lf 123151745204268) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367650955440) (lf 1022407284896333838) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 118208171532435) (lf 113260301967438) (lf 127554355527716) (lf 118208171532435)) (node (lf 11585104750433446215706) (lf 1008905279020367900) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12691900407449987383320) (lf 1144027566727348270) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 113643491687329514818043960) (lf 15235334214) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10671579287) (lf 837765197128482862) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 123155906297900) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229124) (lf 1008918473160097846) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277079) (lf 7674692288364302270476) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598041) (lf 3227993) (lf 7969840197942238478356) (lf 598041)) (node (lf 3959808043) (lf 1135009369605242938) (lf 3959808043) (lf 3959808043)) (node (lf 44535523106831) (lf 125354929586266) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501029) (lf 1144039664039788630) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957263) (lf 136348368306183) (lf 14765211674) (lf 5435957263)) (node (lf 93089501971846011145191444) (lf 139653412601861) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14832787653) (lf 1117004865827602476) (lf 14832787653) (lf 14832787653)) (node (lf 2007219) (lf 1022420479572934678) (lf 2007219) (lf 2007219))) (node (node (lf 5973155865) (lf 136350046134392) (lf 101166881374256) (lf 5973155865)) (node (lf 68723570860061) (lf 1026922976333217820) (lf 68723570860061) (lf 68723570860061)) (node (lf 136904298930329) (lf 837768490630168628) (lf 136904298930329) (lf 136904298930329)) (node (lf 1007707) (lf 5903624713299868942348) (lf 1007707) (lf 1007707))) (node (node (lf 15100813457) (lf 139649654759470) (lf 15100813457) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 1116988375703683118) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 139654889177142) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227941) (lf 127552744914956) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548875) (lf 3375413) (lf 990895281644470286) (lf 548875)) (node (lf 125906229469349) (lf 1035926879268028468) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012101) (lf 125354929586230) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 8855446063959214129210) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1006739467) (lf 3539301) (lf 6936714444521079078934) (lf 1006739467)) (node (lf 11142328842871013457958) (lf 1117005966212005966) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 62127843434573) (lf 1117024659587399792) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 1144039664710877280) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 6040027141) (lf 107762877497376) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 117658348077084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401671) (lf 1117019159478976556) (lf 5973401671) (lf 5973401671)) (node (lf 16712114405) (lf 15235055652) (lf 16712114405) (lf 16712114405))) (node (node (lf 102815008776331) (lf 102263641554988) (lf 127555697705016) (lf 102815008776331)) (node (lf 1548473) (lf 125351037190172) (lf 1548473) (lf 1548473)) (node (lf 123709890961617) (lf 1144026467618357300) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195139) (lf 990876589812301836) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597603) (lf 3506491) (lf 6493947549655459119124) (lf 1597603)) (node (lf 1035920284480454790) (lf 136348368306230) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388872717) (lf 139650460270650) (lf 44535388872717) (lf 44535388872717)) (node (lf 893027) (lf 139651667673164) (lf 893027) (lf 893027))) (node (node (lf 80999653353768227677749252) (lf 3408241) (lf 6936696432321592819738) (lf 80999653353768227677749252)) (node (lf 8781442908838841073806) (lf 136348368306266) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353743) (lf 927840484519739436) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992432) (lf 1144052859924349040) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836929063844724740) (lf 95668115922990) (lf 990888686051000356) (lf 10182836929063844724740)) (node (lf 11511308765289616048152) (lf 123151745122332) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076770979996205891734) (lf 918829986595913774) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114800375) (lf 15235219512) (lf 17114800375) (lf 17114800375))) (node (node (lf 33537050976269) (lf 136348502523948) (lf 990906280519008326) (lf 33537050976269)) (node (lf 14161600707) (lf 1135039055815114780) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 1144039661758087220) (lf 1859779) (lf 1859779)) (node (lf 3211535) (lf 6494001588452941152268) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1368199) (lf 3440973) (lf 7231862348601457147924) (lf 1368199)) (node (lf 12416524455) (lf 1008908577555300357) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323533) (lf 1117005967889727566) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958059) (lf 8855446074954330406990) (lf 1958059) (lf 1958059))) (node (node (lf 113810124955787) (lf 3375485) (lf 6936804518712649908250) (lf 113810124955787)) (node (lf 3959873587) (lf 1080989262411497479) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1008908577555300396) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 16845488142) (lf 958515) (lf 958515))) (node (node (lf 963857191877664902) (lf 10604306522) (lf 6936804525309719674918) (lf 963857191877664902)) (node (lf 12685107355) (lf 139650056749084) (lf 12685107355) (lf 12685107355)) (node (lf 14564384921) (lf 1026916379263713326) (lf 14564384921) (lf 14564384921)) (node (lf 136905641238745) (lf 15235481688) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1318945) (lf 963865986829303854) (lf 1318945) (lf 1318945)) (node (lf 56630151028807) (lf 136350046027820) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074083391570215076) (lf 139652338729014) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244315) (lf 103363488743436) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1187975) (lf 3391835) (lf 107762072190996) (lf 1187975)) (node (lf 12550758563) (lf 139650460082234) (lf 12550758563) (lf 12550758563)) (node (lf 5302181903) (lf 138549069316186) (lf 5302181903) (lf 5302181903)) (node (lf 8389500973) (lf 1144046261109653590) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288604689) (lf 2953019397) (lf 6936714450018637217824) (lf 3288604689)) (node (lf 93091568025196665124454420) (lf 139654083944560) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832836757) (lf 113255738097708) (lf 14832836757) (lf 14832836757)) (node (lf 2023603) (lf 846761398985261082) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 138549069406332) (lf 990899681972748336) (lf 14563877015)) (node (lf 68723570745373) (lf 139650459451420) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101305037) (lf 1080962874132054068) (lf 15101305037) (lf 15101305037)) (node (lf 2056379) (lf 6936642381429482881036) (lf 2056379) (lf 2056379))) (node (node (lf 2886000675) (lf 837768490630152197) (lf 2886000675) (lf 2886000675)) (node (lf 4899528773) (lf 918833290633904180) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 8855355991966666555450) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 82472901722126) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 108861181181966) (lf 1138821)) (node (lf 1026919682161262724) (lf 1116991672560844852) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663051) (lf 138549069316150) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 1144040761672384570) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403029131) (lf 3457383) (lf 7969822184643240591382) (lf 10403029131)) (node (lf 11879702699) (lf 139651801792519) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418185) (lf 139654621020280) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718439) (lf 1144052858850607200) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 125353251864604) (lf 118757993938976) (lf 12013707411)) (node (lf 31339772698647) (lf 126454441230364) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 139654620708908) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072821) (lf 1022425978204897318) (lf 2072821) (lf 2072821))) (node (node (lf 102265185853578) (lf 6040158213) (lf 108864268189756) (lf 102265185853578)) (node (lf 1515681) (lf 138546787336220) (lf 1515681) (lf 1515681)) (node (lf 123709823844560) (lf 1144027567130001460) (lf 123709823844560) (lf 123709823844560)) (node (lf 3383707) (lf 7674566187574735667212) (lf 3383707) (lf 3383707)))) (node (node (node (lf 303109) (lf 3178821) (lf 7969687075554907602964) (lf 303109)) (node (lf 2751782949) (lf 17046093831) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386380) (lf 1008918477321011276) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811083) (lf 1144037464345411660) (lf 811083) (lf 811083))) (node (node (lf 112709673787531) (lf 3539313) (lf 87971265249306) (lf 112709673787531)) (node (lf 62125695688745) (lf 17046757466) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178579145) (lf 1026919677798285356) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 693631315072991244) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 810731505810817156) (lf 10604290102) (lf 990893084097576996) (lf 810731505810817156)) (node (lf 136901614280873) (lf 17046011932) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526963769431) (lf 8412553062806469427246) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783959) (lf 1022435875286089788) (lf 17114783959) (lf 17114783959))) (node (node (lf 10478020867438799912972) (lf 17046011911) (lf 118761215164496) (lf 10478020867438799912972)) (node (lf 11953832472922519257092) (lf 95668115193900) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 107598678076773038304280644) (lf 1144050656874528820) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178773) (lf 91268860657676) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335879) (lf 3457359) (lf 91269397528596) (lf 335879)) (node (lf 15637749925) (lf 1026922978682372154) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 1008923974879150166) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056363) (lf 1144046260572782670) (lf 2056363) (lf 2056363))) (node (node (lf 7600770206283894702214) (lf 3473789) (lf 7969840201240773361690) (lf 7600770206283894702214)) (node (lf 12550824099) (lf 1135032459349426276) (lf 12550824099) (lf 12550824099)) (node (lf 1761491) (lf 1135009369000722476) (lf 1761491) (lf 1761491)) (node (lf 811091) (lf 1022418280415428628) (lf 811091) (lf 811091))) (node (node (lf 2214797335) (lf 125354929856612) (lf 990895283255083046) (lf 2214797335)) (node (lf 12550758555) (lf 6040240156) (lf 12550758555) (lf 12550758555)) (node (lf 136903762043081) (lf 8855446057362144362542) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531563521933528) (lf 2056412) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1297089471455658000) (lf 1026916379263352837) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 98531217785703672605851654) (lf 837765198806204462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 1026943867054456886) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473693) (lf 108861046964236) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1187973) (lf 3539291) (lf 14765162516) (lf 1187973)) (node (lf 26941055082509) (lf 1026932871938015237) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967751) (lf 1080987066475348064) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177933) (lf 1035951066443415642) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715087) (lf 95666571690012) (lf 91270202834976) (lf 10805715087)) (node (lf 101716973740181) (lf 139654620815480) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832672917) (lf 1135024762163740716) (lf 14832672917) (lf 14832672917)) (node (lf 1859795) (lf 1022407286104293408) (lf 1859795) (lf 1859795))) (node (node (lf 12416458905) (lf 17046945927) (lf 990906279042613296) (lf 12416458905)) (node (lf 16980091061) (lf 139651667558428) (lf 16980091061) (lf 16980091061)) (node (lf 138553499295948) (lf 8264979113515059462196) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436586065756220) (lf 990873291277369356) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 11476983971) (lf 918833288956182580) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 1008905283181477940) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642343) (lf 8265069188806141919290) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440941) (lf 7674566188674247294990) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 14765113358) (lf 1204359)) (node (lf 56628540137507) (lf 139650057412660) (lf 56628540137507) (lf 56628540137507)) (node (lf 13893214411) (lf 963872585442574394) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803273) (lf 1144052856300470330) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476787339) (lf 3359083) (lf 990895282181341206) (lf 11476787339)) (node (lf 11879702671) (lf 139652338728965) (lf 11879702671) (lf 11879702671)) (node (lf 62128917192721) (lf 837765192095219756) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718383) (lf 9298276031209849946212) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 136348368306204) (lf 6936723459416915230756) (lf 14161207443)) (node (lf 31339772813353) (lf 17046945820) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415303) (lf 810743596478529582) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007221) (lf 1022420481317765168) (lf 2007221) (lf 2007221))) (node (node (lf 18143888236557) (lf 125351036813317) (lf 118759872987196) (lf 18143888236557)) (node (lf 12685025441) (lf 1135030259721961500) (lf 12685025441) (lf 12685025441)) (node (lf 123709555343520) (lf 1026919677798596660) (lf 123709555343520) (lf 123709555343520)) (node (lf 3260681) (lf 87970325725196) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1351813) (lf 3342661) (lf 6789122476433113088020) (lf 1351813)) (node (lf 3288670245) (lf 918836587625283642) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 1135019266887614540) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 1144040762880344140) (lf 1958125) (lf 1958125))) (node (node (lf 112159850864772) (lf 3252619) (lf 90170288537626) (lf 112159850864772)) (node (lf 11216124826914660876304) (lf 1035951068658057312) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353737) (lf 139650056749100) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587536) (lf 1022418279878557708) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 84023517546404981246148614) (lf 102265185673274) (lf 103365099356196) (lf 84023517546404981246148614)) (node (lf 1116994424494424216) (lf 837768490630152220) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12691900407449987498056) (lf 8265060175009817395246) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66527500640313) (lf 15235252284) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88521357582479) (lf 95661135872005) (lf 15571058792) (lf 88521357582479)) (node (lf 13758931139) (lf 112160789856300) (lf 13758931139) (lf 13758931139)) (node (lf 130307766132933) (lf 1026922976333217846) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326229) (lf 96766418878476) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335877) (lf 3260753) (lf 96766955749396) (lf 335877)) (node (lf 8560118009301034123428) (lf 1080966174210916410) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854107422429315212) (lf 1117010365936238678) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 139652338761814) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187857) (lf 8925708295) (lf 108861986488346) (lf 1187857)) (node (lf 33538930286629) (lf 139653278654564) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 112156226453548) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 16845537300) (lf 2023669) (lf 2023669))) (node (node (lf 3825410069) (lf 131951999451141) (lf 118758396592166) (lf 3825410069)) (node (lf 33539064504349) (lf 927843783054671900) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101272217) (lf 1144040760867078190) (lf 15101272217) (lf 15101272217)) (node (lf 1121531562716496056) (lf 6493893502061884063756) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805829777) (lf 1116988374025961518) (lf 10805829777) (lf 10805829777)) (node (lf 127008023060679) (lf 95668115554350) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805324288199) (lf 1135033558256894006) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244321) (lf 990910674673270796) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1253521) (lf 3408225) (lf 6493947550754970746902) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 1117004866700378188) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071971074416656582) (lf 1035953269224816740) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1135039063399366860) (lf 1080989262411497562) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 11879456909) (lf 3624108037) (lf 7969786161343779700768) (lf 11879456909)) (node (lf 103916265447589) (lf 139654889267324) (lf 103916265447589) (lf 103916265447589)) (node (lf 990910679371776148) (lf 131948912263212) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2007157) (lf 1130506871300915232) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 98959536521221) (lf 127555160834096) (lf 1269787)) (node (lf 2089147) (lf 1080977167783411740) (lf 2089147) (lf 2089147)) (node (lf 6107619407) (lf 1144016572013559860) (lf 6107619407) (lf 6107619407)) (node (lf 139104127525053) (lf 990874390789013516) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1351717) (lf 98964972716084) (lf 1351717) (lf 1351717)) (node (lf 7047094345) (lf 1135006072748081204) (lf 7047094345) (lf 7047094345)) (node (lf 66527500754985) (lf 9298122885732774887482) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359023) (lf 6936723447322287325198) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p37756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4adc1c092b9055e08bc017802b256a0f9c95192bb82de052295cc6e90dc24ae43ad52b78dd21b843ad876d15fe359495b92b981f6158c045521d83a21e9e90e87a6a56f1db457f82311e3a3b3c1468f26a54714cc95152b58966022c2ac92b387d21222958c567255f13040454f0d95be188452b83350b6608643b692b11a323c3495752b18eda36e2786c35d040a0e3c78652af8ede35f41028f109037231c40d52ad8e1622f646388bd0db94aae45f8866a5531f6c3d6c8cb0f594a9e43392a5917e1f7a951c76d25373a2c72d857f1ce536b656c8dad0dd21b8494d875aa5434a24416529b8eda2bfc19e85069b5b2b7c35e86210eda36b474b876d1d161954325857b0af2396c739847f090a156407c92009b5b2b6456f86210eda2bfc74586bd0caa192c2b38553011639cc07c84850afe396a685c8cd0f4d33460bc8cb78206022a56fca5715b2192c36086bf15be00fc0208f5b1e2216d47a24b3186ca0d844c04adf820e1b84374875904b24a6c3b686f10c96022c90480510bd22bac7ad8f1d0ba63d2252bcad90de21ba432586e12546295c30a86c10d7e171c3ac85c904b2041c020808b0042096419a821095b31ba432586e10c3e1afc208875694af295c56f876f15b23d0419a8b3119a235e2598c361196d2b663b68ea294af4a8c56f86e90dc21d64310861f1e82295c56c835d06c2342a52bc64b0ede295c52a92a11b5a022a56cc6f50c961b8465b830d007a2cc456c808b0a0e36b6362810507452cc61b28367166132de65b8daca5472b7c37a86e90ede1b8494d86151e820cf43ad8f3102ea0c3476f82e11b5a35e465bc365196d4a6e37486e10eae05ec3ac4cd186d63342948c7a7119a1f0a56fc6e90dc24a6c3ad85630eda4a4437086e925361d64310861f25263a0456f8add0eb6192c95185071d1e1b14259857b1ca54a8e3b68adf15ba192c2b392930a0e13043624abd95762af404552a194ae2954283529f8fca1e6a94ed1d110314a6e19a876f06f11e7e035879f10d14a5e94b879ca533219c94bc8bf10b94a561cd86c08fcf22fc3f3529395ba2b7c04552918dd2192c37086150d820e6c3ac523f81f6022a0cbc17b011506560cb80250329141e16282c3011513fe27f86e50a0d20c6418883510ed48be3b5922e913f18f4356923f113d2ff66db838517f94a3e0bd8259251b041c04551ef8ed206048f7528b906a20c240ec81d251322d444b52338c7a48cc41652878ed20b3c1a152858992233a43fc8d310fd3d1e1e98f46a46b169491a528387a61752940c09d03251e0e33a8782a3c319c405691e0a4ff107c22b527d881e022a3e6c8cb0f9949ee3f092798f3e01aa410c8bf104149de12b862a904b21ec41252658a92499293ac5e10c511e5e3cb87f2a4e719dc35f52718d2a1b12452c8a50c7949be348878aa4db1cdc3c547918f222342935c48f0d6149a6136865aa4cf0f2422b526589ae14b2436c8dd10d9498e041808703d1220634986be8f2b1e54440522580d6489419752618e2e140292fc4d909b600c2298c0c1090914ae29886ed0a5549762138425006117662d285d8a4b716b434c83e30e7217b292cc2510496172292bc797113e18f2450c63d051e22844698800a4ab1dec31e88cf11ba227a929c85311061fea43ac79510e921be469886ea4a3108c2108030a49f00b40c9524d8b5e16c4018524b91ae214645a8850a49315cc33e8786a48f19942478419015a10da922c7070ee9490e357924191a2234c45747ff8cca48dc35787ff247f2374456523d8cf6196a414c5ab0e2a19e42e44793856a1ac2236c5a5105220b43c887931002224c45282930bb211b431e523b900622564638894a473099c147523784c60ad414751c3a38618f291ac3d30bb148ce45a88a4a463099c167834aa45f15c438b8780a45b21b446e88cea45722d4402469b84561a6c1175229809e08ac34d91f8a44f0cb4035922590461e7e455879ea4470ea41f34313807e092c0f8821486130c243738312a443013c126829b0455487e3dc921d919a1f7290dc0e903a1046608c81170df9486637786fb0a51485e01e8173011548562f084092405484e2d685e30cb548460f88212a41f01441d6841f07c94836201840508ad482e34c841f0cb5480e0279202a413013c127808aa40f045409b5205822a05cc09b5203845e00bc1f4520180a2102404551ffa23a1aac88a51fd872a44028fdc5ad0eda1cd437e40b9807602e23f2c8cd0fc947e6125804f03e208ba8fbc29b23eb013c1268230800f003c003800100d60f543cc8841919621028f9c4b5011547c63cb88cf0ef547be1a486db0ad947b63b586790e2a1e0a8f5c33b067a022a8f4c413011518be317877b119e1e5c41388b9068618e436e462f8c5e18cc36e8343117a231c41551e78fee213c8f2d1cf0c7610e2453c8530c7a1e5445351e38d421222264c8dd104d130e2618083099147862468419086d473e33891cea393168c385866b2391477e1688310a3bb16ac2e351db8f8a22fc3d851d9866a0c328ebc40d0ead1e163b58784a3ab16ac1e485cea3a71c24337836b0ee947464698828a39f02b414251cd859a0d0a8e5c76b0f05472610285bca38f103c31551c58f5a232c42c51c391a622828e0c7010cda1dd2653c2cf069118961338265194d188e31180890c49) (ReplayFast.packedGroup 6 0x13c1574e0b8ece1da470553038e1e4c0630a8756a5fb19ac102827ea5f71d9c74552f380a214aa96ec7110ac61d6a8ebc1c30b3d171e38791d70b8d4b6e866819f1f7d4b66831819d21a54b46399852d0dca1d6a966c7330e224ace2a6875aa48b00a421392b2939f135c28147618e22273a3afc75f0dbe1d828f8c5a1196f159465b5123833a06a47c744e78e22139c37e4f1d8d26107c2424a0f803a007c0c948d18d26129c36248978e2215843ab446d8d2612cc362406d807e00f478e806d06f611b41ad93010ef70cd4184446d80da0e0c78e8041138611b43898f11059226d456e866f07061c1c44b82650ef5209e3b292d88ef71d94492877b119e2374413834903022aca44bc37b070629b2236c06d07063c7402089c308da2b7452b85ef07061c1c2d1866f0eca287c10292cc88db01b41c189b480db3c7402089c3007a01b400d803f00f64bd42368713066a3c4418482c90dde08ac1ad87591e6217bc3b2887f0cde23441328343104e20b446e88b5119e225c507924513b1283e5078a29159227e62d289f8941f1d9492249f98d161cac98148d18cde1d9452a89c7144229642d1870704421a2c39585d723e2224243fc9a3130e25ec4c685a50d161cac110826725a120162c6887f11a111b678e92f526021d9402089c300da006c03d92fd04563cc489189bd141627c450785a30cce099c167834304421cac345882d08da22d440289f8a24701b403d801b1e3a4bd498092fd04563cc43b2804113864bec337912313b22954564826321e61694110872b0d1620b423688b51516201640288970d260a3c97985d6a2473c7497a930125fa4bec33782cb0e121d9489189c704ca4b6a891cf1d25ea4c0497e92fb003619bc384806d00f608ac3b292dd040a3cc401f912314b14bee97a92faa60708842eb5301966227c41b5898ca5df00f402092ee8f2f1e5c41352fda5ea4bf297dc7090eca01044e1897b131a4bec4d052ff8dca14743ad52fd93d61d9402089c30e12288451489c125f743cc33392d8a47748ec14752f98b46221440785b905d217bc18e8758a5ef1c1c33387758eca1dd297ac37f06fa25ca798c5ad1e614bce2f782b10d81423e89a908f062e447a3fcc8b50ff14bc689f906d05c64612977c55d09fd4bb601d804109721182775c1a31dd54bae01e803f1db23c2c1718f2aa07b42b481e81a31f25473634984af090d1dde3b28776a1e7099c8e650c1a096068c7cf4f318c1a1cc47985055a18241540ce90f2a5d30ac414752e7a0964b967cf81a3216d4b8e102913ea5c31a4c25786c4a5bf1834857c68f0d81215e45a88569f2b3e247ca81a3215d3e260ce81a91f114b7613382cd25b70d0c96cd1f1104d146e28d86fc9e2300f401f8f10a5af0b6c37e52d58ed2099c1a14f1d9e3a0e0c57e52cf85d2222e44588b510253c76967807b00da3c74306801b045a2784571803f1462448e1109122a5a7222446387f6a59f3c743068ae313c21a2c2f7804113862b5c2d1803d007e4b4c50d8713066a0c241878a3106b60dc4164872b044226c453385d704c61da496752d38082270c56b820513614b462eb92cfa5420d0a963c64f0d894ae6915882ca5470814785529fa57201aa94bc693095e1afa78ecf1d0dbe1bc49378afca3eb081488f4f318d1e17a278ecafd0e5e1a443ac83950d812b7e39985530ead295e34a82c10d81270e2d5870f0c2a171a378c6f115be295c4e14f11866a0c3a52bc6bd14ad36b62a6852894af1db44da803b007e295a56cc8b51115295e7938f1104ee3b124e1c6f1007601043b6865508b62a0c01d80411385273e2ae850293873d347a2842f1d89219e3f081d88f3b22fc3ce806a8fc721840e988330fc51d8e251929700d51bc695186e10dd22b6456f86210c96270c3628a571b5a273c963860d0bde16cc3b186f50de2195c352873d1e9a3c0c07888670eaa0b14045855902de05d476f80351e623d241f892cf0582086478e91f503f9081e035929f040d4b3e38386670b460c3c18681ff06b64b362dc87752597222446388d49e633b7c01a80f107d200bc1d48f4507ee0b0478ecee9008a3cc40b1822d1e3a0c5c11d922690cf3d3437086e9258e3c0c078873d1ea20ff40b2858b0946217445f88670a8d4b260b6808aa547118c56f89c3139e192c3628ad90dd21b84162850723d61d6c2ac856725454b1e6688a870eb54af643187c191961f0265bc56701152a1e0bb8cb6939f192c32a804b00a2120c4e78755257a4b1c54348bb91a622ec36e52c79e9a3d242338ece950f1bcc02680510dd214bc5438f510a263d2295ec04d1dd1273e026876d14723ba44e783171e61273e0278f1c93872b7c56c92bd0dd21b844e1875b0d7a273c8f552c583a64a9695287c4939f3d4479386f30dd2195c325804d0096013c0288ee91d9e3c741578f490a5e0a3428989cea58721943dcc8cd0f714af626084bd25794b061b08ccea57f32fc1b08cd8a57b15dc7ab52b99a161e6a4e1c9c3098212cc2a692a293871d5435e86210ac6022c325804b0cae013c157804d1e623c9c7748ecf1e3a0c5c14689c2a56f043409e52a38eda4a8c95ad2b50af215ec72452b59ca215fc73152a38eda39ec3b68f0d9cbe15f47264dad95be18343108ad90c9636b43628f0d0dd21b843ad864b0cae1db457f86f30caa)) (q (ReplayFast.packedGroup 6 0xb441ac53cd86d64c329e5c72b044227e440ec81d06314f262d2872b11792a1e3468a86a78f17bc2f453c586da1c243bb53c38dba233a93dd27b03a14f063809332a3b31c4c8ec53bf859e0d129dec16f029d4eee07e845aa7734ee46d9835f1c314ee61b683671af54ede1278230a76b020404281e8a7671c6c1e553b189ae14029d7c3bf09f94eb603f84cca7570b4418653a9869e06529d3c16b02914e963dc8798a74709941a353a18d42196a9cfc2d10df94e7633387070ee54e6e04f80dca73309bc9cbc27124bd4e5604c80b8a7271f640d9539187c611fa997c609265d4e3e39a86970f154e3619a8758a71720d442e5389804e0b6a9b0c7310b5a0f8c26b92cd0a9a4d829c3c70d0e62182433c91ed25fe17241bb833b270b07d4108533b8ae64cea9c1c6970e6a101c20a85e6a703135c27e537f84a208aa9bec11926f70bdc09b53618dfa14bc08e9360a6f30db43ba5377876e20fc03553758cf21c543c048c1912223029b9d1110a2642322e3c61b0b8d0f1e33d83c723b94d0633c9340a6e3027406a536f8e1a4bfc20a875aa6db1c442b0875aa6d71e444615369883249529b3d3590ead4d962b78596a6c7046c9b0c16d02914d7e258859ea6bb00b41f3535b83ce47aa9acc25d0c4d4d5e2b88500901b20343cd535582e604da9a9c20511994d4604e80dca65f19ec997534f8b560f24281934d823204da9a5d11d222e1cfc88153498f36203415e53478ade16829a2c66f0ee94d0e3e0878ea6831c548ee52378e6602142ac875f246e1d6a99fc56f0792135c2a4871b09f9499e252841f0cf615bc933533d8cf6499a99dc67d0f014ce604e80d6a66f129420f847ea66b1cbc3c553338cda1dca998c67b0e364cbe1e491dca653099c994532d86e647b2995c679245d4ca61b38775264f4a141a3532581f6036a991c67d23954c8634e926ca63f19f42ba8780a62f04140f452558eca099c1b39254a5ff1c343ac52f984b6189a95bc3e7005a0522958c11b02914a0e3cd880d057d4916295852909be052291bc70f0c4d47f629b8740a3df096c31550f38e5e3e2634e878a994f03e406d4a8784c62272240c64d090123761d483e891a7470c44948cd8e164be2317c7650c5d232e0259316918f007492248c5897e4ac245fc41b23dd1ffe15a87fe8b8f16ac2e348b98e524a0a45ac6ed25fd22ce0d58f8891571da487948a9808a4ada452c259150d228e343923691370e5c8fe43478ed20d1a2dbc5a30b6d04ae01a812a8bab16942ea4209806e0822105c03704150ee601c83b8876f00e41db43bb80720eea059c033016502be01980ae816300cc05840b5806602d209fc045027d04f6022813c828301140a0413b808a04ea097c035025d031602180c48193010c06440c78086031a112c0470449089e02382268447011c1114131806a04c21dec039077904b601a812c91331da465343d780920f5a1ecc04907b10f5602483d487b701241ed45d78b4a175a3fac8d30fe92136469884c910f234c44346dd91ba1b72448c8dd11211fbe45587ee8f5722ac3d548839156226a405c8ab10151ece45587b290bf22ac42f48479156211a422c8bf113120ee45f883a8fdb22fc3f647c5917e1f123ddc8bf0f7520d645f8844902f20d440b47fd906a1ff2429c88310a51f6644187d8913b22d44524889916a22ca43ec8c711892046463881090f7231c4444833906621f241fc833107d21ae419886a90c320cc43048499066212243cc87b1139203643d880c8fe321ec3f84015919a005241cc8cd10711e36465878c8fd7232c43c47a391961faa36ec8b90db918f6454863c8f43228c31e406b8f4601aa3cdc7a100d51e663cd806a8f1f1e6403540158f1e00521a1c76906850d2e3b4834a868b1da41a243498ed20d223b9c7650ee51de63b28778a3831d948e0456d8ece15b22dcc5a30b7116ee2d185ba8b7b168c2de530980a24c22239c05108e54aee02692ba9e231c4c7884f1d894e3c72468c67711a14bb633b92ec8de31dac37847838ed61e0a937c76d24dd49b63b6926ca453092c914469b809e1a6a92cc5ab24b1488e0289222a4931dac924521184964842902c03d240948561289214a40f00f4903531d812e02e2115c04f045508b6027822c845f013c1174233809e08ca1f4c05107d10f9e02883e687cb01441f243eb80a20faa3c5c76d0f1508c60278230842700fc10940bd807602f20fec5b103f90ec62d783b0826f00f409b40d98096036206ec04b01b917b62d685ec829701340a5414d809a05320a8c04d02a1053e026814e81b7012c06d40d58096035206bc04b01ad02ee01d80ba817f00ec05f4149809a05222e4c5ab0b9117362d585cc8bd716b42f545e98b5a17a22f3c5ad0bcd084601f8210843300fc10c4215807e085210bc03f042d0f2e02083ca86b31dbc1ac51d38eca474a2e5c5ab0b95173e2d585ce8f131dac3c447878ed61e1a3c0c76b0f014c1e02593069c171d9470552fb8eca4bea4e1c67313854c6e13c82751f594c661bf81948f1b1e3400a531781aa027c050865aa62b13ac8be53138a6e429a988d17f22f61cfc8b34f7d9efa40940d1907aa61f194c138826f0dfa137626e84df00614c36886919b0b16467a985c6530ca2029c926530781f611d4983447388e64c261d683e6a60f028406b53058096) (q (ReplayFast.packedGroup 6 0x4082004c2dd001201547f981350a8e3fa443287b9025d3fcea9b871f008e400c02490171d9e3b347f9454780aa01640b5816f1ff240742c385468f7f54dc38f82dd008e400c0249017001201547678ecd0e7a55047f4812f0f7e21acaa192151fe605b40b7875eaa87012480b805500b214242908545203955060898169029a54fe38f852505ee4b32a9bd5370092405c2038403010e1c7c28184d709b60532a9bc0870e3e012480b8ecf1d9a044ca9b900d05ee54faa9bc049202e101c044808701061c7c473527584a249d256ac73f0b6a2b52506c2e30b6a28327f9c14d005a529c2f283e891bf011c801816b0092405c7678ecd0a4e1494a5381f9029208bc0dc953707be3fcca4b81df073a0bdc90490111fd2069446f48e7808e400c02490171d9e3b34473822f005607e4a9fc5250299239e80e80472006012480b804d1d9e3b342f085e52a6e4084a53873f029a239c1ef808a8a4b149429386fc80a7012480b8ecd1d9e149c29286fd203a161c02390030012014c02a85e12a6e4e3c8108af90e7e4034a4b82dd05e60bdc8088fe903b206ac3ee87b9025554f63ef81d8a407021c0429202aa77093c1175539822605a40a655378bc217943ab553582d205b47f482e3201954ce0f88210a63f1c5c98f553182e204daa97c5ed26fe179aa96c5cf04ae4772a95c499092a34eaa94d0b91f4a068c826552782ea481aa60c70329814eee08293baaa4b03dc9b855238d761adc32d5521aa021dd2a8fc6c707421d7aa8ed1eb011618843af551b84aa0862a8cc68f0c1a1afaa8bc5ad0e724fe2a8ac50308a21402a89c7b30fa1544633a93ef86ea4fba9fcc4d727f11b2628386c78d9218fc36348b98b4a22e2a87c70d0f0548b6916856caa1b1c9429b950b8ee64dae9b58740aa130f8c9fb94fd0a6617b495d82512a0f00ac1155505879a122c23f550382da053aa80c891119d53fe46b88890d5953f61f187390a5153ee3008740a9f31c5c8e554f78aea1e1aa7ac37f1675482e2d6920aa9e71c4498f51d58e364752404c0eb057602bc6858808a97f52fc3a054f18e8223042ea54ef90fa22c2a76c6070d1e1afa0eec1dd0aaa167aa75c69124d953a692b87f2a9cf07849af54e590a62232a71c2570431538627e84ff0dda136ca6fd3550eb5537637684d90eae536e20783caa9b30ecc21854d786ee1e12a6ac2650685534e33e93ea9643099459054d18792270aa67c7170f094e5e37d949b272e0d62a66c3bf0761532e377830aa99319843bc54c7910e22baa62c6010b7252fc3a154c389ae15a2a60c6010b6d52fe44388c2916f1ff445b54bd86ce1de2a5dc6610ee552e638483610ee952de33087090ee552d61e48504a96752b495d54b18c4201b404554af8986133407d8488a95b047408f874ea95704142ca81e88e9f1d3c3a486fc828700ac01281432855504e1f483e5241e504a3a9c16d0ea61d34a54c14d294f047c08e86fca94b025407a80b8a947004c0058467018e0f54a50c8490f69527e086812ea7af18fc326845a88c3189c9eb862c88b311843228458a93b1154221865a8fc703c43f184a0a9370b5c1378358a933174c112549782da093c19f54958b7e111c1e5447d8bba11f41f354938bbe147c1f454918056009c0cc548f835204b2a46c839077a16cc10c548b821e0674096406590721ee40348065025a04c40098203077552263aa9465290f19cc31454858cf619dca2d471d8e3a173a243c8490f9512062408486a90718aca40c0850ad151fe5ed857d17b951f68ba846f200d51ee08384cca8f301fc2b45477889a1332a3ac101099551ce09d8011044551c620483eaa8df1b7c3768500a8db18fc326845ca8d705e42b454698112020426554678be20ee2a32c7550c55518e08d92baa487198492154618b1245e2a2fc7190f11517621f844f0cb5516e12e84150eaa18b2a2cc4e309e21bf2a2bc47901b1515601480baa8a7048404b83510331514609086fca89f0434096544d83ea0852a25c2fd026d5126125822aa88f170c31654458a420532a21c755067d510604b80baa87f023c06380b11a161ebaa1ec12b282a04f2064c08f019150ee04a80f501ad490e9218772a873055ca1881110f621f1409e527d808249f276dc03500723b6a772c047008a3b92a1bc71f24be140aa1ad2cb0b6d50ce07280e321f950c604980c6a85f03c40738ff4a2db0ff41fb916ca85b00d401c8037209d21e63cd88790c0950ae26e852ca8531bbc37d852c91bb100c46e542783024ca2a12c36f284719bc3bc5421815a06daa0fc0fd017d50760b5814ea8370e5c8c2541981ee036aa0bc12b282b1ee43e154138d32196aa08c0970325503e07a80bea81b2044175540b8e320dd416891cb0c8e0d62a04c24324f1501e3808776a80b1eac3de5403883610e2a00d27910d215129ffc66d0ef14ff608d814a9bf337e42468deea7f707fc1d985cea7f31c7c37e53f78d321ce41f185e6a7eb105431653f3840a1c2c2dc53f186c222aa9f7c71923954fb639188bca7d71c641bb91caa7d3081417453e78e5e15743ab53e586a21bf29f1d25d0cb54f862a993d4a7bf107c9c8c69927214f763368e34a7b719bc3b953d98b86189a9ebc7310bd94f563998712a6f31c249bc53c985961c249e453d38e5e1c4e38983350eb54f460b48148a79f) (ReplayFast.packedGroup 6 0x31c234fc76d0d3e1e2c375865aac4b19d491755f9a8620444afc5479810651e2148c6870521588e3c2870d0e322ff202cc67900b15886306875eac3f0d945b2561d91ae2b642de561b81ee4ce2b0cc35f0689585e07e931cac2b02e422c5577821a55daa27c155289d584ea8b8136ab9f572423295ceac231a6424254518ce61722091c12328a15836047960cac1f188c8eac67b23a9583607080b0abc70e9caf1560b87f649e2b04c03907ee49e2b03c01f003205d4208808aaa97552c05856058b160762b01c4070115580604995acab8f055cae355ff88561282afed2790fc2074aab5c1012ad557ee0ce81d2a53f068c04880ed253e579aa47c7b9291d50de012801f003200aca1b55f9a3b604eaafbc17908f5510e0bd9442abeb178411755f3a54a0762af8c1a32bc957be20483e8aa9355240e855ed81fa02eaaf5c0fd017157a622484c4abcf03b421780b0abcb024405855cf90ba216c41a8d0b2b9e578e1f883d4a58b055c962813cab0b0974045557782aa5614abb55e18c8a1222aefc0e1085e11aca1f53fd83724ff2aeec08f01c2031aaedc6152bb319cc36055d782360532ad0c1c52b41575612b920090b3044c3df43b78942217442c883b0f5a0edc00780c6aba7044c0a6497792ee25cc04555d1882216542b455cf801e02c2ae6c019003e022aae5c1f505b50c1600b801d01150bd618282f50df957261f884650941571e022927aab8b104408284c487570eac1e555c39176224c2ec55c1801602c2adfc1370e220462adec7330e620fa29bbc049074e4ddaaddc25d0c51522e0ae948aab73048c0cc55b786024812adac0990136196aad9c5c3079556c623580c6ab5f092ca9955ad88ce031aad5c28d018955d601a9574ab530e9c2e983d6ab4f07249b855a5811e10bc05955a38ae2533aad0c16f27f9567e26b853288f700ec07e808a88eb11d423d865aab3b0fbc1d383d52b370edc41c8842aae3120420f847f28da1a84ab855998e021dd2150c673252d0a6614c82a10cb5565e289813cab2b043c171812aab2709dc0594287810a021c2f0862a84fb09f43198286a88f103ca2352a783a64a9c2a05591808e563e3cd958d904a0caaac5c03702b601142009408a58704b49618540ab1300a406c420b846e07b4105558789ae15343888502ab0b50540964005908e49e400283d491bf03bc46f558383a6487c09651e9820e47a2ac0c03907f249e2abfc093018922ce4598f6503423dbaabec5b9110e224aa1cc0e328713c2676a8f091e560b9476b557b85c2057c095557982aa55de086813aaaeb49e43de812caae703d4ab8c09501a93afe79581ad1d7d55be0748091015d3b662ba83ca9dab55bc76c82df1da955be17082e31e1555b607d80952ad7113405d420783da081aab4d5690356068476855699db206747785567803a01bc05d55658dc6472aab1c09501b155863e3813caabf1af49ac554d81d20244aa6555d913a20b41a4555b8fb220baaacc15b0a22555e09e9555a57a1502aa9c5f70c022e8aaa8c0e124f1014e0b48052aa9f1eb4062554d815e552e3d381d2aa931f6c3e0813a8f3f16ac2d8879eaa8f1324407554582ae04f2aa1c0ef250555060128136aa6f1bac37b852caa6b3d3c39f8f2ea8ef032c2425445869249d631d856ca40716ac2d882570429407668580ae91fb23ec47e808a91ef23d447b808a9fe73d3c7a5858b1e012eb620583ca8ea700f43a94ba9974a2eb42f88ba895f3102c080844909992b562d585ad00ea01cc3134a19820251da46fc79d2a79203640682ba91070404262479f84aa08523c4c70b0b6a0ba23a9c115012e4932301c5ab0b5a179604380850c4d151e20986bd09f7041c26540598e2a1e2202bc40924e9002602280091fdd01563cf854080133b3c7668049008e405c80180550bc2179427d80090eae1d64290875280133b3476780472006012480b80550bca13eca5380090f7e4072004c8df0b6600240239003292e40347668ecf0092405c02a85e509f6529c2f090210ba2016402b873f0c06220c43495430a8e053246fc009008e400ca4b900d1d9a3b3c024901700aa179427d94a70bc240841898ffd11be407439f8a192a6a283617181371fd1239e0fc82da91bf011c8018ecd1d9e012480b80550bca13eca5387be89f7012480b8047200601542f090210bca00247678ecd0dce1c4438d9497062640347fe84fb203a516427a9013141a3fa202ac0472006012480b8ecf1d9a0154117802b03f2237c29292030299237e0249017008e400c02a822f00561efc80e91f91ffa0024388871b292e403427d9021081218a227dc71b0e222b5439f9013143213ec1718fe88f7f05bca224055808e400c8fc8ffd0092405c044808500aa407429083e9005a053202ac0472006093c80682512042021400485350e7e1d7c50c82e31fd2014e08981368013011c8018049202e3b3c766871f0f7e00242908525203a07e4029822f04660944127838300aa4082029c049202e002402390030a4240743df85e1271e4084029824f00ab403439f8af880a7012480b8ecd1d9e002438f8527294e01540a4852100a63fe446f900d03be239a02ac04720063b347678049202e1c7c004852503f21484042816b045e014c7fc4009808e400c024901700123fcc0b6816f2406403480e85e10e7e)))) (q (q (ReplayFast.packedGroup 6 0x3612b99d19f234a1cfc8c25731815a3efa6d3cda7091e3652b97d6652d5a1b12b96c7370df95cae33a8780ae530994b45572785f21bf27e4c19d20cd3cde79b8fc8ae4b00fc01e83109f935c1c7e4569382d25a4a450c5a50d160884450572384421762361c693094e1b0ab90c0d31e3959beb3788aaa4d31a54934571f811e0384059571d881214aab8dd563039958ceb1988d0ae33446c83b81a91fc95af633b84a72d795c5e2539715883e116aa0bc10d02aa505ab89c0a32da53e0e0d78f82ac5f1a5c2f348a7914e58bab88c7152e1f19e42e7570d808200fc2e7570b8e6e14a29f6c5a527d95c2640b88daae0f56d405e5705891610dab5dd6bb06911e963c687a4ae0719ec22d57018b6a0ee2b7fc70f2d315bf61ff879cadf734342f88d10adf317bc33d965aadef106444e56f590161f1a9b4c66d0d1a4da2b79c68d11395bc602780510bd91fbe11187ef0f8d5ad634196b4addf022411656ed883610dab75c6830bee1c8c2eb56e9a552074aaa5c09101d2067caa5412b821e04aaa0bd41702755b9e2fb87230e855b9633d85caadc706d417788110fa95b162d296c4a5af00b401792d6adc3123cb1756dfa51222e2b6ec0ad1f955b6e2d2868911390f0601783c12d315b662b6863b068d20564298814adaf025c0cc544590da1324a2256d590ba572245bc8b70d615b4e0918198ada3021c042862cad9f197c30086acad9b123c35654c7a98e1ab2b65c86d0ad95b262b6863711795b1e0c08c70ad8b1ca445e56c390f61e82b60c6970e6a17a2b5fc69d2d67107cb5956bd883e1172b5dc6d911390a0e056867105055ae68348fcb03524422b5bc1af221149ae342926a9183088446056b58bee1abab59c4a509093a9e3008ea688a7322c60b822117d1110622084530cb5531632f94c49ef306ac0d68f78ad63106c2b656afab6a02eab56c0ff017d493e31f864d08ad43ee34386ae9f733ee487d50c78052493a856d0ad034e3e4a7dccfb9033e431a430c06b10c212828c3c101263922b62f88eaa912322444565097a12e14648c356ab8bee3a6ab54c4092d395a9e7448e590afe39c2b52ce571d0e5a8e2bf8e6ead4302b4a74569fa4324aec299569daa5a18ac8ee45c98106020431582110b91230639186830bee175c4608742ad37199414156998b9e54b4108463d883618f444e928b10e622faa65c097017905b636f94ca829705b40a556978bde1abab4ac0cb09015a4e089814aaa07540c0a7816906195a462f7968f85621b1ab46c6670e0e16e28f9c4bb23e55a2e3ba9285250d59d6b3f949aa477088491d9674ad13099c345955d8ed25572b43c6690b460814131836924ae1fcc8e756858be627e2b41c40907c95a0638586012ce559fe013802b032559f636f926eacf71da420d889d0d021e2aa74c2b504c653a41414fa5815a0da47d2557d8cbe17c4abe9674acf30dac13182b523a659de97e94b98ffa236a957c4bf255d20763958221103a59d29f8d4b9250a4fc2b3ac5f113f15356166835d29a959ce19187270e85598612d9660ab871694ae154b18c3e52c29b0c71126c14d3e38d934eac9f096cb27548f82ba523aac1c15d2b05573e07695cea6ef0fbc9bb400580920012a6ec4e329b94c3e3b7930eacbb059cb2e563f880a58fa962c111258956ae04995aaabf7055cafd554d833e5532a51c0e72945050e03c8142a7a3044c9e85483882a520a91bc087246d1ffe34387fe8a7f05bc29f564d82be5932acac15f2b2958060739600ab2703acac955ad81ce56b2ad8c0e72b6156a61fd95a8ab2f056cacb55a581ce5692a1fc0e1287d52ae0b894aaace3056ca4f5499847a5262a44c4152911519612e94648a8705bc2a1549588265252b20c4092c81111e2058446aba305e4ae85437826650daa23c257288d510e12e9442ab67103cad955f584a257d2ae2c5952b89530632f94c0aadf067cab7447d881211f245cc6891171524e20a9492a9db19cca7640c981c20322aa7c253042550ce0739432a85f03cca17532f8e1e4cba454c155115148c63b49230900f039415e954f100d597e07a965e8013010c004556381ea558aa7bc67d29ed11ce20284728de3190c378522983e248a2911c4032445484601f92108b8b0b542e252c382c24b0ab37d28b11b61ddab36c72f24dd59ae30b83c6832f09640cb5455a8aa0f2ab34c4130d7a096c31645438a46053229fc51d0299019e29f80670a85599e1fe80f30f1d599608080beacc71c6c2e656618a0e18aab2fc09528761a8406a5339838a4ce2b2ec73f065917ae39c85ea841308f42da81ed0411596e38785c8acb3191424256578aa614aab2ac1670f39594e07f931ca38b471425056518f4e486ab27c6bd28f64754316563f8a8e0f8cb1f564d85c604c2b25c101089a5102b24c80b0fc147a612d91e881470294051865aac8f1c6ca285645820e096c35e82c6ac87041426656418bba11dc1f3563f8d7a47ba2e2c2d30061111e22385c5079558f60178212a89307c4a24563b81f61312b1cc693083e58de33b865a886319b420d8430a53b0b3c18d929d06854e7e3b7939eac6b0b4c16a925cac6719dc20f8f1d053258c607c88caac5f1064218562da4821ac299dc70d26754f0e9bc82cb278558ae37286ed0eb522d62958733116a14a2b14c40507cd589e6318c530afe) (ReplayFast.packedGroup 6 0xdf4b3f8216a46b1a2491a58778cda4de2c3ac1ff024e0bbac39c71f007e00f41875871895251da786d2b51e195f6e20f97dab0df302c2bd8c06840f011c10352738d2249cac36c3672ed161ae94292f6a9e31c941e9868929e161a62578596a3fb1c948fe56cd8d0a5b32c33c68f2a5d619620483e6b0c71a2c2ea4a878b462a1ac30c1f304e550d633394352739617e1b88194b0bb0dc41ac4fd19fa216d47d5585b8cb2115ac2cc5791cdd615e8b885b522656156ada80b8b0a7445c0d68fe0ac3706ecb0d58518d320f8cbc481c5091153c62f994f0ad9b1804b66584f8d2611fac26c0ad1fc92a1e3358a86b097099444c58499cb215ec74456f3a2d2403c1469156ab93099cb7947d790a21f5a9c5d5e327165722c23c5f1191161161c18be6b08717c445c5841820e131ac1fc8d7273960f646a8772aa131a64a84583b8d72196ac1cc7230cc217dca8558378cc25baca808772b06b208c19558338d0a1a1c6a34e9f8bee17c474f58318aba60be388875ab0571c3cc15582d8c2a1b1ac15c6910e5e171ac14c69d08fd609e23f9825880e0fa2947c7330eb9171e33986152bb64c0c2e386bf251e1d6270bc2791fc9309e70b8c26ab0b104cac253018e361ccc2a69300b04712bc2cf582182f2022c20384110901607e3c887789c2f0e1470b547389d64f5a11bc4d70a9a14b2103c237040d1fb63e287ed28e5607604780c4b037053c0a48733294d60663868780b02f106c33880ad086e0fdca01581582e2481a9d2c161021e4e928f3c0ad0ce2479ac09c41f094e115ac08c8d313f1603e05e94cb04e20d62c06c025301701fc09b576586d24b3a9d0d1d306d60814bb288d484db09b49d05809862a4fb2b46d68d25964e72c03c3f907fa10c2c02c82d105e21443ec980383025bb42c481b2b003555c0018054afff487c09848718cee21c226cc4ff09b20f2abfec10d2ae95fee41495af0bd15fe62698014ae9b214421857398cd65ce2b8bc5ab2e99369e37c8da6a4d31dbc934570187f65c02b5bc1a92d6d0f0633d83c0acbb0924b2e55ab81ca56aaa51c3f12945050e0388142a7e719dcb8b453f8cd64fca08fc11f0a7d519620a9464a7cf1c449f357f78cea4faabfad2010116012c24053c38e124f0aac8c0372b215f6619897d8afe7104c316808109995fc6040862ca59f19ac9f98205259d5fbe33b86c0afdb181c99857eb8be63a72bf4c35f06c632fabf3d7b925425d4a0ebc2cf03ae5ee2bf2c26724665ee2bf1c6730c0e0f7abf0ce6719f25eac6ce43df8e721a3c9fb86c10d7e179c16283df09895f7e20884c4afbb0e443624b2184ce2c82b17c7352c5d21c625c86c48c7321c443b88bd251618e41a457db894e11fabecc25706115d9e3379766afaf0d7468c57cd810e5f32591c36116455f560d4943eafa7094c1d157d18af23a2aa2fc67d28bd535e2bc8e808e331c64a6b57cf8cf25c322e5c6070b951e5e3cb91cea3c7034c8f1545f86ee517a453c419114d53be32f860129f653bcbe357cd80fe131ab9ac3672e6a5f2e94297b8af931984bb457c78d0a125435657c58af62e12be1c57b1cad5f0633c93eaaf7f18045d357bd82de5eeea538148af730b3c96a543d821a50f2935c66324d55b3e34284952d9d5e2639c9788af6f0ea41e557b58932198c35857b38cc633a2b24d64903a14f8e34993e2aaaf056caab57b18e761bf2bcfc71f09fa14041e2979eac330604b0c57af8a0214142ad83caadef19b4b7b57ad8c9a117abd5c703059e0c8c10294d506ba5d9441556738e0a59ca9fdd3fb239d5ea63b482650cca2272a7dc70329f55e9e24c8d80af4b12bc2ce57a3881a1412bd0c04d028a4abaa44c4af0b3e0e8c97086c70c8a4e4412e9488af3f04d4045579d8e0619a42dc579baf3632e41af8b32af370d741b18b4aaf331c5c3c157978a5a1ce4911579589ae1524295852d0dbe1ce4bc9d2230a054e969d2812eaf2317dc45c578f89ae1524a7e578d8dae15b2bc5c1812d615e261f18532aec31a4cbb057878cea295ab64c1812d915e16836904b034206b481d94411ef55e0e322864d0d814e4e9c9882eaf03020403f833eaeff069c7cf577d89721b1abbdc1dd0b3e1544283577989721672bbbc1cd0702558abbac3692ee7098c15a8282ad37099c1b180ad056a0d0c3cb969a8fff17dc11087feaee3099cbb4576f83023192b19c6932c655db608e8150aed70c0c1d15769904e0d0abb3c3652e515cfe347973eaecb204417457638c7e51b422f840b0995503603f82c6903705dc0f44319a81a23520ebc2211056206c18c41d583aa01840eb5761894e49cabafd4a702a15d762fb92312eb74a844fc573f8ce65cfa93ac18124ea0d2abacd28506855d5e30094bf29815d561288230aea70884b7557518bee1752ba7c0a303315aee1b182650cca5aeaba6c5ad0c463d62ba5c65f056a4fcc969d2d325f95d2604b95ecae8f08149f9888b91160bbaaa3c2cd04ca08141a4954705dd5d161af836319695a3e245968ea09b08141b4904ca4e30b04938555baab606d283ac19d20e95d0e0518190ae831324442573f8c0e1b02b9ec68d0832495ab79c41d2de55cee33991dcae7317cc9f95327a64e1ddab9bc2cd04ce0d22746c6011d195cd61b38776acdf0d84b3756898b4a5a226d3c6e30b5648441854d859b4e)) (q (ReplayFast.packedGroup 6 0x19446da8ec9007e575412b8f170912022c2378a98851f1b8c32091cb0c062b5413383410b5a16c414482330df216ac15898bd061654dc3458221051e632478255378b5616b474d8d112e8236c2a9ac36717553d662d682891eb23fcc2d582211d361c0c13382cf0c821b8ca9a91cb1d56199cc368baaaa6b16b47ac85ab04423a6c56a82cf0c820d6c96a928b11b63444ba08db127d64c1697b8eaa9eb316b42d882891e8f08cc78d4f0b8cce61b26dacf050c061be42d586e31e260c2cc644ad58b5a16c414482331e361bac37186030bde1d6477186410c921b04c6598bd0d7e0a2437c85ab0b5a2a8c1108ff31d362ba4a9a97ab082262bc2838135061d22b661382211a711e7ec6e8b368c07180c7ac8ad50c0619242d586410b5a22b46da83950d823b8c7528de3066a08843cf8f471e0936d61ca88ad0dc619041c791cb0c0619242d585b10d823b8ca9b8d6106760cd41bd82151b6a386c1b08f471e1522b61c786a52d560cd4982927d06f61b8c32091cb2a7622b2982d6ab066a631c3718641071e472c4568395260954ee95f8f3ea60b5bec982836b1e3d54de4568eaea60b0ad4b7d527d8b5616b46af8d610be2356a7f9cea91bca08846b14f199d1e17c47494ee3ad5616ac2d68c8f2fd63a92575c6670e0e58749ce4ad58b5a16c4a9d4aa394722bac11089e8915b16ac2d688ac831b06340c7924c8c0716b430198e10eaa16ac551935908263fcc1ce859e8c07638419a920315462b54c61825d0c0649f47f986410dc6472c7718f191e7d3d1e74e98bb1b693c662d598e49dc70cd437b86530df20d649038760954763843aa86410dc63b8caaf8aa3067a0b14c6a98e295471bac32486510dee16b4026804b00a22bac241852f15323d1c5514ee3b1c23fcc3aa85ad0b620974117864125c2619498298b90b5a013451c8aeb13d254dc1108aa31e323b8c2898f16b17363842d585af0c3e3fcc32488710796190436284c104ba1bdc90b8760a60b3fcc324864131c21b1426086530dc64c1419e838f31c53fce2d58ff31d1e62e4c7085ef066a0dec6d598e79c265d04684555f8b5616b4aaf4ff39fe662e2aafc4132abd3fcec7087550b5a16c412e822f0c92194c2d586410dc60cf41ca838f072e4c1415791cb1fe603ec20994b126b1638e8e594b0b173638419a92033172638419a92030b5a16c412e822f0b56639c78d8f0f0442638c6ad58e78b563774c708335240635c47878205199162e62d585ad1d3636c4c5c8d10b1cb632478758e39a56081465458e18b5a16ac311825d3162192432083950d89637ec6e8d19166e0d9c66c58ddb1ba387c1b78b6eb1bb0d941b18bb4b1b71ff414257418a7e5d04a6a58d981fe635e18280b89da73b4c768c1a9033e3b42b82c25b2e09632e2d585ad31963432c6ac6490c820e6c36258c9a57e63246dc52bfa57e0dac1b28d7e9df33aec77c82771ded3bae128822c9da73bac76958d38e0e4ca2c68c6490c821b02c67c5ad0b5e14841f458cd86d64a8ac65cd170be63442456c8ad1d45632675182051a31631e2d585ad1b5e17c46d858c58d061a1472a58c38b5616b4c60c0830102189ac5fc4991a1161962d685af30c95aae2d696aaadf716ac2d696faad575aac30085f11d515aae2d585ad2d563a82c5ec5ab0b62553ac5dc2051a2962e61028f0eb16f17ccb8b58b58eb6105497c58b38822132aba5c2632e9562c62099704a6af135c2a4871726ad62be6db8daf0be636c2c56cbb3174e17cc5d558ab8c8e193c36058a98bee3232c53c0e902ba06a40e8523f882248fac52d0f11f3e09dc88058a18cde56623fac7f51001627688d85892371626688d91bd0b1646e2b2cc63f2cb124864908369143562361b5836f11f94d0e1fd934286330c643ba58398a9a1d5aaf0c66d0e0217dca7f9332948f187c310808a94871b7c372988c947f28fcc4c8a5100a2012c2b88717148e290c3c08a4d8c7e5782523ca47313215245284a3fb132294429a8a69147e154c532870114de6254a758c273072297a51fc04b00a262645288a3f313a290c523ca470afe2932c4ec4a5090128fe5378a69313a297c51f806f00ea628452184c7091e014402598a3a03611bc8d858a1b12a309cc4e8a5f0a6a43cc532989f8e0260e2c4ed89914a229bc0258051239a290c027989529d6309c5238a2307a6456c110894307162722c4cd8991499626e34e841f0911625e03880752cda625c2b458998af2291c53798978e6e135cc4658958d2e1cd4b785893880e104423f589186da61f2b84c36d278a5c2417755d5807e5752c47c4070f7e148401683e4b11b01340288532ad3f1bbcb4f588b894a1162c44c9f9184d580e0289602a7270d8c0569393274558661669618a7470d8c9d1588786ee568ac42c3732b453ab6911852a991f3ab464758838d160a3a756c3851d59556e337836f0ee922de3318687056a22dc1415235aab60d2274ac7292469075e39581d698f331e474a48e78b5a1ce41f186992f121bf42f694a711cd620621380cf091131e61c28c78904f209c1a4462f8dae1b2c36886d90c5d10ee94588db0ef110ce21d863108655c162d685ab0c5149c6b829270b0ff19b4b76587d8cc21dd295cc6cf0ee90eb62f685e9075a5a0a147d7b904424ae4147424f8e3e5124115824f061561ee12b8212b0f3) (q (ReplayFast.packedGroup 6 0x5ff2763c59515453af61f996549d6b1bac324878b031936d61b287749b5f19242d586410b5a188cb8286c49b4f1c1ca1a4d2b82d64ff256ac105154705e40f44a3981fa07a251bc1b903d1231602680510a5d22b60ba875d882215a23a9c101089a02fa371c09101d602ba329c7dd0f725932301c29f2b4d16de11d831704450aee0779649057508be2f78758842b1abc920987c831b16ac0c68ddd0c061bac3718653042a1d642f7822f0b6e0ddc1b98cc91ae25d046e045b7831a194c10a8de70b6e1bac37186030eb218843ad8a351472192432086c5118a376c96692dd1b9e52c42be846d1b9516de2d5818d1bba1c1c3338653042a08bc1ad86eb0dc6180c3ac875b082a17bc39e85ad1bc228cc51b86490ca216bc6f18627046a16dc3a9875d1bb6154c6e795ef0eea11fc46b96df1b951d767918f2f1e023d2c0778163093a489a3a9c5ad1bc21a0c2d58ddd0cce17bc24594ff25ed16de0c68653042a0e4c117c6eb0dc6180c3ac875b082a28e42d58ddd0df219042d691cb0746379c0bc822f0b6e189a117c6490c821b1408294b0842b194c2d5818d1bba180c32486f90c821b8c11791cb1bce085436086c5316216de12b830b199263346b8422f8b5a06346f085ab1bba37942f99717072606346f286530c92190435298d10d8a08bcc58823504ae1d741ad85ab1bba1c0c2d68de10be628cc51b86031e463cbc7878f1b1e023d3c07781630ea6379c33392f711ae2b642db83f92b22081494147538b561d4c6ee475d86b616b40c68de10e4616ac6ee87030be614d4787874111861e4497b8de70ea70ddc66482051ae1194e0c68391146a28e430186eb0df216ac2d886e30ea61d643ad865304b6187c162808b042605d41858f091ae11d4e37186412396379c2d586030df216c479f821505863324109836b061635c210ac5ad1bc216ac6ee98b71bc906360c683910429194e37585ab0b5a1b8cc5a8758851f61cc50f4215851e0e04147837b042a06341ad85ab185e32145e982cf0cce1c1c1574215851e08541c08c988beb5b1c58f428f851e08546b285ab1ab6199c383818d06b632a432985f51a55194e1478ca9042a35942d58d5b0e0e2cecaad88d715b21924320853f0bde1b0493e45f586e25ca469c42af84ca5da210ac18d06ee08543018f2e842b06341b9818d051e085416583230bea0d6c1c8839307020aba2fac6030dd616ac6ad8d391952358cba085ef25fd0abe2d885ab042e1924329838d0bea17bc11782af294a2f4c2d58ef90ea638545b7870b0cd60814ba381a91d791d4e2d59741190908be2d685b104a208ba2fac6030dd616ac32086e30eb2295c70e8ea11a2e3b8cba04215851e2b520c6c28f115a1d4c10a86f90ca60d643018f2b154617d4975818d06461bac2d685b10dc60dec1198d630eb63c4ca318db48beb180c2fa837b1a5517d637c865306b23cac55185ad0dc661cc185830d031a47e475a42158c063cac55186490ca61be42d686e30bea3b9c10a987306160c348fc93d10226071c0e081cb249a3bc477e8ecb0eba02340b180e3055e031469c8d510f5a06046afc7db03a1085610a8ad59a560e04600475d8df216ac2d886e32a9e0c2a2fac2150c063cac37c85ab0b5a16c43718045062e0564789822f04660aa48fb91f9046a09447658f1f06163cf40728a1d1b5e631c2fa9348842b180c79585ad0b620b7418f82151e2608bc11982a923ee47e404282511d963c7c7848f3d0eba481c778475d8b56024c40385f10702321210ac6031e560c8c19082dd0b5616c418b8ee70eba2b540428169042a3b523aec2dd0c063cac37585ab0b5a16c42d786e302263b5490182151e7a02242e98f3507d2633c0a3875d192d2b560a481c70382072c7788efd1d96038cabf87ad0fb6074409b9568954701340278ad48ea72a8c14787531b4e0dec6af4ebf9d7e0db41af8e1e9d7f2ed41b08b6e9b4f3594695836d1675357e95f8e1f2fae36e2551c28f0c061be4371830b15461b8c3208d5f1b4e0d9c1b191cb1a31369e30186f930e6194c6d38d3906b206345f54da78dc619041bd8cd9239663726afcd5f16de0dec59d4d5f9abe1b8c32091cb1769357e1b28b36954716ac2d88073042522b62d687531d560a3c6af86030df21b8c4568f2b07022a8c1868da71d6b4f4456a4db5862e3b9a551c5ad1a2216ac74d85b1042e4a8c6d848ad8b5a0deca9a8c268ea71904ab2428f8b5a16c414482331e361d4c14785ab0b5a16c41108e9b06fa22b41a78371072636c45d582171a2208147838ef71dda0a340cf8ec7294a3af2456c5ad0512180c32986f90c821b8c8e583a306b23aaca928bab115a3c7c1468eca915b16b475a4753851e0a2430186eb0ca61be432085ad0dc622b4551822106fa0e441cc91cb06b23aac5d58753062e36d47f9875b28c63b9c75ac36f1a211d4e7958efb03563afc3a98ed69b6b16b45d586f90ca60d6430186e3062e0c8c6d893ab27a21d4c7738ee1035a3ad2456c5ad0b623d1a147c28f0b5a16c41448233115a3c6a56acee7062e3c4a147cad5059e16b42d5828f06b64b54416928b2512236c4fc8e9b260a19049f59536851f1bac37186031eb21d643ad841504ce0b3c1a085ad0b620a2411985ab0c82472c14783a302f20e340e181df1b6a088474d8eab17561c1c7854db58c92) (ReplayFast.packedGroup 6 0xe141c787590bde24cc49f87e712ae0b343b4883f051e5d049c7887e91eb20fc397870d06fe1f9c14788f5122e23ec48288f1059a19ac10288cd09925ee448048fd86b620fc1bf807900ee00ec00c801700f601f498f8199133223f44f8898113fe40cc4fb4999803220fc1bf8017033223dc822931f139a266441f8771051e271c9268a3d1496263420d87672d0e1a347c48a40933320fc3f3803b059a2a2c4cc8a7913422aa433880ad03023adc53f4999907e00ec01f8a8f133229cc1029304951f2a2c166803f03022a3c4c98205217d2a3e2d1866914fd2a2e147826704ca25ea53fc181069259ec41649cd907e0e14475483f907e4c7c541483f939a287c3f38add007600fc4da8205107e3eb24eec42b11ee1f9c03b807b00fa1a943009146939b273457b88f70fce2b7403b807b00fa5fdca69862d099a2bbc54186011fb5273655988f7158a010401e95870af22a8247bd2ef11ed247e1108e9491ef58943f388f7122e0a3c4ec807b00f201dc03e929300762b3498f8a790ae24afc7c482c713422a2c26382b5015a123c7dd48f78fce0a3c03c807700f601f448f89df11ee589431689dd263e27324eec28f2c4a2774300803b0ae23f8c056897a923f1f9c03d807d1f422bdc557891f0cea53ac54e926f0e6a18a494b857f151d247e7d085a3191e197c3438aaf0ece247c98f95a314fe0d6c20d96a113593e86b128fa115de568cc43860106b6287cba589b49f4348bc2b892bf0c7e1e2a55dc6010be62b8231ec7670c7929d633a86910d811e5e1b182050f2e5352502c2cf2d351d863f386a500ee00ec01f804100fa0ad43b08abb140a08147d09129263e133453a842f22551d863f392ef15a6285c1028761263e29fa3b0c03f00761d847d04a1394260ad44c0555183464332aa7c03f00825c342e6865d2d2d552638f91deaa8301e403d953baa6a0cfc89d5537807a00ec01f905304f63deaa9ac03d007e0b7c1709052a27700f401f913b05ca418aa92c03f00825b92a86c5ef248553fe24c91b8885b0dac33685a3040a53fc8e491d311ae1fe4216889ca9ff21ec46a91d2885b10b414252ed8ade4bb2a61c7010e12285a2e5c6730b952cc601e803f06b61dec59845cb807e01042e54ac98082270c7988ac8a9630b2c4b9543d8e3e4e32a1ac9b10fce2682a02c03f008219ec2e753fd8cea60629d0d1d325964722982c0ad1f594bbe2b892ee9d93011476452d3b03e22ba901c7310c1a1d5a4d4c19f033a3dea4d1c9a91e62268a8c7c36d11e10ba619182cb05d1451e31684cd1fb700ec0208fe7235a10bc8dd47e9840a5a323c4c78923911d86056891e8d6717dc564428f87061d8490186b315064c1457b931f007e475456e870300f601f43168aef15ee2bf4975803d007e41e48a394bb11aa21f43f4828e8d670e0c9018aef00f61d8403e92d30fce18b457b92eb0d660b7457b807900f628d419f8323231d1ace03d876100fa480c96987e70c5a4c141c18af715ba1c0c577866308564bac03b803b143e0a3c4648ad911125e74c438ac5099a12647ed89b504ee1aca982c3830ec24c1457b52d3a5a60e0c9018aef0ec22bdc57e870125d64ccc46a887d051e4c163938a34851f287c38f803d00821d043a18535063a140c37d828ea5a70e0c9018aef0ec22bdc57e870125d64ccc46a887d25a54bae03c8077007e010403d807d0bde1804b319292a5a70e0c3b08af72ce628d2901c38324061c7c38b8a1f25a62bf2901c3830ec200ec020920315064fcc54a8ab325d615bc2bd8ac4a5d701e401e804100fa13fc28292ed2985480e1c189b50ec22bdc03c807b25d62bf451a97f7143e0cfc1919202a5d70e0c9568add156626d4335876115ee1c0c1bd8a6d06ca36d413288cf10da132445f8924a5a70e0c3b08af7255a2b7438189b5146a0b2c19193a0a55b00fc020871b253319cc2e750b3a532117a3b0c3831566010401e958715421d842bc8ac492e7168c95647618706010401e9587154213444b9871125de1d842b785710df624945418afd0cda42cc43a88d926f2287cb92835b27fd42ce1c1978b070e29b24b9c38312e5411603c803d008201f436f92d29f3341147cc81a321654b4e37687370ad2140a962c6fb0a094afe01e8041254b1b7c3768504a5470da40c09546a533107c265527d893245e2819c0ad03023e427b7cf6f2082067c819524d94aa1f9c53352278cce19bc4d052138e025432157c66f055d480e01d803f0fce2b7449282051f4702b47d14ff38a7e0d74969483f815a24923f4c2e30e851f9e38a97ce841303ac13b82090fd21f9c41f87a92e02003c0594f5988065eda7a7c0d90052009c04f80a124265bbc1f34f4b81f6101423c958907cd3d1e01980432aa13cfe04080852a8202e279ecf89271e0faa79ac0e72c113cae0ab95489e3f4a940e84f1789ca13d437e4f138a3204f2787c5192b393c1e226857680c705c40f4406180c2018c7834f0b894a503a783cf0702793c261d383d48fdf1fbc09d4f078f8e211c1ea4f05a9161ee43ee81d49e0303a477ed48b280a3bc277dc3f524f1180e07c86029df3067c9624ef78f32342c778c19f2bc93bb638597469dcf0ff425092990a813b8e08895569dc3097490b4809812608e413c828d10113b5e0aa943c9dab023c4034ecb8c9219442424ec982aa))))) (q (q (q (ReplayFast.packedGroup 6 0x5c01f80410ef601e438e89a106ca28a4bdc882d2516222446d843b15a601b45668687056a08ba21dd599033501e63f3819b002e1c7c03c89a1280a261c4c9843b135a172c359c36711e1172ebdc9285238110ee00b8987059e00fc020871f0b9a17bc97a819b0eca0a3c598860910fd01e63bd87e703360d9403c843b0d0e0ad4969822f802e3c4437783350e3e08bc357443b83360d943f386b308765ee203cc19b06ca1f9c147801b00f608ac41f88af00f21accbdc928b11b61dd438085cb15a51ace5148673145901e600b871f00f201dc03d807d0d4a1a1c15a86af2a9e17bc9498ad32d821aca41fc19b23a21e44bdc87750e0228ba3f3c017051e00fc02089d90e3a19744bd8a8b03360d9414789c1059e5d640cd83650ef11dee0cd8017007e010432e871d244d172e01f8041002e1c7c2e685ef0e3a19cc0cd86cf0e024b54647882d0c124a2451689f915c10b963fc88d70ef1066e0cd8afd070a066c4b6406d833601b200bc5cb070a0a3c49682e50fce0b2c2e5837f070a005c0cd896d05ca198449f87090ef51f9e2e5837f002e0b940cd828f146227044048a20802f005c2e5838512c11dee1b097708ec3196422d45cb85ca005c57785cb152a1d8446a887d03362bf4384803d00822acc2bf8aa12b0e28d457b83230e4e4bac3a14761802e2bbc0cd8afd05ca1c24c4889248b97005c2e58aef05ca1dec3b08ac5136a066c57e8661051e279c34391d32cf2235c56e88890d621abc24c85ef2a4a2a0a3bdc28f13ce0ad44da47618336172c57e828f13ce0b9403c80770076010403d807d0ec22a0c252841f08b626d433d836b04c6474cb3b92928ec3005c2e5828f00ee00ec03d82c7136a5cc449245cb8ec21dec3f382e50336172c8798af28b9743cc33085ca8ef70dfc1c2819b12da1f9c1c282e5051e24b4330883f06461c1446093f10ef6296241fc28f13824fc451048098cc24fc23f3c385002e25823bdc7351f111d8614783851259172e9f8837f14c50b9650f838512650826268856c8033535410284c91199005e172819b00da19dc02089c30032005c147807900ee006c03d807d04563cc41bc837f13ce2bf44da92931506082457442e5803201e403d82e5067e0dfc956807900ee00ec01f807b00fa2bdc51a89b5124a4a4c2e58323040a3e8c541462da972473a2e5cab30076010497693f3158a15ec54a442d851e279c2f785f32d82276a172c01703360de200cc981143e00640cd8a1b298627ac14789bd002e0d6c337826305ca0dfc4f842e583365a2c50d4019943e27ac0cd8a1b0082270c1bf8a0b13e21c1cbb38980802f066c02080171386006450f8a1b1302282c1bf870713d65d9c4f84019833600641728afd13620dfc1ae8a6685cb2cc41b5898d06fe26d200cc19b00da19dc02089c3051e006c03d822b1e62006451889c1130e28a45128a2b04131d94131868b0859006603d828f003608ac7988041138600fc0cd801913c226c456b8ae3044247d200cc2cb00f60a3c00d822b1e6201044e1803f0d4a1d9400c89b512f6268c4d0837f044221fc88f85b522a9006603d828f003608ac02089c300f201dc01d803f00fa00649498ac913b20dfc1108a551f62447c13b8900803300fc9714017807e066c14780790032006c03d801715ee285c4d68af306d608ac19f8a2f255a2b4c1028209211d005e03c807b002e0cfc4f589810336286c50f807900ee01ec03e988d00f60a3c00d822b00f200648c29159062e4284104c3850291005e03d807904120cfc00c8017070a064c17285cb064624da2e5c03d00763f0483090cf034623aa172c19b05ca24844d842e586d6463a104c9b503362bf41b5828f13ce01e403b801b007e01ec03e822b146a0cfc1919135229e081411092930b962ba20cdc8fb007a00fc104877b00ee23ec104950f051e01ec163819b137a2604509899884130b943b082092a6e20fc3f38771007a01ec03e97f70c5a26b4a1a8917157641e23b0c209107e23dc3f3807700f601f417297f729a618b42668917070a259c3b08abb0d662b323b0c03b1fce3f6c0d7890885cb066c41f837f13e2285c3f38a0b041223ec38b931f0f0627dc4ee979a8413066c47d87e7007a00fc020807b00fa44fc8c882090612282c2da91a52f3218b2104c8fb0082464401d8fcf007e44fc47b87e7051e01dc00d807b00fa0b94bfb94d30c5a08ac16384cd234a45648b5919b085e0822172c07900f60cfa0cdc8fb00f200fc03d82dd03360b943b0913f05c60cfc8c2476183360b74aa042e583360b7447d8079007a01eca9d906c833723ec03b803d0e1a472c33e88f5139a0e5c0cd97852a6e23c20cdc8fb0e1a472c320883f0e5e1dac00d837f00320b7416d86fd0f0a19f447b838511ea27341cb84e1002e066c03b807d2a1e133403d828f045603541638761007e0b9487888090b16450a47ac2dd11f600f447a906c8ec301dc47d950f051e01ec163873d11ee274c56087611339202601d803f1f5242ec7fd9121225a06bc40448f5907e23dc03c8077070a07a441f837f0032005c47d8385033600ec7ca88f4939b54d489d499991f600ec01f827ba2d63efc13d913291f70ddc47d4957835206747c24917851e006c03d822b2d81240613398828d672aec35948fd8e164fa247dc35b107e0dfc47e870d0e5e) (ReplayFast.packedGroup 6 0x2a0c2de89fd14925894166891b155516f601b803923ce21ec78885bd0fa627ba541c5b32c4a23e252cd33b120e29c44c895a3006a0ddc1b989f5150628ea445c037006a25fc4cf898b0e160b344458f10923717c452c48f9806a246c48188f9122a17c41668a589f473c4450885bb806e00e42f885ba9f4312642194f11806e00e438585bc8fa71b3c3668033006a06040da94450fa52b9e33392f725963c424adc95b070a2b9a79ac33d0ebd3cae01980390cda500a788c03700721c1c2de42e585ca0a12786c317282d005e00b923e948f005c5234f09802e580a77bc01730551b2600b86c89de3005cc104eed802e5e7a75ec0172fe93ade00b93e29d2b005cbd04df7802e5dea6dac01723e536b600b92ae99a3005cb1a45c5802e171265bc0172cc12f0600b91e89663005ca8e4afd802e4e6257bc017272d2bce00b942a95df005c9ad4ae9802e4c3a571c01726152b8600b91f095bb005c65b4ad7802e3342452c0171149141e00b850695a7005c92e4acd802e4942564c01724bd2b1600b92089583005c9004031802e00c2045c01701152aee3b7819495673ef48bb842f22dd2abe38f8393072e2acc0de811503260e5c1cc8393037a2aba103c3ef040d2adec3d875e955f009c55b8abb155e1d7a55dc4f32956270cc3d86c6956f0c2c16881949567476418486ef05a61d64557c61530f52aa67e78277227d2a860528428953b1db4b9646f78dee1bb437986e52ebd2a5600b841125192a3e0ac813a943f1a1c50f404187fa01022e3c5c7289124de0bc89368ef7058c3bd4a8b82223caa541c70b25451e5e132879694ff012475e4a798df65a7a103c037040d29ce32f96cc94db160c7864a678e0653c2531c7672b912976385976494b319ac776426d8ede09b252ac0431e69292e1328ff2946f05ac51b4a418cde36d21d6c64d075928f63849890946b107cc384a318e0260da4f3c35d13cd2636087898c945f0fbc78441978e3e065a516c0e32afd28ae070981c94531c7c9d54a258e3e4e7a185c71f06150c4638f8310861b1c7c18649a189ae2682510c7692d75287e33294e894371d949e14a178c9a5d8a509c6832475282e38f950293ff1ce4a8449f78eca5bda4f8c70b259d27ae381975693cf1c2caa349e18e1259ba4efc70329892776209964e93b700e49bb49d98dca53724e9c6632dc1273600b841504b633424e3d5b10b125ba24e0c1b927a126f60aa810d0a322494ab040418b0a01024dac36f06d62d3a4d8c367264d26b639c96f09347135c2a688fa93430144026854d0e6614ba4cec16502c61d124cccab70af62a621e9cbcb17820f4c5e14993894a4cdc240965f28d9171e00b869523f21cc4ad792110e3e171a4c6c1a52af50c3e38f830e930f024c07187b70f721eb43e687dd286206242bd81d29303117c22e840b01f6132a4bdc611215d25b604a95ec92cf005c8f540d7a60e036c06b84cb098a027c34a963692c331f42bd8c70927f005cac24937a4c615a2499c0331ded24b60af81a90ca6486a492c7b3108e031c00783d49243057c171832a87770e9c1f783ba922f05cc9bd4909806603843c747f584c60ad445187f50505241626b87331b5923f63b782d12a2d137604180810c5508a600b86a10e720f8c2f691e3310208a492e84dd028e14ca47dc7110a0123de0748ef091eb00d40198f6691e31c9429b94fa91d708e41fe816701e60152466c4db032523063998711307109fe3328263056a09fa43fc2cb064623f241fd06d03523f3a3f3c029005a06623bdc19f24351d1e07d94568d6703940758f608b9702740cc443b838e4d8a216c0372811006e0cf801a86eb056c09e428f8932123c6fb419b8e1a17bc2f887570e62309a0cbc37523bd01ee417928b10ea236c2b686310ef101de00b808b032e096c3ac406d8ce61854b2d404182c214442a092bd115100fe00b804d259100f60d1959480771c7c1ca8309061a094c0fa8212803700cc07495c6802f005c00d82c930e61c7c1c797248037066c01d87070cce0a3c01e801b1382099cbb4801b007a066c1b28986803700f40cd803f06ca006a01fc01b007a1acc0cd401b807a00ec0cd92f7119e132402088d510fa00fc18e807b051e006c11587072f721c9c2168742808301b414789df2f7228ba01ec03d03364e7401d403d802e4bd4510806d14c61c9c14789c714da00fc18e807b003608ac0cd803b0e0e168c3b2871f007a010446b88d5251221f445e9685099e309cb6085ef0e8e14d4281403f802e01b40cd803b0e0e199c97a828f007a00fc184835b00ee29b44e38a2114c61dd446b92892d0a08be9c78c2680ef005c01f803d06120d6c0cd803b151601da03cd86b2f7101b60368a8b00f101f64fc92a12f7101e601f8017007a0cd4184835b1e220b24036819b007601de38386672ed101b603d828f0036005c115819b00761c1c33392f50e3e00f401f8a6d138e288439783350eb20c242f7835b00da29747988c272a4227e2036d2f514da00ec2d9807b00fa1a949c7862680774bd400b871f051e01dc01d801b007e010403d806d138e295438e94050b9a19cc1158a21147a26341638a5d056a01e45318609120a309c05682211f5d01e697a828f00da271c020801714aa263401f871d0ce6297415a86870e3e17342f7819b0e02490a036c7e70336)) (q (ReplayFast.packedGroup 6 0x1e0c5ae841b1bc602b430084990a7e539421b499186fe345c4c898851a1126461bf8cc906fe34341b9898b1a2a197c300968111922224a7b8ceb09321ab43438bd3070e32a24c5c3732f31223e1be8bd290df19943b382630d0e0ad435888af10de5e348e148178c0214fc447881710fe37524c2c60114b925fe13188b68cfb19f47e79665233525e64b392cc92d74a7428c85d892cb021c9d6495f84ae0974187495b859a25ca4aad7a30a0124c62bc8e88923b0c04029491586160b4c115490f821a55ea485c03301d649e2483c0ed2be11fbe08881888fdb16ac38786fc801b08e43f687b1018a002c00687ee92070384b748a2a91ff094c18548f98e621824387875891df101423c963a86970b3c0c0834a91d306049d14897a3da1c343b583350e264bfc27084ef11d21bf2309c7310c26225a474c30905a661ea472d50f0cea239236dc6db06892396398860d25be0e6c97f48e3830226c2470c41b245a4cca445c76b0d1e19d432d48818cea1b12427c58722f5207e15a8a4a8ff712cca3b47f7a3b657723ebc7170a051f5623f8413295d10ce05688510ff24fec21947d3815a19c47378e631cbe380424c8181059a0994b7683490992212a2b3c1df03b6022a21accf904ca53cc9178e2b1cc6397c1e1c671015a0604c02834885e319c43fc8851015a4792173c2b521f50b961e18133006109b609b818b8056084202fc3171515017633d876f0cb609c41e08030800700cc01b8039006a41447b48451209d00064ad828105ce0d6c172837100020dfc57d4001806e00d457380010cde23bc4bf8709130a0b2cb844001868209b421a8567006e00d43e9870900021dd446a881111fe0b2c17740018e12000c000805d00be00cc01b8039006a4de446b88d511b2214440887d905de0bc40da82cb065a207c3e6818b2806239453d8ef715011f4e4718a111dee28722b3c37f0ace2bb221ac033006e00d44cf8a0923a61c2446b88d50ff2204414282ef04c60b2c4eb8387181d09b601b86a50ef2235c3fc84350fa609b44cf827f13ae0e1c4aa47d38ef2235c3fc8037132209fc1bd89ca84db1f4c33d826d0bde4cc23e9c0371406266c8e988d70ff209fc1bd89d084db1a0c75a80370ef2235c46c87f911121f64be386ad0fa623bc485827f083e09b4a7a47d3806600d42c481b685cb0b944ad45bb806600d491a42e585ce0d6c48e82e5131623842d2803700722bac4cf89b307061cbc77b8979134e19843bc8f8911ae2654531899685cb0b941328263138a0e0c53542e58cde00cc01b82e48acf534456d4435806600dc01c866d0ef2235c42887f9087218ec142899b1102269a173c35b006600dc01a837706e653cc17393fd30324dd432e888b11f210d413282850fee1fec43d87d910a606d40c085bb0ace29c22ddc0391406472455c45679102159a21aca3b149e296c21a8a5285cf1c343b5835b00723ad401b80350efe16ec5248a3b120627bc4c58a4f23ce20442bc8a450e66135c96686fd063a0b2417345bb806600e401a87d30b7627f44fa897f030219c40da87d728051f4e01980370072243c48388ef083619c4132828524a610e22ddc2cd006600dc01a87d30b76265a3e9c033006e00e401a87d30faa479c0da818114e11f4e13282cd006600dc01c803510f620448e482ef05ce1f4c18e8aa514e22a9c96691cf15361fec429857d110210cc544884f0acd10d621a94e5110300cc01c8fa0909f122c30a8880902b1ccc2a99302901f1c442ae87f38e5e1d6a36ec101098d16f604b81908b7706043e996e28acf00cc01c8a7b155619c4a0144358cbe16ea140c95b0b7a0a0448e42ed83c6539c52c859e8503259448a895b00720a0421a81e3070a2b6c474870f05da18742b38a9f0aa61ccc9f0875b143a28542cf833d152628cc6da82cb15021fcc40a89d28acf0e142b386dd1525159e1c2870f05da19842f78a330ace213c44a89f90702279236ec57f15610bb61c285a514661cac56f8a9f05da15743af42ed870a1d9401b8035063a0cd450e870905960bb440786dd09a22ac221ac43527ce25c221ac28112aa10d44b847f3806e00d418e8335143a1c241764567a4ce2ac44b58a80886b256c38785ef0cc215741bf872f07064f4c3ad831d0ace24d421a89308acf00d44df89bb138a1c241658361063110d616593ca8503256c2d28281070a4f9c4aa861512bd0a063b28033006e00e456d88e915da185433989ab14ae159c4d98a9313ca2a04337826308325cf43f9884b05025a3c21a4a598956259a50ac70f0aa61ccc3ab875b0c36187419e8a5900a228545604a598e66154cb2b924529ce00fa2b3c70f0c2a5df4b3585070ace3cd250acaef26bd26ae30a82a092cb25941c28af492d700cc01c9402922b256c2de8915123b2bec1c2896a92370cf419d8aef1b6a168248ac03700722baa2dec033006e00e448a932b15a216f453e857328be492450a835b06e626ac8e48a610cd6223c13298da8b7b2454556932b15a219a4ad19885310e0d6c48e85bd1355245648d891526562a9a48ac91b14b216942b89625245e568cc4293750cba0d6c529899f1596245413286830c7929de13288be94b34cec9958a7692374cec48d86690cd6264248dc0330072296448d89972806213c43d9625310e3e8a48dca59006a568c1ad837706e6) (q (ReplayFast.packedGroup 6 0x272ea8797f7071e26dc6579625259a32d42be8cb08cd3543c4cd82b30bde23942ec838f136e1b54ba089d11126589496689cb105a279433489f513de0e0c18f49f599de33c42bc8cec93df10644f78cfd0af634124f7c76911725b6c1338ca293cb336c67188b919b9277e13396da93a347444e5d50f06b61b54455899b0bde0accba0838f136e589496689cb165e2cac2be8b289397586465283811789266e4cd83912a1d266ea8793fd071e4bfc399899b136e1b1c2c7831fa56a0c7a4dbd7f70cea543c34989b728864a524dbc6752a1e1a4c4db83910d8126de9fe89b70966163c4e585632fee291c50392cd140215e44fd49cb8bde0acc36a97410ac6291c4958385137126de33a950f0d265f7243cc3052b9a0662190c1cd0702036218fca6d1cf50acea8797f727fa272c30a934110f21b5418f82b313360c84b129301256921e630a86932bb60e6c275875e8bb315d49fe43218c2a4d041d9806d03fe4ff4a87835b064235aca6a882d05e215d46e2432184ca18549a083b300da07fca87835b059e0d0c41682f1263e38ba18fc6d52a1e0d6cbfb83210bb232cc662831f1155176636a832104ce0acc4e586151336543c1ad8181068e0c7c664432193960acc33a861514ae1b54bfb8c9b193a3294b0c831f8daa272c30a899b0cea295c18f826719510c7e41692892456272c30a899b0cea295c36a873d2a1e2394000835b2fee1a9465f8d11136e32a4395868b0442075c48089f90526176418f832101ca0fd494142b3939618544cd8b370cea272c30a8a572a1e1b54590835b2fee0acc1a194d5059e2cf2159c9cb0c2a266c33a8a570daa1cf4a8788e500020d6cbfb86a5105a4a245ae8bab124e2cec5a7872b0d1608840eb8901056627e42ec831f06420fd443c49cb8daa5fdc472888f13a22e9c5d18b490706266ca6a8b5b13962ce24e8d66d111e1b544e888e9105e1f6441688512a1e0d6c9fe867513be48bc74749df93ae15d471e49d7815a19c4c0149d1911e1b54bfb88e51d0239f46cf8383133653546e98d4f139717bcbad49c584ca19c431e46d58daa18544cd950f06e6271236ad50f06e61b544cd89c5ac4a2304709899f933e38324cdd50f072229d236ad50f06e65fdc4cd86d5070622324ddcd75059636f2446cdc1059635fa36ac99b2a1e0dccbfb86d519560b2c66046d593361b542f7950f06e6239461385a52fee22341658d1d1af21a2c4fc8263263e19ac44991c31aea106c6b9488daa1e0dcc4728c272fee19d46b38b511a5a4c7c3458dbd1b76106c446499b8bde543c1b988e5184e0d6cbfb870d137627144cd875b063a272c4e893cb1ace27c46df49d19a3a27c469b49cb99824f2c64f499baa1e0dcc1ad97f70e5e266a4e2c3832a1e0dcc1ad97f7133758944cd49bf854e4c1c32d49bbaa1e0dcc3a4835b2fee5894937899b99b235fc709899b1c1926ce706857b1bf5269e0c08dd4911b19c405685ef0c2a36fc29f9687111a34b44299270933f15e4700499b8bde185470a89f1063a15e49668e00932f1ce42d693f905a654ba4cac4b9268d264675a9632930b076c0ef8a46911f223c686497f85a6084a451c1e703ca228c52385650b2a1b22451c1e703ca2cc452384bf2a3d223e1c28bc8910b3ad437e487b9d1e17bc42ac21b31cd204e10d8e1306ba099434185a50cca2e8431e8e7a8a171c9444a887d27da175428587408e070da466c421b84365fdc1bd870306fe0dcc6ea8de31a66568ca7b8ddb1b92204c43d8de506fa533cb3a885490f7198c20d86870ece15e46e788fd1bc216942fb86ad115e470c1318cc884371c0c10d837f1ae121be10983312fa51c0ec428702902f06ac7cf470386fa1c0a3d0c68b2e451c0e40b887b06fe0dcc8f6888506f60b44bfb93ef281619740bf980f192e1c9c38187a11cf6340c7438e811aa22e6405684990c020ad47ee8fe72cd23efa381ce3d1c82350c67586010e0622c417347a18ece0b4420d886f1d263a3c6ac8d090c02168c34382630e061e82437c41b19262f4c5f5849910dd221610d837f180121ee10d837f06e61cf4b119675180221561b991ed05a20cd48ec84ef156e0c2a3a1c57918c51c0e381887b10fa16e43a181ff063a0c2a40bc37329ed086e1b991ed0435204e6f18dc90932376a3fecd15317e33aa3a2c3230e4e1d1210dc37f04360df4638421b8ffa0dcc409870d2646543c1bf8767043633246f18dc908360dec69986872d0e2d7210dc37f111e204c1b987670ffa1c2c2d1870d2396197431f93232a1e0dfc102837b06fa324c40b8b7729ea106c13186872afa495c8e18bab110a086a40bcc4106d21d9c20d80ad143e2faa10dc53f10021cc49e3821b11451ff61b988130e1a4c8c1bf8e3d2a1e3a746868e8123961974ad18e8f174e126405696ed10aa1ff4bba898490270dfc1b9899110263a047448b9906d2205cbcc8e8690272644409837f06e62e9c1b4871712fe1e0c74e497f86fe0dccad194f71d1e38f424c897f130b0dec6ad4813932a1d9c4c8837f06e6168cad194f70e2e1e0c4098e431766323c20d8369015a287c1bd8d6290270b2c19188131d2626145d048138e4e0c8c10282cb13be39045d8857906d22974737887f0bde17cc4098ea510a24fdc8f08e56932b0dfc6ee899106fe0dcc33598851bca376ca7b87171b92) (ReplayFast.packedGroup 6 0x6450f8a01083623a4334870d2396197431f91ed05660b341ae826529aa20b441788510ff21f6450180ad03024e4c8e7981713ae0a0c21b8eef0b7655740da815d040203cc23486a7159e1d8a501d335174d006650f876711d2280438691cb0cba280c16694d50f2e006441587210e5e1ccc4b984d11715280e5018a4996de0e145844a03943e23a433488970566066c50183851851066e1b4820523da066c8d294e3227d066e38691cb0c7e47b499187850bde066c2f884ef184e29ec39892110bd1287e38691cb0c7e287c99a8cd8943f1c348e5863f0566287c99a8d14943f47b444785a31402225c38691cb0cba287c5308a49166e18f41338ca907022f4a530c6870d061a146548d1119e61dacad18d090af233e41c09360943f1c348e5863f266923a644b88e9197e0e145dc48e98436225c47482b30e1a4c8c6d1838314c22d12474ca010cd2225c38691cb0cba47b415995a304362a0c50f88e915172d3c1c28b0491d3126420d80ad086e212c26488e91afe0e145f64a1f88361d9c6d28dab168e35dc2d18383015a0d8c50f8d20950735ec5a5979b0302436a53dc369040a413485c9529033a507c8774a3b8432538c19d875e9403568c44b870d239618fc99185d9266a363a334d5a30436280433488970a9a06541c2899a943b0e140ca4a018e1a472c31f9335147619a43c293232996225c322864123da1dac54595a314022a0c2a684e1256a28741be81c90fce1224ade812314f61bf2545c70d2646568c2ec4a8399f639d45c68797040a380cc3c8fa483eb07d410b4a7b86fa279252dc2cd00330d7400c4a3b84361c343c28669112e472c32286410c7e1dac0ca87e70ac21534270933514da072424495bd1467048c37e89e5a7120662466c5ef118119a652d870d239628cc5418a8b0cd11f4e39983e307ba4d9a334c70d112e296c9028a33119a122c33491cb0c7e4cd418e870d2646225c8e5865d23da0acc10d8a3b166e342465f8ceb1a06586420d8579105a33e442894d92b0d19a638691cb14662a0c31f933523da225c52d9205063a4c8c32282b31516233421d89e5153612247ac85030dda1d5c50e837d1476266c43d8a7b06ba19a42ec85790fa62e9a54dc0fb03924dc41bd8194919b1c348e586450c7e47b4991847f090a3d6404e8503119a0df4adc4a8b867a0cec54483970b3d2a2625884ab01152a0e322863f009601442444a7d9eb2241253dce810cd238324f2c7330a5627943ab83e326b128cead18a3294e335447438e2f1a0628146ea4a619aea32cc6c18d6b1a3e28146d04a3394c21c348e5863f266a071c5194a618e1a472c31f933514b60cf4320876b303628ca334c35d0cd129766ab848f1a89296e159870d0eb61cc43af8a5b112e47b42f292072c56103c2814a5b856647b43af870d0eb61cc497c83a3037a287252cc37d0331281e24c848d16fd225e19a870d0f0a472c32088970dde0c34277875f0e6247b4159816d04ae189c209987b259a00bcaf7872f310e191431f8a0694af2e745b9848f16f5294e6e88b591bae331c527c5a31389292e2478cf094935fa459b4a45810602241634a3b9c3635fc70a8cd9111a2dbc0cd8a5c94670c7c11bc733046d287610d819494230a3c6fc8e0e851f0a3c6f584951bd1282686690e30d5643a2503c47f063d27161b189c49407086c70d47438e8631c2500c6450c7e155cc49831e93cb1ccc4f249f58b12161c8db49e5ae3a1d5a4e8c5892149272e01c803700663e9a3c9c5ab0e9d139e39885ad0ed64dd4304938709ce4d022ecc5d90f26086c4f2873113963e246f949cb85ba1a644e587310e1a0b341ae94d5099227447c48e3c93cb176416e89f5059a27924fac21b056637cc6f78c27070634d415a826313de36ec5098dec93cb1e4c15989e521e639024f2c5d913ca1e4c879866513f638ac39989f493fb17c4ba049fb8af238ba4fac18d29aa13241ae82dd0e1a4d4c71e91ed071e1d3e9ba86790e1a1dac3a749ef8e5e1c343b585ab0cf247b49ba838f0e9f1d6c97f84e109d61d3cb7f81f50b9d279610d87930bb20acc71a8deb1c6e1994166835d29aa0e0c2648d3f13ca0ad471989011b8d279616e870d0e621a649a989cb1c612746335935293971cc44e847938f2638dc1c28c368f270acc2ec870d13960b341ae826529aa20b426487f90f2638943328e2707061cbc69d9353056a09fc71081ff1052182471198831b851e4e2ec89cb05661e4c2bd8e2c8f271e4c2bd8e2e8f27125434283830f2615ec69e49d18c125fea3c9c66529aa20b444487929397086c6f989b7870a306a2eccce10bb2336c2bd8cde8bb343cc67542b3ac4a1764a87870d05660e3c3ad872f0e665fdc4cdcdab11cb36742bc8da28567543c1598855871e4b3236ac57b19e50acea87838f0bb21c343af875b0bde1cbca87835b0daa0acc2ec86692c4a340c42a87898af233e2334c2cd2e8253542f7882d10561d7c56c8811063a1e222ecd50f13361d2415997f711ca4ff41c789b70daa1da41ad870d0ed619a44e582650bb2589496684e113ca27444168343059222124f2cd951b2615e46c849d78fb2275a4e8c66b08325b6c5438db1070634922ecc2b3139619ac36a8265136e17643b497f711ca36046c489d1105a5b6c20e8d8293a35fdc2ec950f0daa0d6c1a182cf1ad1)))) (q (q (ReplayFast.packedGroup 6 0x35a6a19942f2009359e2fb8e8c9abf03a40718f5e9ab710542b442158cc21c0410a4d57881e0ea47ac860907cd353e85984cc9a931c7c4af91fb0c5534fe18b958e94bb1a94a958a5d1a7d35160728ff69a7b1124ad9440380a2100c0454d3b8222556269bc51f27f134d60ae81d09a1f18042f88d0e816b09dc05a4d2d80863fb2692c0e501d63d721d7c3af0a0934861c580d89a3f031c3d68d5e9a3b41e467790aa9a1b0574bff98a699fb012477d4cfb82021332678c6773025330638791dc8a6714cc6604cef8ad21424676c8a9282a513a670c4070a42336e0b785688a6714cc3b686550c96160c3a1831f03861212299cf4d0ed6160c2998f570aee10ac28485851ea214842758f491e8a1194ace4a558de61ba420a84090a5114ce2c18f4d1eae1bcc374852d09d6336c66e81e90a663c2411a84ef0a12070c7748edf1e8a3b3c454815514aa1f1a66ec6550c861dac2bb84eb2775336e37986e902d605e42964cc19e9a16247814caf87ee4a7a652c2fb1e2d119e2339601294228ba651c0ed0f1e1e743d687a92bba12340584c9f838e4f4264ec1c127a1326e38f82fd0df92f265e49163047e44da5e4c241048a44ba5d1cba31792091c11c915097932e8c8a4823d22c92e8e11d8249048a452a5c6d1530472459a5bfc1d1255203125b9c2492df92d8638a86792d524d025adcb1b015a2f3a459cb39035a22ca5a5c37d2ce92d263009740967b06940d38f6696733e547b7400d851a00324dec46f13792cc60e1941896570fc423289bc942311bc5084b29a3723f9421791aa9643401c233917495f711ac232901695530904122913284f709ec98d8aa895eb55447df4aed866a60c2575c3bf00612b6e1688b6f070a0b445844ad1844228c2567c57916c12b2e2bc8b9895731bbc373938c956f188c20492232d392ac6566845a955b15e45ab4aab86ca099433792b906852a9e2a9859e954b05dc082893e953f1c7cb934a7189ae152c2814a53822a504200bc04b002d284607089bc87af0e9c41a883b28ce0f5a501c159021a0b8409749ef881651ea0f9c1f3042127661fe8ee293a31b9c37d84fc91f7170cb1e95b290ab1124b3247938202102caf4470d82ca4a9a1e5c3cb0d4f10ac78046818b8648420a5c11b0295139e0869544886b304c1918c8e87a70214a0643ab8dfa1a9c32d42db8afe37ea159c02705b5066e0568faa803300641bb931f03364cac2b8855d09ce0eac4ec875f11f60e749aa85a1005a2eb20cdc01914e21cbc0cd838f25fd066e00c8377263e29c4397819b0f26538c386875b25ba4dbc2f789d107060dcc21a885506b60acc3b5938f266a43cc79e839107266304313863f0d02192405f80db04a26064adf84e10dfa0b24261819507a624b45088345105a4a2463a89ef0e5627e42ea85191a9127be5298dc6925b438c2c490b687a7280ca3f83d3125a46221e9c589222262941e9492d93de41cc8a1892d1fb927be7fb90f5051a43f24e8ca710e5e00641b98435032a4c7c42a837705661c3439e876b266a43cc1c8838f072627bc32484c325fe4dbc96e875b29c652ccadf83ab1e7a426454f89d114052a7e552942d153e41f24e8c9d121192a960af816320492a7e120907f20f64204811908301de0b8c02483ef24492a6e0c08c2894e3215421a8742902717d461747978112133221ad31f070a0e0421a8a7100320ddc1b988131d1e36ac7098ba10f2e342245bc263093222da538d31f10aa00641bb837306b60acc21a87891336267ca6a882d105e214454d8a7117312a6e2bc89d717152a0e01581369497616474348e9829a225e75a94a6911b58ac281487b9d6a56fa3eacd090f131e2468145e58bca22341678d708bcb0b3444644e78e1a15c42ae94e087574c7c00c837706e60acc386876b09ce536c4ec802d0faa0eac2b8855d3062140439885e5026d1f563a588968e9f126452545d991d2353221ac01906ee17621d5d31f09ce276400c837706e61c343b583ab0e5e225a1d5c019263e139c20783ab1eb20ddc42a82b30e860c7c8f187d50c7e1a6421a887b1335139e75a885500320ddc33c84e726560e3c3a78a830e5e1d0c1c0843590aa00641bb837306b60acc4cd899f086a2cec5ae8bab166e2ec415a8900886b4c7c42a801906b60acc1668a710af210d2541ceb500320ddc3a7872f102528462618deb14222d9466780ad1f15204e98f932b1c6e139c00c8377056636ac6848e9110263a4a53dc1db02f9298607c808a94b7418c825903b1ef6415c815819f00bd279609189e4944302b45e14a1f8e5e1d0a501cb132ede308a3a1c74318f92806881918b0b1646224fec5c329c517662ec8d8e91d315e46a8485590aa006244bd4db0ec73ad496b4483883e1a6424146a783f609cc16dc02505b50a0e439887710a21fe4945843705061a9c5104669809e094404545bb8b1241ca234c3811a7108061c08d5083370e3c00cc70d23da472c1598a0111d2006410095a3033639d473f8499171e0da4056867c833708044748019140219a444b870d2396191c8f693230f0a0acc23487970b76066c70345bba9360d6410b86ef05b229ec27794de88d3080447480190e1a472c32e82b3172611a44fe8a5b0e622e42234c21b16c5080600c870d239618fc99a8d028033086c8f68019040238541c28c248403) (q (ReplayFast.packedGroup 6 0x42cc846800d21ed0d4604b8351032142fea39946ca177445485ccfdd035241ca71ad11b1fca46e471a9076a16b1c441cb8758a167440c846831721ed42be9988a66a1334cc480e4a5d882a18ac12b960e87cb0f947ce8ff51e4608c401a8d8f14b940fe35591a887972dc47f3911d20f20f2c874503d83ee08aa5ffc19d0356436a5dccbff17720d945f6495792ae40f27d5d03f22fd3e8e7ce8a091f4606747d5508f95522e32657ccaf229938967129078a1171a0c3438be2a10f22b42798458a10309ec5db8bd1177a4fc45dc4f959f2a2c543338b1ca0ff3acc32d844b167941f65828b09163a2024581507b94b63e9c692c0ef1a4941ae13d8b0094b7296c82e92e4a0cb068c0d28fcea0bb296c828c19d209f06a47c8504d9fce41e488e8f0121d14126a398a16a08f055c0b19098a08b42ac84986ab214940fe8a685d322e935a631f97ac8b6b35a42da5039a2f245748c490a5203640ce0728159001940be19a830a9fe744547f990e2a05b0e140f481052045329e8d190e7034e3f9214fc29f194d409e88d91a30342439a812c0bf11653c5eadf82f71e2d408e58594ff162540763a791bea01713d47c950059f7e3f9c3558fdca00313bc7ed4ffb80ea01c42b44ff59fea417a7fbc9650ad13fd683c86ab20e53fce74f90729fdb2c34588857f161d3faea418fda96ff055c7f28b7f203d3f6e8dc917d0d5646fa7ecd85722fd3f3620884cc995f011c6bc8fbf22e2459c82f90cd047632ba0fac10f1e0249f4ac1418b83ea095c0c54fbb84ae4e127d8ce9f21913ebe07c807680bf017c88a4faba0be1aac83c405fa14a438c8ae805f23113ea688a9073033a438a7d3cfa122012cf659e911a9f4b41dc88d819d21cd3e8e5048f9d033a41ca7d0d05f033a43327ced1ff22013e5658a8f951f37180458d4f9785f24e127cacb1b16262c3c9098b1c9f17289477d4f698d3a1db45d188cb01aa19140149893304a3da27b9c41f26793dc67de9169034e432a769c1591da51d863238760814f108c05343ada3aa0eb499e4f6f85a2603a7b5cf6f1ed63f2c0cf90d89ed706847b84ed186120c34a2386a89acf065445943adab5e0eb25d4cd671751255e7688957033e3daa6f7cdef1f163dcc0cf90349f1706740d48f8a9bdf42c47cb81a31bdd3e0e320865108ad3de6320865108bd25fe4bf830c95d72b345758ea692ff25fc1844f77a1c246640d38fd89ceb17141864d739ae639d42478c469da70c5c0064e358352281a6fcc69d312638d2696c0451a59374e169830e8b630fc41ff917287cb4e0c1f2962e8487374c6fc91250486459224eca9f0b61124e249849d188d2cf68919039033e3dda59cc17b067d22ce4598b39167a3e0c8164ed192ae40ba75dcf87035240c275cc24513b5359e7bc8fcd035241aa691c089290120166918d670cc220143bc4eb39da63aec7688eb3033a3ae27c9cf1705f63bea7c7c8dd25493dc60d68f8e9edf44247cd81a721693da634e94af30513d9e58584991625329665295be9ebf048c1a7974e8b571c6c2d584f31eba173a1f2d6c107ca00bc1154f5d82ea0464a258f169ea344647f181ad23413cd658b85f71635367e832819d21a9299e58b8b15161e2c345338b1a9ae3367c6b890469b3f5ae40d681ab1eed35c6b5b8f9a9753442c82481af1f392dc63528ba894af35c46cf4a078d4a295c503849516e12ea6aa98ba89e47101c1f54f11833a3a7a77dc1752699371604b95b88fdb0994aae41f583ea572c3f64d859b0a0a3c82e916305c63712777cbbd06c22f42753c03115920ec274fcd35243e522a74cc16f2bad34a633086652f65348e74f8ea71d3132ee69182b5111e180465d4d239a4618046944ee38e1261f274ec049008e010c8004e8d8112086273ec41524ed35e601a803900663dc22d8c211289a16c2641cd79190534b60248d2c9b3f367c8128159207d39d66b98c369b0b1a946c284952f4d38d61f498289ba737e46e94d7981de35e2641cd7901e603ac7cb4c7f806a00dc0198f68974712042038e208e9f1d3c64185f718fd29765d1927a8e9f1804c2346a98dce4b12147c6a9051e297415a874f19d24fc46564e338c8e616a68fc0931a3d38c624e8497186d38b652283d30ad1389669a87dd0f72513ca4590869a4303d404a8d212875018628c811100c136fe0228dbe9c4718ac31182572e1d388634e8485090210941f44d6981de35a22dac5b51ad1383e07880e3201535c60ae8d709b4b043cac14d45847e091487645b581e6351205ac3fb0b6a369405a4df9848e08fc1228dd722712dfe047921b16fe1f7415a901c9bdf410c27791128193023c019879d01921ea415a80ae9bd7037c2668d789ba7375c6e941f583ea085c2d8c5b10df9375e11a95331745374e1208249226137161709126819324243d680c89b873d641d494129b7f011c0218fea9b77013c126808a9b4b36943d44db1abba50c47c24da590760ef217ac71f0c7e192c17a85ce9acf359c63c4d9f82be05740aa908a9b273c9c79186fc9b2303c48bc4a61809629826c7cd8f23760fd48d84d8f87fe0fc48da4d8981c203b48024d83a00e50fc7df4d8184a6096418447ab8f6e1ef43d687ab2bba123cb064d799af203a40788fba9af33e4c07690fc9abf357c7fa80e11f2535ce24c8495186135c60b18157204d) (ReplayFast.packedGroup 6 0xa5c34f48c7a94a231a690cd2108924a92690cf8f2ae12bee57d80a7271e1a947688d21294a2e8c226902c9a433b4457d8385014e1a94a1d8d211e6a3da69c78f230a6a15d479e4f35814e532c79a80a69e7b16fc8774f35817e1a940538ed11a422bec1df8385271e13747d18fec9da34e3c7b484111da23e3c79e4ed19ed210440538afb077e036c1c2938f070655cc768869d1e693b460538afb077e036c98e86a51ed2029c57d83bf01b61044263938f14ba0e1429a8ed09ed32bec1df938f0d4a16747f54f35b136231e46380ba9da33e948574afba1e6029c39793350c920e143b686a51c4a348457d84ed09c2048c86486fc9a4311345bf4afb8aba43cc0538d21077e16d49c78f23070a0dfc57d8ff3161a12545894afb95f631146238c1d030224b257dcafb1f5138968798d49877e3b42533cb0d0afe2c4250bcfa51fe62bec58643bf87321a94533938f142e2974ae88385077e24da533c0a7072e1cbc07e8179070a60c40f44a17a83e029a4dfc4ed2da516fe57d98a287cb039c07990068797448481c429f81de3a7a06dd47902021672053c0a7053e036c1c286a5271e297498f93310ade24dc7ca40db87060e1414f8a1707ca036c2ce84a52649036e50b971907ca0a7c35280a7271e29749988383070a51e42df80db01aa4dc43c5841f00524a94c4983ca92ab03a405843e5942e0a7c35280a7271e297499883850a6a5c644df83e50d4a029c71643e5942e0a7c35280a7271e297499883850a6a5c644df8009142e5c64692829f07061a94053938f14ba51e469185bf0f161b7c37692a512aa23742b4989b02a605ecc5983e4942f0a7c35280a7271e2974ae883991fb526feb5f8a668b7f1a7450b43058ade167214fc385277a0e0c1c280a7271e1db4352829f1f121a7436f86ef0dd60dfc5088305072a0e4418689bf0c0603e4b1880d511661914014982508fe40b42df49bf853e3e24377830507220e54186938f014e0e141c18a1106fe1b7c3528ba3205a35c42dfc78520f90c169c780a7070a0e0c14f8a1106fe3e24375869d0eda1a947b4902d1fee12c46a489bf01aa4dc4182444796362c5c5818b072fce2c22182c027046600a420886ed0dbe157c95297af060a16fc223932b1f4a097c198907c9a934e3c053838507060a7c5088f6908221a743528f890dda40b41bf86ef0dbe4a9446e84890c8a1e046a48d25032a3e9479a8e2522313da69c780a7070a0e0c14f8a1106fe3e2437586ed0dde1a94694859d271e1a942b8855b032a44946a4d4651a9238d61bc83a29a5351e47b44a118d3a57445d180f701aa00a42139826853f029c1c28d291c6a42043529129053e4e3c79185350ae2156c8f7938f14222bec87750818d4a38b61c18e2c9c6b42043528d292252167471a5081873234a283dc4c70b3934a69c78383070a029c3528d292102105431584dd28ca094406d837f032a41ec7f650819a520e1405386a5210240b498c9124a10334a4768c38506fe06547d28fec9a534e3c1c18385014e1a94ae889370b223f6c73e862328ca4dd41bf83931da234a4840512988226102893c59d0ab66102687cd0f111d26fe4df88ca9fef10447fb51259eee3fd47ce8c831d3e2822877cc51189e627c625504f81d603b48bc4d8981d6362241fc83f221941266418f9d1fea3694504502d8822163c7fb5019aba2070c5d14f77a1de3e727b8d2e7135326a4827903a9423363c8528fdd20e646c4508901a9d773e040d4902a9b0b00641bc4d5f83924d42692cd251abd35560d681ab1ef52dfe2c784c295732dfc8544a1d82ba055c81549e587f60fd48d3498182ba058c831462788de40621dfc5911fb50be675d819f033a3db20c5d0e720ee068c7f240a7a66a4e3c8798f230e5e1db435287110ac615740c584e305f20b4450e8ab90df61934327863f077e13ac22d83b13166005c05343bf8c9a193c31f845f142e26041df80a780de029c2e242f9a66a062c3b6872f0e22138c32482f906aa279217cc18b05f24c7c1c1837f0c4e0e5c1c288b320f9189e388855d03161db4397933509c61a948798ab90ac24e3c3ac8627270a475255cc0811aa90be63b6872f266a1c440c584e30ac21574879938f0d4a2ae417982f90eb2475431398c11aab51a482449e58eda279255cc76d0e5e4cd4388818b09c60d3498f837889c71924a2c8d548317062c1c293188317062c2ae828f803215da0c5d0f303161aa4147838509c64762147c3850aba43cc35284c309c60a3c6b89022851f0dfc2ae93350c7e606487986a50986158c1c181e9020640b47bb828f1ee1062e99a85610c9243cc397938f0eda1a94a2c818b070a0cd455c84e306125f649ec44e387262cf47f6418b870a138c2ae90f30d4a130c1bf91251c6a4cd431f98190aba43cc35284c30ac61c441c1872f0eda42d40f48397020640b40c58d851eed449635284c307262cf48114d05911e17c4682512382ea3c5c1d14b3984b22ce2890d0a522ba0c5c8c4511f965209ec5df51138c3a173c17e9384a2170c0ca8d510982ea329287dc2fd04ae513287ac1f30cb543c63a790f11fcd3e567ca874f1fce4474878c1a920f143be80281a91fe943b618b9160a1c3038c0748f62a1ab45f414691609aab1bf42708d689aa735542f88d52a1930d542de50b383523efa006d1011ff2))) (q (ReplayFast.packedGroup 6 0x46cc8d5815f01ca4dda329d0732312450c3298d348ef703bc078917681971dec06584f509e62ca47ab8f551f26147c29186dc95c74e3c936863f1949032e3bd82070d4a104406596431f9a130c03780fb039a148c089852115c613d47c98d4f8c96195424440cb8822122c3bd82070d4a14d41ad931f09ae15342798f792032032c6a7867b2072073c0df97890c4620148df503989ae1a9450881cb2f12188c5b891be9ef30e4c3bd84f32072081c7bc84f5039a148c7c950398c86195422f477b87261dea80ec3e32d291dee103877b19063c5a3bdc2070a961a943bd84cd1aa7037c78b477b967a15342a5854f09ae1a942158d711aa61dec0e597890c4636565b88d1c9aa71a9480c877a9a6f44047df905f1e0243324e5d1b90316281a3d3d29111ed1dee69290e7223641dc8c68fe52be21e9c3bd42078392081c04b94530a9e272c6a98115240e06648c3876f09023b2c69b4d539396081c2a6854b0d4a354ca208cfb1fb612041f184dc9aa7153426b86a51ae2107cc288623230e3f6a4e5c207012e153c4e58115240e0dc40cc49cb840e532cb0b854b040e135c6b886a528ea025ca29834f033200ac6a9830f20ee407c8c691452372627423582e31b29081e103901d037a071c69284f30a9e481c18389cb09ea04540048463069e06640468f571eaa42a488d901f231a45f48d58f9302ae031c122851f0f621e741f791b2a03b081c0e384632071081e2a582070e6e4e3c1a781c72b3e1fde3f383e6840f152c2a786a50fee13cc10381b9240e0bec08a81df06e2132c3f38b290dba3d5cb0983e6840f071c69287f7022a0d3c0cc80270fce153c90382fb060e0b74279854b07023d5c854911b22fa3f948d591452c26055c13b83e7046646cc10391608fef40740ef901d0372152c352850909961fdc81fd01f08d646e281cc5090fef3f9483b901f21521fdc4544ab9a2362ae48be4d83a8fa360a15dc1d105761f6c12287ad1f8a28ac806502da1263b5c82f501dae323e3a80cc0fb3165375e800876b06ee28ca121cdd7048540063b793e49fe735442bd8d469fdb3ec44544feb91521f043ed8d349f631f0c3e38d0b0f663e56b8f82b514553e3e5d08b850af62e627c1d1011ff203940064f69a35a40fc8b847ef81261fba79ad43f20413ae6831906f1d7241c2791c7110eb11f8e504948b1fe90a7e88a9073053e438a2d8c5b10fc53c5e83b911b1f4a3a7c8734f0fa2f23b4623291748df31bd437c8f929c5b342415a8d589c4b531c2dc4d718e3652d26a2cd4521d6090487c4d53817202041094d4997162e642bf8b848ca3399ca6b8e8e8b5f16bc2d686510c92609a694c15d02593486a9c81cc9a0b150c0e64ba3974229765658b8a88af3e0c7c986430caa115a34fd44904660b4c18544c7aca635c2223d0fd1f62416a1c5c36317a10a5e6a982b51a09036e01380b8814f3f4c8a090dd04ee553203bc385052e01dc27780a721e605d49c786a50706036c1c5871926ea533c09b862307220e3c0158d49042e08cc45684b104be581a06dc69d21e64e3cab980db1746104445684a5118d0e2e03b84ef09e6029c879838b3116421a1c5c0a700ee13bc1c28383052e13cc879938f0d4a111c694869f0b3a12c435282c704a60e2a223c0a700ee13bc1c2837f032a0e0c14b90f3271e1a94263946507460d6c2238a11a2363f940cf90e6898f029c03b84ef070a0dfc0ca829709e63e2436f90f302ea4e3c2638f6b07462844885906a9423598c12a8ed0898f0de4183838bacc6407214bc0a721e64e3c80c83831421029e03b84c72a72029c52e838b1a421a949c782971a524cc4277901c9a4301dc0538a5d09de1a9414b91271c590e2e1c48e25071529761cc80a6898f297403b84ef0d4a4e3c14b80a71a52348426391269a431a9414b8e2d014d297603b84f309de0a5cae8938f1e4605d4ae98b290dbb46e485491b323561194787438b87165c6a053c0a7052e01dc352938f14ba13bc263c3852131029e03b84ef052e131c053938f0d4a34847ed84110db9029e263807709de0a5c9c786a52ba2029ca0f4e25812e04540cc44c780ee13bc14b938f0d4a0e142638a5d2131131e03b838509de13d42798297271e05d43528e25082257442638d2101024e3c80e8ed18b9a3b44bb5826c9da31734183826c9c4b01dc2778297271e1a947128d211fb5389603b838509de13cc14b938f0d4a352473e8393223d352680080769a431054a4184dd20f5329620a969d0c45189e31391ae95f72efc6028bd91872306c61f85ab86ca240214bc297266a18fc3978077271e1db41ca86a509ea15843ac85ab25f10a5e99a876d00ee1cbc324829722120e14891817514723c5cc18429780ee13bc14b43bf866a0e8a14bd335052e01dc35284f30aba35a42618fdb0eaa4cd4324872f00ee05d43b68ca507450a5e99a863f0eda01dc397864922120e1435284f309ea13942ae8d690dfa130c14b911321f6447a14bc72f2169029e52e8fda80ef34841df8077271e029c226838515f6115422182972ae62e8c7b44077814e0efc69084550d4a2bec22182970e5e03fc163807309da158c2b080769a5310548f74d21814e5ab457d43bf814e2bec07f8385271e35247c48d21014e35241df86a5070a389434f96650b391a7e7c486eb271e3fdc1c18d28852f) (q (ReplayFast.packedGroup 6 0x3e8c3f1810f130e3d9c80d4cdd80362b5429184ed1b222a8c66e97bc9b23401400d84ef1fea2b54112854d19063ddca318f9d02ba00d46708a091ece02cc0fa4ad5803613bc1128f0f149a3e74a658d90937f139c189c7c10fb6629a059c0b3237508962a6801b0a1210ac4df84ef19c213ac1128f69062606fc2df959d15a9089600d82250a9a26fc67084ef0a122934189c3131f39089600d89bf09de1534670842b0a123d6c0e082249eb726fc291801b09d64f5c936900509de3fd428e84ed157228240d18b1e844b08947ce4ad5a36246d43559174937f4114022854d00361424787854b0a9e13bc7fa8155115233bc3e387c10726006c2288f6909de3fd401a84d70a123e741898fa315aa147c04b80ef137e2c541238f5a9e1f15347874f55873a090a58acb150f1d3c3e00d90450a96153c27783931fea3ddc67749bf89da40044df4ec9a2223fe4237877a9b1f3e74352901908c61dea47ac15d02c64162064c9e501923efc8ba917111ea401a4f2cfe7236a46b447a9020819335e44f2824701921e6c0ae8f7b20de3fa447aca2f011e5284063479b80121e74003878f0f6221040638a2f2025032600490711fae0f5c80b815d019116c67f390792faa4082216cfd3035241ba1ebd07103523f5a059cd8f01650c4e6c78ff502ba00d4215822508a23da418991791e1e45fc8ba80f10b120f5cb6a4313885603bc18991bb236a1624232938a862710ac12386ab26ee46c2112cd8f1fea057401a900519063ddc11280b322f23c3c2c485b0844b46ec8da85892b9d02ce12386ab207246c2009c8f5008a3e7c825911d2202443c0aa88a9048e03ac9a1401182ae011482f8fbf22fe45c445480e903520fec3e3902d085a3b2416e9133047a0c4c8a6400b81de055c21586a51432002c7f3907903523d52005c0ef02ae01143528a19088a35e421582471f263ec47bd906f07f61e6c3cc878f0fe2342c41c87c1027a002c00880130166564c1dc82b520a617c4908822520ad3ec60ab8045115206a43e3960b1fa53e4e07781570d4a286421584451f263d547bd4f93848e03bc0ab88a91d921f041fd87db24363f4a56ad17922fe03c41ff878f085a08f41249133229a459c17f95ae942f2b5450b81571eab074478bc7db0fba1f0468595c102793be67e680fb039936467d18ff51df203bc6c84ef9a08a14247f54b15ac120fec8dd4a17a112287450b4ad59f02272c7c84a17a43a23da4e5c15702223c7c09e47a79df222a424c87a692a722a494895f092a30444aa2445792a2254a103c2b519b1032e0fc869a80373d5435280cb0a9a006c10384d708ae2a8c9da84dd27ea1ce438d8ab888af1a94065854d0036081c55184dd0e723c5c352801b0a9a032c1038aa3276a4fd407b8ad509ae29346b8845719c212044e544578a123ec2103c0cb2752032c2a6801b2226153c10386a5162a3384885910908ae50ec2da8a16962b1424065854d0036444c10386a5162a115ca0790fc88af13d427984570dd21ce47c9867b0c452c567d28b14a227081c00d84150a9a1a940808af928ea33ec22790fb1f3710542a7871b1f354266ab9943b0552496a6a9c49724f5081e06582072752284458ad89d1625081e00d854d01961a9487d84d70e36081c2918ab927a235c46a98fcc840f1a94065854d0036153c26b90fb040e2c545088f5722262c7a78bcf572015081e6b88206949b03f4551401b9fb6006c2a5854d01961a94a3a8cfb27ee426200dc01b0a9e032c5268f17262e3f6a78bd3d12e3129361c98fdb0a9a006c67080cb0d4a293487793d11e2d43be352853520324fdc8774f178036153c0658d2525623c5a889c73720152c56c2f920680373f6c00d854f01964c5a00dcfdb01964ea42a680cb162a13cc8d591bf223642a48be8fe521ce0fec123801a962b153c2a58fa5040e4cc458a510ba81e120495891b927a23e9450351099ee6408a526d31f0e2e130c5268fcc92a7254cafe50fda23642a48dc90e7203e35cc2319438a0474fd481186229f373294334925a962b2c547cd8d1c840f10443528cfb1f9a5c6407d8206a1f7188c9fa94692047094492d4a4d8f0203ec5264fb19f62062c8114fb1885643ec7f2917d1f62407a87dd077115242a287cc7370eda5ef27c9c4f31f261ce465250ef96362c74c4f8b1692c3258462950eb81c6074a4e3c0f1138d00ee1c8803a8d3f4edc34f4cdd8b22337277cc0e91df1029605281988ff71a4c3fd40018e7a0002173c66505cd171e02785c6922f045c48b50dd8cc25f1a484c043121124861208920a1930554a4f50b582e228e247dc25711f5222e2d6888aa15f1a4cbed508182b6600283ec035274924ce074893286331c2418c507b8d06578279ace51091e38da1a8c6fd02460d4255cd00103291dee888959d221d1be623193f716e23cd47f342079a4a2ae2065c38f07261dec27980cb040e1be483d851f0a46416ca07842b0db941ee3bd907389ea3d5c7aa8f92a0b7148c0e646f98a961a940808cfb087e51d482d84f5039a148c29080530df2353c244864927f11dee1c9877aa0b7025405c4a43a63e02fa3bdca43040e446c3bd8f169ef34c7ca074a4387261a94065854b19f6081c2a7810109ae2be42828a43011608d421594a5039a148483b80351ef140e6024927a9ef341dc8c6917d203e) (ReplayFast.packedGroup 6 0x17c52b8c83082a029c0648e3108ad0be6065857700350a7e0538d73088e37bc14f40cb803613ac276854d00161a9406582b78c4619ec65240cb803602d421582f3001613bc39c80cb0bc2567a065ca571906142452d80ca816b0be4352854d001643ec00d84eb09ae13b420a80b5099a137439c81f50aed02d687d84eb0a9e135c276841509de19ec21e82ff194a54b439c80b305761ce4692938f056e3e3c05a86fc85f31a942a6800b0a9e006c27680130a46338417c85e716fe353cbdd42f989da43e435290fb09d619ec4b084a91f350bce291801b09da004c2a68ce109ae13bc2d882b79d8a3bd47818edf01d2068c74f41f58ed61dfc1bb86fd2a5a4e142e740c9819212640654013856e006c352800b0a9a004c27584ed082a28640fa857707021a9422a8443194a07349c8956283eb135c2768f7906e6416c0fa42b78d4a006c005854d002613ac20a8a1919c20adc28481cb08ed0ade352800b0036153400984eb19c213b45718415143213bc0e584810b7e2e147d485891ca107d63b5857506ee1bf415980bc8027002c20a801b0a9a13bc15b854f0026029e85b904b211a43046774013856e002c2a68415003613bc2758d790d4a153c1c7838114ae0bcc07784e31df2004c17c8def1d7641741228589008a512446f83f7014d004e52b85090026074406487db0f8207d421790a319de41ba271c6a50856004c82e8251289247549fa4447a12643347df905f0f4e45e215bc00b0036153427786a50a46338427582bb056e440485b91112096440c7cf910f2182043c024815f048a03ac1f79574856f1a9400585230a9a006c27582bb056d0bfe27684eb21f6112ca96801685e713bc35289570d36433482f8deb1d3d0aeea2d944305fe0bcc38e864327f10ade20a801b09de05bc2758d790d4a13b4670851d009a14240e5837d0702349422382b70df20424334808b1d3a08d412b89810b7e0aec1eb84e31bdd0ade21589811d72414415b4447839634941c0837d02de13b42758ce10a3a105427786a512ae23d434d86f90212111c3348cae8df33f3426184dd1a9e239c34c89968d3710ac69b46538126271a2f3c0fb1f99138e1f8879a8577260463f8d250ca6354c15b42b9874e0fbc1ec42b79302360c27182b9056e0aea271cd790012074493d87dd1a16179c1f7901309c63f4a2f3d0df20e257c47eb44e38fb61f743d68d0b1f29089652b81c91a4a08940e8449d83523f120fcd0b320bd02d652d80b503f21a6c83f44779ff2445485b8351a21e119c888424384ae3e5a009ca570a12090c8808f9f01d6004a121c24321263efc86680e91395090e0778351048607421a8c0ef2056422477e8f8084871f6c3e088a9027a3c5c0888f64844b1f6c3ee87c11a1607d4b068f171fdd07d67bd88a91f01032e64180c9002607443ed87dd0f82342c065902b1e2e3dea065c8a92112241c7c040c99906429488a89cb21c502d6151903c8167496c25486688027412c7cf90b712a64232008d10120963e7c8468fed1ff1002e1c9801b0a9a02cc00586a506a215dc3b584c327ee118c7e680fb01be020427584d709da10442778a190a1200442918ce1093a03244f298a51a1d004600d80b3044a002c35285770efe1dac26184631f9a03ec06f84eb09da10442778a190a123be41a782430192004a005c225003613ac2a784d709da1534059841109de1a9450c835b0a1210ac99885750022132ca3480df03ea1ce4065801300163e04855909321463ba475d80b5093a4242005c6a50822286400540cb8e7233842f385eb0c96032c27141f58d4a02cc1ad801b0a9a153c2758225266215d4215841109de286424585350a1207d40e3841109de1a9450c87e3002507d6826847710090046215841109de1a9450c848b0a6a142423193f7130e349437c81f5100a03242908010930f10ac20884ef0d4a286423c8d8f08ee07143f1cd9500233aec005c00b002111de82689a916e1089600d854d016610443528a19044a3f3426180df01f6118c9fb835108ed16c6a538a790df911de00d84eb0a9e13bc3a78509223a279487885211a390d4627593410aed089600d84eb09ae13b42a680b3082213bc3528a1908564cc42ba835108ee089455c873712c1089600d854d01661a942088a1909de15d427583510a1208946709331085616c4764962f13522c7a112c6a50166104400d854d143213bc215857509d60d446928509044916c63a7904c844b004c1128a1688ef118c9fb874f03e90d46998842b0d4a142480c847927ee363c87890ee8487147c23b97128027004c84642259352004c7be41f58b624472059c54d0036089427684eb09de0d44121852319c207040a384d70166503c24081f520025b5a0facff51f3a05745048fa30fc6043c4c38a07203502ce7ce8509190602cc0e285bf019102ce6418f77200a3fd47ce815d006a282482481f50b1202ca121c351003613bc27582250a9a14247fa9045021a055445487c30f7204bc16e8b15283e503c2848ff5208a22a43e087c702aa00d42da9045008a0e3c1218ad4962b006c2778ff502aa043428488a90f861ee409782dd0f821f1c2a7854b19de011401a84eb200a3ddc0d18a09037636247aa8ad5962a3da21a8c01b09de135c276822515aa148c66e940f149a364455d83509b233fd47ce815d1412)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x642b584770b5e16e43108615130a2af4561891314a2289c4ea870704ce0d9c121c2cf048516e623b86a500323c8cbc187311b5e57142bb86930906231cade8b2f005e265c11996f28b5f0e1468e456b80320e141c0839303be070c0bc85af0822590c2b58e931ab216e42f8cac7011516e65d18e130c3a194432f8d888ad72b1c99886511e461cc4045856b0d3e2db46ae456b9ab23a4c79187310e42097c0ff856b1ae613bc59796f28ad7197c2d186871c26099c97d8b6d13361c2c455882d10562b6444e895b0b7215ac2f88e768b5f00641c283810726077c0e181790ac20c7c2d785771d263f6c3348b2f2de635622d7d659090216bc20f84850c96193c85f9413005202e26d7c4a7063d35767498d590faa266c3288d5d2e9536a60728ed29b2b4cc44d8ce131746356432882671d2e1c1c4d84d939d26356415a87d49b231a4c2148d8f31261b226c7c6450c9a1afa6c4ce971a6e634a6c1ce4f1cc215fc73c4d778fce56f26b9c71f061a1bbc3ac4d6b8dca1bb43ac4d5d9e323a426a9cfc120c2068c8674d379cf606047094d1f88aa615268ec6c7158e26121d7d82511ba0eba687d36d0cd23c8a683c23b048a453266ed0e101c23fe265acc6f18420d845fa428788120a1c33444d989b249824fac08700fe132a402ccb513ea201265ac9f5222d186630c861701152ee62c390b686d70dac5dc4caf894e1a4caec8bac995b468c70b917c994b1134299949c8ea319849ee474b8ea21d2c37e48058b0a44523f7c7ef2a2650c21b5ceef06ba0dac616478791ea32943a1837d174653dc3c3863f1c6e1f54709836310093296652837d0e8532ae56493af0061329647a8e1317463a5c641c367234531fe204848093770434aab42b7856e26ea5d7d2a928612cbe5978b9f973e0dbc1b38cce973f341c1b18e1096ff3a4c74786011ea12cbe5cf961f165d2dc63928e6296db2dc45b6836b25812dc66d48d7706ca32d25b6cd0706ba38425a6d1bd2152144c8d944fd8dda13f259acb6d169a0d7459a4b1596d22ebc1b28b3295eb468c571d11b035a3f9256ad11b035641da55fd79b16d12ae6bcd8cd306d235ea555cebf1afe0d9c6dc448d81065fc2006c00d091929e6669836b1af5298e129808a94b70404a20479792ca5e043cb833e942f2914a3d41fbb0c209cc0fd830a93cb1c4c37791d8844b19bc11249cb8cb656d4c3049c786de32aa4d4c36506d62cfa4cbd16923423f2c80782471da9261e6138ddf246235724adc76912b526060068e9292a747443c88aaa85770ce415d4907897a12dc04548f5a236161c8de4827848e49e2402c7d5063e026cb6e8ba28ff7038c68f43b5876a369a3f1c0fb2fbd1e9e322864d0d89026ea5280bd2cca026c242471d8aee173ca528f1c8df334247098e7b1d2e376c132866f03021c0416788268d8734247098e7b1d2e356433781810d371c04994464980be4f5cb894641897a04222e7c57709d64fca2e5ce131b56376c74884571ab11236720848d1cad16c6349888089c70b8c13b8cac893b19243208daf0d7d035e07d80d6892719bc24944959c2636ac6848ddb2f563a3a249c265104d120e349848888ef105420886c688af0c8c0eb44479e62240455f4429809601442404423a5aa0d0c1328bb687c31064b434337869e073217fc6770d850be63fd864508d90bce97b866714c6235a15dc33701150ade16782cd1ad50a7e9908c4d0af631aa121c2af2ed20896333888e83eb37542bd8dca8247507c7f240cb893a418a064c04b1f5d02d6159842881670f8401840a788460362006c00d1e6a1254713401b8b1242e2009c6612c5a5322001c391000500463418c8c80073ad41c98002801b126479a400b95ea417a001c0030a9a002c00d86a5001a13b427594cb00221ce415b401180361a94005854d00060034a6584d7082a2864277850909da400427580970856514c0cc96d31b26042c08d8edb1dd23d347818f4501de5514022815707ee1f0c3e3883924f20ef411a85b327e90036006800b082a006c2a684eb09da1a940088e230aed0046006801b09ae000c39c857709da375a006c01b09d6153c26b84ed0006002c20a854d09de1a94284842b056e4ea439c83852002071c00693d700be048cb8985cb290a04240088669044a07e41c080130795017e321865508b5004e2c48e2c801b1a94005801b09d6153427682b70e720aec352801b001615342a782ff1a4a43ec8ea841509da13ac15b80b30896000c9d48739038e0e1421584ef0a12295c1c0959f1f1e51242ee800d1ebe3aec0fc8ec51dbe3fb476740038d4a002c20a801b00be2864009854d0a6a13b42758003281e029c28f87390902388c79e40a78d4a002c20a801b00be000c27584d709da15342bb8a4303ea5fc2001c01b09d613b4352800b0a9a0adc39c82bb0d4a002c2a6801b09da13ac15b841500be2864009909900060f8c241400380261a94005854d003613b427582b700be426420a8a19014e135c277800327ea47541218a9d12c1000e00485b514ae08d412b825100060f2c7c1849324f63e842c488de814f43e49ef896080bf006c275800b0d4a017ca3287390575017e17980b5003613ac2a784d709da004c00584150a9a13bc35285090196017c39c82f903ea408c14f405f99061054352850909ba18ac334823514b6) (ReplayFast.packedGroup 6 0x224c8e897b9040104a616783670afe2ad438488091dc6235c46a885125122224408984311723a042f785fb0bf24cc43af8e2f063a203409482ea8bcb0d9c72684d10302532403d88cf10da15b431d88991b9514368c9851121351256286849488e31a142478a7313a60eec23844959c02397c73983671cde12540c0886d09921b6a286c05914b6286c528850d07022b0c57696a68a1b29441c0850d0bca2bb63808367280e2b56167872d06ce233c53084c9158f5ee46a845e59b6e358c4048c8e8a1b0d9c39885ad0e221574c188757067a0e3c3048f41233e1794a54850d21412b0e3988aec957b17bc30093311d012986467886d11aa1d9426896c894b7396c2bf8e8a943737ec2bf8e0c8c6318c472b480d8cc21064247926b248e10dc055880c8c6f491c68146318afe3a1a179c5a305e517962f2872d0c6235fc50d8e148c631cb41b38a5b0302298438486370c7218c41044a618afe365a52dcda31d02286e2d18667143529466ea857f1b95289ebc895012b31224644896b4943b4c7c6e34a09a7e6237485749d583021b6e36d96d8932f265c51849b1adce0c5428546f98cf61be24cbd8092dcd25ce44886ac80b30e1402c495b8dde1d6a02cc0591745255e3968a1a8c6f1c241b687751436233c31b96ca80b30df402c49138b4a286a37cc3c90df121de056809b1fc91be638d96988d87039c8e294308ad7180429f40c9a33e144485040599c2615ac63c8b71019201647318d371cf613443618dab06ee53dc71b96b110ee4a2c6ed8d0906c6612a361c76906be0b3438286392f1638dc2ba8d0904ca0d24415881112e63a3c1e491d530ea13fa31cc7690c7116be268978a8ad70064064ce1301923a5a178c6950582576a064c36701921be463c40c986ce15ac2d788d7019201b44e194d103fe0ecc71b82f11a1103266ed85af11aa398c39682cf0ed23a3c2d18707019116be97b8e8f29a24ffc71b456b973e384c7498ddb059e34dc2d74495919e5322064c8bd09a239ea02cc38517420164064979906fa1b0a064c39101910d1698f96ac81930df41a28059019251e46918c790ad61b0c3b587172e565fdc52184e109d613bc759849525325cfc7cb97b08d87032463c83810d85237e3179368918f1c049b59406868b01640648c79068a1c5cb95867513165fdc27594912d32125223aceb508e922ae24a8c788fab1c0426888e0868b0324a3c931d068a15ac46380c928f24c741a2856b2e3222b42798b291c6d0d160649479263a13ac02c857727e60c7a02ccba106fa03241a294790ad61f541ad94f700b222ac05f8f6a91570d1406487d506b60164a7b94790ad613bc812405981920d143ea835b29ee51e4691856b288222ac63c805927ea2dfa455c0c928f20d143ea835b29ee51042b584ef11551f56064834528f215ac3ea931f11be13bc7b894791485237e05f8a108fab52441a280c928f2348c2b5931f28821c5c98f8e370faa02b47e783772a4e08444cd97191f5a13ac3bf82052d3219421a2c3451741231e8439718868b0df41a28e9706ce384a1a2ce931d2e0e041a248abaf0a205e0d788168e3b46e427790ba8c431cb416788bc8c3b1dbc7c545f1a0da44340ce90da8b9b4b6c8804447a516236ca6440c9870a032219dc1f922010a5e56a91a2819300641c0837d01920a5c59782c50562158c2b085071b76289c4ea844714a10a5e5d18563052e03242b5833b0b9a17c418f869305f22344aed809b167a13cc69083070faa194471b804b015a291c7e88fe28be3032400c871d063d17362b580c9052e158c30e833b88ee0e8c3aa833b0d8e005c69085f1020222ca241c8d1063d0a5e0648297066a158c0e4847706fa17343f388790c423c8cbc195bd09050a5e2b180c908ee15ac30e83a306760a5c2f845158b4a088441588bd0a2a4a7230ec37d1b09120e241831e8b9b032414bc2f9063d032614b8391072a0df41c080190ad6158c2b087110b9a18745d088ab1a422984064825302d922ae4598d8131b120868868bff0ea341b4385c4ef2345173614b8391072a0df41c080190e7a15ac3018e990b9a0b74597910d230a404482380e303b21f7c410832f047609048ac9449227d173600c838106fa2db40bf85cc852f15ac14b875507460df41c0835b1d2600645d08e97068b34dc1a245cd97423a5c74983458cc20d143678d592652384a14bc5cd06fa006414b870b09de2e8c74b8e1306ce34dc86c461d9d263a5c330861c8e170a5c2e685610ad62e8474988b3204e28647d1461d9336384c9f88d58852f17342b08381003215ac1c78f230e620a5c69084ef1742529450842979d262e847d18fa50aee2864215933112ae0a5c82645cd86fa0e0400c856b02fe187427995270e220efc18385cd136118761be80190ad618741df8b6d03923a64886800922d646948368a1d2346091c01a84eb11be0fec8c8461d97420e3c79186ef0e22158474c856b14ae07240bf831f06fa0e043a8861d0e160c3ca248f831b2607e2385c35b06fa0e0400c8d950e151d461c78f2303920df46bb84808e173a5c2f287510689187652d844d15f2371428243458ef2233c26483451c2516e65048f9d033e40122d7ce972992233c264834904ca34222b5c39706fa0e640e1856b1a463feca3c8ef1070a0c7a2b5c1c302f2077c1c98381070a)) (q (ReplayFast.packedGroup 6 0x11a672f88510db633e471589d706fa38021cfc6db1ce636749e288d711122b647388cf91cde2b0c2b582e79cce33e499885ef05ce142a17fc367138d06361cf931f0db6160c4cd86db04fa0e7c0c684690bde1bb417f82b10af21b446818e8b1c1a1b2c13288d70ff24cc497e8e80831b1b6c13e839f0c621dbc368818d2c725d8413785ef0cfa1c148fe88c911862b643c887771a3214fc37c8ea28cfb3ac468b91d311ae2b6429f86f91d4118c636d827d0da20e7c49887250a6e1c142bc8e871d161b6455e936a873f09f436d85830c62266c10d89310c5a14dc3b5818d0b062b1c1cf87170f0615e47438e2f116e12646a8867d0d425c1c79b8ff71f8d0e7e2c187030e2e51e405f8d2304361d04349972b09de3dec1cf8f71292208447d682e3071e3f121cfc39f2ba222023a0c58328f202fc7fb8fdd13f612645254703926214dc5638fe12996507c4fb90e520ea445a318c27d0db6160c3688577126214dc1be8379233a51e405f8ad48c5b5fa43814469955611a46dc8db7280e1c9429b870126d511a655589310e4a14dc382874111861e443bb97d088731d8431843d184fe11a46be427f86d20d7c1b68cd684fb063400c827f0de209f425386772a320f4213ec6d10c5a39cc6ce8e5f19f238ac406866f083602b446b8ad910a21fe421b843909160ecc4e1827d1ccd18b636886db11ca237c2bc8e0d1d16340c7178265101a2ad431648df91be5f4213ec2050a7e5a4413e48df901a235c3fc85791a0638bc55a91cf04c6237a55ac1ff040a01b4740427f80321b4436d8ab515da39cc6ce8cf91cde474c46b87f9111209fc2854aed80320df4376c5790da238347458d031b463a1c16682650e125f2213fd67904fe0b9c3768e66956b006436886db0b0615dc5618ab50af23a1c717881909323f2cb32919895ab3f2c563c579103320646814ab58db600645618ab506f12b0e7398d9d1cbe33e47378e2b0cc22034056849911ae2144b7646d18da226d41b68cbe956b0e1c1ad86db0af2354445bcd031d0e22dc71743c78e1e186c1e34a938a1e146484e4a5b8cbe3892528c8cf099215e47068ac71ba9293e8b48da922ad289e6a88e850442375250dd6ad1ee127de05e980d017d271601386f8932b42b40d081ad1f0922ee34994a51e3a026a40cc0ad1c5d0c6e45d95c31032146418d48df870e354245cc4d10e5a52c2418c6730d89205e38094ba901b474cc3b8cea8ec30db41b78cb08ddb07fcb7c445d897219dc22e4319ac8a1d7a165c2cb0cda0c6236dc37d02511b2e36593c5284632ca36cd423280e3402368cdb906d23462365c36f06da32ca318cd9b06d233da094c2db025218c402c42838cca09940c085af083602b4141463b883627141b1856c8c7315c4c43859b0b3a599417946318ae24c7c917863f0136621c0f1859b05e75c64a938a1085b70e1417982da87c3107420d8de885e70e1402c81290702589400c98872b464c7c995922f06b619741798e571ac2390434683e085e71974c1982f30c625f846e746318c620f846a3857f1aa10f863b4826707c2060420d863d0adb1b2c2b643e19c9a368c68183e11d0118c6713857f1c5d0bce7218d171d42293c7444129870a0bcc70f8385025117e68868fcf033e436a2f2d785102e20fa182cfe5234606bc83b412980b204a4179830488d30d7c1b18cbc87d31bb4281430587020fa40f1830487d335941338e8b1ce6379c1a5882f10ea16bc72242f3870a0bca1e8d0af1e3a58e446e94a50ec10bce09482f300b2078cbd284af0b3e1a4c21483050ab6157c277809b0a0e364417c87a71d7a11fc30883e90fce3dc2179c2f31c36378c73783671d0e0604268807b059e0d241328d1485e7016409482f308d20f441b78cd887a301640f183051be6532446b87f92ee63362179c2f307a2142e1c08d4c87a3397c0c083670cc2099c34393290c5e1c1c31e83d11ccd0bce1c0850b03c60bca29cc8312f150bce29c830505e514e6167836727fe233c56a886d09921b34bdc92751aa10bce6a18e2f04ce0bca285c1e31baa13446ea818106ce5324467886d2d623724182c4a5060912563808725059a29849e243d1a4ce38aa1a3c55d26c90bce1b384d1030201ec1a34129870a0e0494d805902520f4416d8367092a06042858d4d1c9239c4346841d0e020bcc733856d26d214e4715456d8dae1b4436c86390ad914e638084b929da39ac2d292550cde33e2285c57f1cb21c042858a4119e5142e56a8dca892b3a2472f870106ce501c56a8dd487a3016409483d105b7383416d8e0087a30d9c1e88d4d1c921a3413381e31b9e5ee4416862f13ee15744ca8e2a87a30f442bf83671baa3544bdc87110aba20b49019289123e3a121e8ce4d1a8e13440c083d12462372a1e8c367105e4a2c43a88db2f164bdc71394d11ca50bae16787072ed10a06045850712f508561b388de840313249df4129870a12540948e6f1ce638047248e6b318a0d9c72f841d0b4a532446b97a919f104a652d849500b218c450d83670252080410a86610afe289c74442158afe3a12100c661318a1d9472a8a971526396439487010bee08543ba88d711aa4a24444887d0a165bac2ea86ad2dce1d0416682cf04760f4407985392b1d04a639e82810bca15fc74283670afe15746ea81291b460cd43af85ef1172) (q (ReplayFast.packedGroup 6 0x16c6a5280031d2616c47d28753313a14240e68fa9028e1efc2c484eb06a115ce2b985cb8b3e1d4c2cd45738ae616c698f94ca8ae700640c683851f4a1d4c4028fa91d264c7c5218fa3001a407426e447d9a3e027c67c818d09ae014c00c838106fa0e1423e92072a4e4c7c043808500fe14b4a488639099a1ce410888050c5620a4455447d80a606340e68a110db213bc39c852b1e96475c4028e9309ee16e45b08622846308c4119808515050d4685b83511ff10f9e2a492650a56167c39c8f4a85f314b439c8f4b100a172c63c41dd8d8e1b0434984c4833315ccbbc409f813e0df40ee838103321bb433a847c833307740cc83912f3106660ee809f037a06341be81c703321dac0e484d7263e1c5c65f87e729960be41f3851f085b28cc52b8f8306763aec7978ecd1b523c6a1f3c18d0a121a9404f81bd038e07241be81dd03324c7ca6586750e2e1e0465f87e705f213aca489699042e0f5e6bc8d2514ae3e0c84786fd085a0f5c1f789db0f3602b42378f6285f34c7c26b852b0fae14b40288f590e722bcc2d882f90c3232ba0ccc6750ed6481c08a952709ae021c295852d0fce0664375873901461a4c1f341dd813e0df45bf81dd0fee1bb6a48922083bb0df45bf827f013e594c1c881c7037a063441f92070dda12bc0ee47f786fa2dfc13f809f2ca60e440de883f06fa2dfc13f809f2ca60e441c081c9038e06f40c68385240e549c26b80870a5614b439c87f719823f3c886919f015a161c71b4cc19a2245623fbcf1d0fed2dfe04f837d037a38d2376d5270a561f9c376447da92211f237ecd7914ae36fc7c1833b07ae1bf42164af389ae2bcc66040db9f0616241e5409f813e2dfc06d4bc9833e4d2a5bfd4a5031a070c1c8837d1ed622cc36c86df0f0609fc2fc40db813e0e6404f82c3031a036c0e6804d1d2a37da06dc09f01b65ab41c88f6b093b5e642bb40dba63e0df404f839104fe17c402981cc813f027c24e80da8d6745d4803917108ce433224ec3932f3111f624e822a857f191c96340db88fa063404f86a50a12070c1be81c107260e0406d8cb316fe512413f8bc922d2436484f913d1f961acc0ac8111027a09dc15f4b7f88fa2dfc04f488b8d26596436240db813e507c4458381013e11f40ef81db0cee12dc5bf804f0502036c1194b7f8382070c159488b8702027c0e081c308fa077c3638ad5056511f61be809f03c606342bb8385038607041c98381111613bc23e8f071556142a23ec67708fa2bb65559185202242848ac8da922d5222e26b852d0e7229b429588d115da140c5bf84b708121b1a04fc09f1a3e1c5cb95447d8d8a1b1c3479754817b40a40ce9082813f0e8c68f877d0032027c277847706fa063423e81470a3a150c05e447d813e13bc0e694a51ee10c862379430813f347c33a922f0746347c1ad838106fa06341c2809f00a63dc43a980190cea20143628c790d1e172a04fc1cd0a560c8447787471e9610f404f888a864314ac0e686750d8a1b1c2d8868f08fa135c9118029005a1f5cc0583209a3f0df471a46fd87de550a24ec97b04650ace8549161231a45f46d4901e817b3dc43b58753093a1bf4159931f017934466548cc90442344268ed0e5033e3f8267cd31f13ed1b6626b86d899ef33dc0d381af206133de7b681a51f0d33ce2f08eea857f5bd415f4cd789ae1412667cff31ab10f661d383ef2b360f62660ca6d276132fe2a78a7a997b014c11b49c7938e4342659d18321a2069c7e14cb18c324cc25cfc42f1dcd2dfe02984ef2a624d74295452f89ae14ba5b8c7231bc12bce5768a6d0a052bb62758eac95ab036c9bf480d848a2032563cc7916da172a561c52b0a5a1ce41f34abd80a622ca059c4290166120255ac459249e5294b594a6d8dbe1b942964a4f81ce27ee23594308cd73f2c33590d8938f42147f890cb1b52430a4e1c0452101146e28f851a8c4f189c232846b2029266e07d898093171dac26b94f7001a1204765851f14650a1e14385e109b922de45b8f75033e40da45bc1a9033a3e32406c23920a91d863b088b687a34aaca9e42ff901a441a13fc3d104fe0bfa376d2650e725e541f38087240d178e11987390bc61bb222dcdab2e8a0da466740a7ae2a029c22d498188f21b2a498c09729222bcc0a381988aaf15642ab808a8c13182466048df91be41040b0910691cb011c0218ffe91bf05940ae9066916f367c882480d9f92435a006c00d13011d863b081a1035640d23b0d0b1034a410a3a2d00f149e427a3a0c4510aed0e7e6d9839f191d1c0e26b97932e151bb62d697128db3014c277852c8da30ff402a46cb880a132a350d5872446241233ec0ff1a3d19ae0d190688a17142c86d463182e24d32316d4e304ae19ec87a450ba0ca41b2234c4052c850a16102866b0509111e2bd8e5c887317dca5d924121b906361c2818d14da1b6a009c2b500250f0e13382cf30d90e7e9dc8d7b1a4e35bcbdc9285280d06361c2818c85cf1c143a2427d888e5ee20c6c27d031a0e7c6ce82e719f24c7c36d898b06d238ac7008e5f059a09941e142e78db6160c4cd86db19f239c410d8e6f0c5a380416682651cbe06041a4882d105e2b64428888913ae15ac1738e2a873f09f40c684390db6160c7398d9d278a235c46c839f08d236749e288d715b233e445d8a0927e65fb41d991c90ca1) (ReplayFast.packedGroup 6 0x19845428a811c4e53f471f86830bee627c51896b52dce23ac35646d182ce1b423cbc2b50f2d1d2e6a08df127e236320b9ceb502e64df43a5421d843a175a5b0c5830db52d6e6198c1f2f16315259cc6832ea12bcec548c9695db300464b832318312b9e620848f18a5256e373895a95ab055c0ec4ab5894a2ad2141c36305052b1e96e8d0e957b32bc363485386c6214a505d76d14152aae0cf943e93af02a466e496b8086328a437c72d12d50eb67b983ac90a7214c4eb421790de085a263c4c7204d06a60d48d0c911b1c444464a838f06188a521c1bf27a10abe1b282ae9467095c185493f889a0404ab3893e899b01d403784cc942f046c2de467d81fe19f405f4a0386c60dbc616422ba892374c115477f8d221dfa4cad415219110e6380843893171ad4c1d49818586241a418c691106124c6691822a878b0f1428148e5a892374c9bf48df891a3e8a45bc2c50c9e191c28386190d7e102cb9d48ab82c6059c87f4829920e0afa411cd1d222d202ec308dd304e50af6411880b05791ff676f8ec503523c0a090c6f502425d3a3fbcd0717191f5e52982968f3713e49a64797932a3ee22f8cc190e4e325a23ec4050f010cee2f8847d0676412a21ac43517f51e0622688828eff1b1ca4386c489c7138c8a2477d86da0d9c5f6477b8d8a1b1c34786288e831ee45014495892a30aa38ec00300ed1bf67f3911d033e43a22fcc399072222ca04fc09f0aed16ee2dd85f88ddb2d6c61e46eb97ca321c0eb8c288bd70da41af8cd48bc7021c13643e98dbe0fa22e5c1951ee116e6564825e892b060463643cb9d6a527217fc0fd103507760ee8c8e85e707cc91e821883bb006c62e8c9117f630a424a8c6a831b33dc6a9409fa7e613dcb5e401b813e0e5c00d40f98b0a466a00dc01b05fe0bcc07c83cb013d006e0c682ff0a9203e417f84ef0b721dfc04f818d00060f2c00c8b39070a05ecbc09443067e022412a931f03ba1e5c749871d003662943fe45b9813e03e408583cb80325e0452140f981f206342a682fe81f30bfc0c685490b72014c07c83cb038a3dc21e5c0f90b96071c2dc40f9a94a027cbc0931d0796027c0c685b905fe510ca4b81470f7e17ac02983850a1213ac2bb842b089a16fc3bd838f01f20df41c08ac68b730bfc2dc86eb05e516e62dc82ff09de07242f146eba94a16e22f1c5b9013e0e3ca5288b28b73027cbc0838f039a481498e810a87cf561c6ab890485ff027c1f3920505fe0e3c08543e7831a0bfc2dc8f7107020f9a2dcc2ff031a16e439985e28b730bfc7b882ff0b9606341c2809f00a64d540b9852b004a0cfc1ca838104ba1d1c2dc86c7100a3a4a2e5c09f039a0e3c55e42ff8b9652940c6809f05fe4c7403797810e660df449842ff831a0e14375809f07960df41c783950ea616d417f80190e82561a17fc75307ae027cbc08a4305fd0f2e1c7902685ff063404f84d70dd614242bb8b6d1d2e0f2c12f88df028a071ca4b8e8f067e1d8417f88e515ce08d436846eb813e014c90294a5039908f611e8cfc8c3b13d430e46b38302309a2f2c72716e1178e0c68a110db23dc22e4c035007241ba2ddc5bb2efe42da2ddc1a1035a3e422d8d10321a6067c7e245ad81e25822065c5ad2ca6032c88143e780a60f9c0e645ada5b2440a285d64b021511f65ff81a5216d116eb29810b821620fa17cc10b072220fa085cd551f3e06bc82540f98b7606ac2c4919a813f042c0c680f903c615242cf859b020e15bc04f96ad0722179204fc0f903c606342a4859b0ade042c2cf809f00a614ac202984108f207341c082f881f3042c1cc80f8801b00341a2d19b1fba069c87140f9831a042c04f838506fa0e041c880f9068a071c0e4845b263e1c5c8f69653142e142c4c590ba88b7042c13f9653107d0d162f88f71068a2aaa07cc10b07020634966809f01f20be61e9920681f3014c1c8838106fa063426b8385039a03e417c931f299e503c27785f9142e201422d42f9831a014c0e6902709de14ac17c8981100a2db219dc1a12075097e1e4871b0a05042e12f833b07260e041be81bd0216027c1c2931f283e11f2285c4d70a563d643eb447d8016142c55c97e9040d0f2e26b8a6d2a29097e0c692cd06760e4c0de810b04be0e7e83b90e7034a468a12fc33b03c6027c1c28381072607041be81c3037a042c0ef8aed0aee51248ea827f22d6142c9788ad5073e32ec8d2410b831a0cec085876b0e2e11f40ed8137263e00ac966805303be078c04f838503860e4c1c091ed299e08c410b862309de097c29595cd08d20f7400683ca8ae71acc8bc447d8b5a1ce4318410b86fa11f40c6833b03b604dc08580530a120de413f8fcf22d642848c280eb008a09140ac91a3027a13bc27b87c7233e56048c8447d8676076c09b80252bd510b645b8f98840f081c69c43d7900a1d4c47a433b88fa347c0c693570676347c1d1847d0ae65c643bf877d1ee207240e3876b07020df40c6800309ae0f5ca48851f0bc610b21ebd7191ee20634284959f09d6524439c9699042e08cc1eb433b88fa347c0c6935708fa15cc7b881c7031a347c1d197190efe1df400c837d013e0cec295840509ae4c7c281852d29221f9c2668ed90e72172219dc47d0ae60cec1c0809f070a20147168e928ae711f41d18d1f013e06341c2857326ae16c231cc7531f49)))) (q (q (ReplayFast.packedGroup 6 0x13440ee907b0d662382176cc8f0cc21d2c330841b030906c6062859f06fe06541c19321094a12bc9c7848b144206c438089a911ae214444482ed186630ec60289b118710bb6380866d30fe0bb4054908b0d5a16c441141b18b3e129406290f3036230f2176cbe5284e30a20d8c41b0cda167c062837f1c160e0c252932121e612bc9c78c8f030b322445f8be718561694439826721162272062c185018a3a2a0c2c4370b3e061425781b105da12e4062801b27c20df41c08e890e0239347068d51042a38ba255c4af2c4d0bb62cf8185095e03142c184aa830b15bc21b82ed018a167c2458e2f1d0e12c40c28e8889631c0483d93331d0a235cbc788510c6e3932255cb990db6589a176c2ed086f03145cc43e7871e22ca176c5830db606c60628c7083070d3c1d140c5818a060c5da4185830a12c20c1c56f018a12ac21b8183030a2dbc5ae82cf17661c040d84185a7aa0f9a0c1c437095603142cf83e116ee106c3368b6f124e248c3b3848b17620bb45d987010faa1dcc0c1818511ae0e044288889167661fc34382670d62227415a86e30b4e16a43d242ed96ee106c33687671a922d745b782ed30621d7c39885ef17561a0c3e9838116751f4e2d28267302112c638884b1120a4b3450a87d289570df421b43e7a59a230465e82ed07cd10de0628b1e87c312bc6a440c58ade0312165c181185903161f080c50b3e391470f82cb0956396c1c08d650d1a10da255c5830db612bcbc784aa8cfb3ad433e498b9d6a262a090ceb502410bce75a82f28f373ad43cd43ab9d6a0eaa316ceb50c59146e75a851a8c3b3ad430e46319d6a18c25fdceb519492fb675a8c9a8c933ad43244b8d9d6a402a4e5ceb513952dfe75a974296e33ad46e14b6d9d6a5c4a591ceb51eb90bd675a82f495cf3ad477d4a9f9d6a2a7a54eceb52d5d017675a805c88833ad422040d79d6a035a544ceb5153929ee75a96d294ef3ad475b4a639d6a49a2051ceb50145289675a963094173ad4b1c499d9d6a289214cceb5053125e675a95228a4b3ad429249139d6a54fa465ceb528251fb675a94ac8eeb3ad4a2c465b9d6a517231eceb51195046675a81188c5f3ad432d44ab9d5e3aac34184378c7634621f0c37d05973264062c56f0b3e160c16586db0956006c1be88eb27aa122c06284bf1b5a141c19883a307020d6c317870107c210dc0c08200886f19bc3368cea84031dd499488cf040234ca1f0cdf307c2336433680ad2ab6492c21b462f9c3a390c72c8d630c4a18bc336868d0c79031600d93d512261fb40c080c51c351fb600d93d512261c044bc8661018a0d9c4ce8e271b92107434282cf0ada1fb4675499d8e02282a062c7012976235c42884d70b0637cc4ce83b3018925e670d8e4106ce19b43ba88d710a261fc0568d14922738747218e59191e1a1448944ab80364f5426b848b095e298c25548eb828a04d41998a7a8957135ca7e84ab09ae118c2c1870112f223ac505c0c515ce52ea4bcce1b1c820d9c3368775119e21b42648a771a2912ae70e8e4312f2323a165c4ab0596167c2458c2f1882325c1b3866d08361c04544877492f33aa434189138c76345a255c4ab2c4e12c611b88c127a20f9a255c59f095612c44bc84af059630bc6318c4119260a0c5e9478d941605f2165c59f05961e34b13848b188219b420d8913180261dc544c8d710a210dc0568bd292273ad426b85090b0623f45128a89098212fc4898331066636b23c6c78d2c4e32f41f388c095db15fc62e478d866a1e343af42cb8b3e12ac25882cb12f2135ca7e8509095e160c544cc4112e2325c649849b89363232531ceb5096212ac512891314430cc41998a8892270dc43f583a302da04d453142cb8b3e122c48982cb1866317c336841b0e021dcc46b8851144210da165c4d11882325c336841b0e021dcc47088d702fe214421b80a90346069c2dd83710595244e25884ab12ce1d7cc18878d0e421cc463184d11882300460c8c8d0cda244a573c8d707665d323c6c78d06e20efc09a8bc0952f2cdc8e98b4e94d729ac62647d597162ed45bb8b990faa2eca535cc4b189e310c4d88c0693a731546058c6918d626c463649a9a9764ccc61d463b830218ea4cec5091c3637cc535849b13a6309ca7e8dfa917f30f46158c6d0b5e317a39fcae7192516c639f85b090af0dc47b788b28fd70dc4514478d86e2279226ac36f09a91b4e1338263177917964d48b23164913561b38bbc859732646208c0115da0b2c60c44719d6a0dc451282d129361cec1ac94ed08e1134e6318c99192e31c462084d10e02204c4704471842e0afc135c395061509a61b78bd282fb04d40be41b5b13e143c54041b1855e2cda062c701297623643ec88cf099221b446a887d11ae222442b885100361c7c4e7812709ae14242c1841b06fa3cac24d85e50fd60d9c0c0978b117e06d40d886d309aa134c133826904d602ac4ce81d90fb61f743d6878d107203142388a968fd71c04a5d88d710a237ec9238cd88bcb1c04a5d88d90fb2235443e85090b06118ca7e85e5184e0d9c0c081b5036202ac4ce81d90fb61b463f5858089371c04a5d88d510fa235c4448661313e28c483d96b52dce011c11c849b0da12a1626a97f893631c04a5d88d510fa1d9434185f7136228c2540c723167123ae38094bb11aa21f446b88890a12) (ReplayFast.packedGroup 6 0x30546098bd50c02168c3b482b104ce1a1c35788b1115e21f48e188f118124c84603841d181517d61c2837f0bea300a3a5d67d0f051a6e77b872f0d351b263ad875f0dfe54322fec0770dad17d61ca838506fe17d42fe8c29259a1cbc36446e38dae1b4e2a980768d9301dcc17469b8e3e4f4c4bf875902ea291a18ccadd018a0c6457045fdacda17d61bf822f0d921a4434d87650ee20e541c8838507060dfc1cc876d056217448fb8c2b17ae24f44a086d3177a088434585f50cde456487b9153100622841b584d502c60c9444a84170e3e5a144fc8c250bde17f4339945124f628944e590e08d931a6c1c2838306fe1b2236bc0c50b351b2661586c9185114c612685308d930ac45eb8661045e2244ba9469b87220e141c1837f05621a6c36f8735184e30b45eb91ed0f06309461486d314251a6e1bf878b0c7e0e141c894f9185918de1c2837f12860e541c8838507060e6431b893b312a1a6c364836512551b2603780730dc61b2436b89e28dc701bc0398ae50daf1c5c3c182c68d93099c110868b0bea200c44a896f12d247b4b4289588d3700644b783670ab20d9c39782670d361cac110868b0bea200c44a85d70bde3c8a34dd895123118de1c2838305621a6c31b892e8d67428418b91588d370e1449d4637b12a24044ae4617a5ba4db42834607932a22a22fad2e9074517c602692f28bcb01dc9e945db841e01b22d8c7692fc916a68f6888e8b3303142cc442d98660e147154261856a098206ed39b085a03722aac7330e22135c44240b5a71e02d41c28b16816b02d41c28b06816b02d41c28b00816b16a405a8019070615642d887ff0aa916c61328c8f056a2404509835b23da2e922d4c37f184e0dfc5a8837f016a2da4592801916d61ffc1c18558816b16a49c78b912c4a2e6c1c180b50af22e222d4c5a92fee19d41bf801929f258941c1835b16ca2d6463c8b4708ae15622d4d7f70cea0dfca7c838306b6156405a85b10b52176c5aa84571685176e55681d7064615e45a245b1959e2d8a05ac37f0e6e4c8426b80b48b5300641c28b1a8b4f168c300889e8adb0c8c5ae43ab866a4b3205ac6910eda1c5c98f97f70cea22143b180b5075515665818385167514c6a248914850b15242ae857126564c7c38b878506b614c4c4283770b0604a4b1282850ab206542d3856d10323f922b6c1950ada37ccc268cd88b4f5994b5689f7017e507c46f456d8302439a2acc1951d0e2a6c873428580ee323c60982851c0e33fc6d097ab1cfd0a1654d8c29179a1d9c1328899105a20ac41787f910ea0a147148e391172362a142c2650b5e02b473282851b3114c6b1285490a6201dc2aac385163114c62b887170f0a4cacb12855d310a0ddc5d98bb1166e2e9c5b78b49169d1436933856f094a107c4c984852cb24834325864f16e2493a285c71f0e660cd438987590ab2291a269d26d071912d62f28b3488ff15442aa850688e31c04a85434d818a152410042e7882a363cc49420184020314150856f09de0dfc29a8c7118c62c7c64b8c1918821344380933311c223540bf887d10ae0b9c600420184020314150856f0ee2134c9c780770706274c21b8c3b191e30a45f28a9b0cda1a6a100c0c504020dfc2c782a10abe13b427784e10ab6141c364834d2cfe060ca2183712a92267439d94ed042d0d363d3837f0ede11c4a2183a3069a221439d85db0bbe11fcb134201818a163c15087710abe15bc277855b0a0e1b24285820124de4e3c41886ef096a56ec4af8e348403325c58f8c41185e1c041b3866d0bea0802285c383192e306458f8c63185e31c45e985f10e020b3c5308a408143035401480a11bf112d623b877e8543157406242918ce60a8430392e10c2e32da130c2610c9e1964298829089630f8c9c892450902191403f863c80271a1c009431986320e8a216c0a10c5d03162b880c483bb00645e741858a160cea062c0c5070a03142cf818503ba10b425c84af29d64e3c1c18b1d162e2c245878b0d16162c1c58187650b4a1a24133866d0832234c48f442d83ba06140628383271e10b421bcb1d162e2c1c58c8b1b15a22c0a216d3d3163a2c645848b0310122c121f3d0c7154107761bf80c4817b02f421641b1952614320c2c185036203140ee83e729d631bc628857f18c10f9e1c1938f06fe0bb66378c9117d230b46458c9505965d7460b40bd8a22143c05e9372830b06c42cf80c5070607740c294eb06fe12e4176870109620f9c21b841d1866307c5ee8367030215b49b444b1988a30d4610821517bd10de17687010afe0f9e6188c1d17b619b4a1342ed989e31b42bf8c5e830b15bc1c1938f2f9a0dfc0c28737248a499420292b6830b274c535841d030a1c044d488cf10da15fc5ad8c1f17ba30cc36b9368830b1d946478661030907760d8859f018a4e3c9e9966d06fe06540ee84bb096a259c3f9875f0e1e4be471a41ddacda1cbc3b697cd27ce203c3cd893f07cd06c62cf80c5264243cc9c7838306fe06c463784af059632540ee8e691a9637fc736975d1b99077616584a509a2077441788752d6230fa0eec2cb095e261c6488c1717d25d7461641b1818a167c99090f3095e4e3c4e980c50b3e0dfc7058383264243cc25284af271e122c0d882ed086e07743be8c1b180a30e4bf38bd8886f382c176843703ba41ec62d44378e02)) (q (ReplayFast.packedGroup 6 0x1e7411a84028373080ca0e9092818f080c849804d0a6a03140b580c703724ac2063c72d0406424c0268535018a164c0638fbf0e6a4f441a981bf200d1cd6866917907fa160c82f8581821e4b0a063d0cd0406424c0268535018a164c8bc8583294a401c1f2846b0126031c3da88330b011cb61019093009a14d4062859322f20ff42c1872d01fa5294803846b0e6a4334361c6c3085602fa39ac11b012e06e40c9472d8406424c0268535018a05ac39681bf27a24ac4005472d8406424c0268535018a3efc803835300160ef608d81b9274d0d4e1019093009a14d4062859322f211ac1fe8583138213dc8669171085e1b0a101c5830272080c880917d06a645e42c7917b0a220ef4062804b003a17c4ab5894d1f7e04a40d6833722d50ef6101917d06a645e42c7917b0a2203142f8890c86a70d4c8bd83fd077a401c101917d0b06031402891750a26528caab435386a617d6277917c877b012c1de83528943579c22ac4f722e10ef6101917d09de03121a9c203220203c42c1905f021a0d4c0fc958286a7417c0868203220203c42c183bd22f60d4c0ce958286a7529410190cd021a440407885832b06080c8be84a10a3245d42038509220204e42c18f27035645ac2fa833706a6532c22a90c7119517d609481948943080c88080f102ae160caf988a8877b080c24585350b3d080e2c1872d22f2080c866811122fa16448bd851107fa555a101d17d040645c439691790b06164427b917b20be14441fe89ba869f0d3c8b543b7872e459a101c3b720be055439691790dd6160c39a8203294a3efc827917d0b2217d48bd42038e5a45e41db905f02aa1cd437583f7007201142c183e50942218442e885b046a1eec41d90c9077a0b74101948d22651cd6231961b08d6401a1dbc72d22f21bac1fb85830dc6401c1f2846b076d1bae215842f0dd51cb62c9917c8dd75d247df46e3822a06ec94046b3a81e401a33ec7dd0f72513a31dc3fb22fd18dea5290068c2f2a7433994548bfb0f944fd45f58a223b9a2d5c78b2c4d145e11d940089f73e7c2c38fe088471a1c2fb89732ea50f4634c925b0c5e496481e436b83ce079404543478d7a168219ec5530e660d1c56f86e5118a1d7c19e86c7097e13044b3433d87a2154c1a3875f04b21ccc56f86e5118a0cf40628dad06d50f462a983d087a7309c0c08b16868f205439983470de260c453e84d70e221ccc2a98173139d0f462f888a2868f12e41a3438b8d220abc438436b8ebe0e842d0434b87a2150218cc08f008603a4019896b2bf90bb620a97d901150abe18c85f50c6e0e541c8838507060dfc1cc82b1055e4e3c8fb82ed06d60e2c966926d0c7e53e41a5436ba71e0ac4b36979906970dac1a5438ba71e0ac41e98a45029e0fac1c5880f2b461b5c28b836b00ee24045f2438b948a0f4c9c784fb08461cbc00c87110eb60dac03b86b30dd50bb69c783190bea0e541c2838306fe0e2c2d592cd24da18fc9f582b105da0d2a2d5c38b271e0abc18c85f50c6e0e441c2838307320ac42fe95a30b561b5a2fed38f05620f4c52284fb084600649e985ab80ee2f946438bcd0b563242211d38f0ad218ec4028c7717c22f1c3ff8c7487174e3c18c85f507220e141c1837f056259b4bcc834b084613541c54517859e1da462d8c8917962fe439683230e0a53541ae90951e5246044158517117912b680183171fdd0bb617382ed16390b9e1b3836516010abe1c182af07a60abc1c18385072a18dc2fa83190c2e4c841c8837f07320b9c3c6979906d60ac49c7834a85cf18dc1578383070a0e542fa83190c2e0e441bf82b102ea0b9a211cb0106ca2c721a5c2cf08464a2c46d834b1202322464598a117950d2e5f38be931422eda173c2cf0eda4e3c7c489910dbe1bbc3c1830d15f60dac211928b11b60b9c4808be727822fa2173cc892782322a157c63707320d2c157854730450abe1a586370a0e0e0c1c283950bea0c6430b82cf07220e64256869d1f120b9c36f88050f0631e463d8bc70e020aba1a5c3852642053c18c85f507060d2c9908077073218dc2fe8383070a0e542fa83190c2e1a741c8837f0dc631546328c6d262614dc33e918b233e0c5c65a853122bd1b8e7c49321073218dc2fe8383070a0e542fa83190c2e1cd43718c5f0af231e2371c6e3030202d421b46e38dc65d745f0857917b91b8e62d857918e90d2e1588be504ce3e2439a8c870d16088491c880118d62c648e8834a8c2f4c8416782b10e5e006438886170fe601dc6488bcd17ca0d944808c87055e23e43838c808d37152436b467d8eda533c33e81950b7602d231dcc8f18f201dc40244b584fe12d22a3c55f0ab6141a18cc5f5070a0e0c31d8319181630543808bd504ce238c58343198c7617d431b839507220e141c183990a8e0c6460986e318190c6616282c31dee1a6c18c82251ada4fc469845478e5e18ec2fa839507220e141c183990ec6151c9378c128a8f160c397807721e6151a3b1c3850cbf4c84c37454785624f4c3ad875f0dfe17bc2a38c0d261a0d8492186871a3518ee31d8391070a1d2c60b463b870a18ec00c8c168c770e141c8863b2b46305a2fed3210bf918ee1c28c130bea0e0c32f8d311bb21a1c50e80b5198e18ec6e8465f870a304c1c183910bea1d8c32f8767070a305a3b1c763182e1d9e8f68c0e8ec7) (q (ReplayFast.packedGroup 6 0x16248bc964b1f7e07e433e921a807b0184866803d02361efa030c2032202031c048806107260df48b5931f165d0246101910106a6424c08881a302b201140488061046a0b7c284813d0f861f1c3dc831922f6070c1c9916b131a417c28784f322f245c41f2960885bf024403082df22f60c662c2917d089a45e216fc2032202031c1c9838522d62e8c0d2878a84070244030820304bb11348be42038406401c00481a302c60244030817f046a031c8bc946100b21424329917d1f4211440dd84ef10d245ec8b685408407529404841bb889a11448bc85ad22e10246030842b02fe068c7df8091220217340b1965111ed02460e18fbf012200cc030842b034608d4004900701c206ec880835321260564101879d0f521d9c058420386a6424c0ac80e1010a0204044820322f20ffc8bf8669229a0c5c23595f88407080c8b8844522f9080e16f863a8377401c0048fbf00c210ac0bf803d034608d40408089018e058c96d8aab2a9624cc231849122f21b2c33b897b07d653ac7c7406182fe068c0408089018e06ec80383b92202058c12e84c5017e118c7df85cd2bba080c3d7858722fa45ec277806084bb44040b1817f046a02048bc825d017e44047df85cd06310ee60dd9007001205fc1dc941f1f7d0ee60d183b90a1e45e21dcc0e1015200cc0d183532126056411a825d0f1e1eb42358db084bb0fdc1fe876322e106ee0dd81c3220106ee01e80c711de45e40d18235010a02040398589281e05fc96d8163018e23bc7df904f006645e4aa581d3122210bc3ef95fd16e645c424b917f1eb218645ce4061a0be043ca47403da2ea01840dd90cd007a44040d18353212604440f687c70f6609747df917d12da1d4c803960122f109768be81bb219a00cc0d19175007a44041a99093022207b43e3815904ba143c827425d809208d41dc927883db0d4c84981591e2500f611a81a322ea06ec86681ed1f7e4b6c8be80e90066012412e917f04ae44cc01e83b987e60fbc8bd84eb22e100f6074803302c657f493c85870f7a45ec01e873484bb068c0b18049046a0fd493d41ed80c2020405f41bba2fa071c0309175010251040dd81bd220106ee7df80e90066424c0d182350a320724803846f2bba1ec43e28a7f09ce1aca030d17d22ea01240d1823500c23efc01981bb22020d4c849815903da45e482783f10f1e06f43d690cd2c02082a0f6c1a3037644041a9909302b201847df842b22ea11148b881ed01c2082e0e19006837701847df842b22ea068c11a816301d206ec8bc844513b645c20ddc0e9006645d402483f11da216244304061885645d40d1844d08a245e48b880612202058c07881ec80c345d41d381a306a6424c0ac8ed103da0f940dd8061219907b611a89da83470214040808922ce2b1412a825d229a44cc8bf81ed072e44043ad83fb034645e410591750c0a10ac8be845122e23f641d383b9107a20dc3f88841293256a414484632ac62c82302d17904ba0fec12a9133010202240428ac5229a45f411a808128824334302816502ba1ace39a917a8c0b03c401b80470f1e1eb4b0086b284171d6c04080bf22ce095412e875b22fa45fc105845130ad082e8b3825d0eb60fec12a9133006e02040448085158a453402383972202068c8bc80f1046a18143cc87e504160b7400d927a8c0b055c0b2815d212645ec42c905e83471d6c04480c703461e048be41a3a2ce1d6c42a8089018e0e5c88081a3143245f20d1c46304aa09747ec917107f644cc01b808101120214562914d008e45fc11a80c70d4a2344a2081a3281e433480394310f6220d4422879d2b5218140ab816522ea1cf48498ce122f50fee8bf80c707fe0fec1fa917922e245d43c98af907522af23add167072e1d6c3c6cfbf220207e42e681ad2b6e45aa3add167072e44047df80e904aa44cc01b808101120214562914d008e09748bf82350eb645ec3c683fb262a45c23c6c23522ce02040448085158a45340238255226600dc1cb91011f7e03a493d910102ca05748bd878b8bea417a3adc1650802161cafe472d8a220502287c72d0a1e3efa396c085018e4c5c3968353212605640428089020a1d6c8bf82570cd244cc8a68317037a4334088813b0f922094490905f09ee45f23adc32b072645ac0d3875b08021d8e98a917a8e5b45c416f917f0e5a1d8c0de90cd0ecf069c361476387f60cac3adc3532126056411a81110122070c8038f4712121f1c3e887ad027a06242bf95dc8e6b13bc82f472d810a031c98b42df810a031c98b835321260b7c088832b837a433216fc3532126021404481050cd2453418b82572266056411a813b0f92209419582df0d870e4c8b5450f8ea645f2201c2dd00350d4e1c9804d193a07040b5905f039e226c8b3916b077a43340a4802d004a39d417081a51609080e0718baf21d507862098668818f031c8be41b9849233f20d1c0e901c61acc7df40c7818e45ec2a482032126031c8bd85910b1e45e4277905f0346401cad08fa70b0644040788da52199068e8808203212605bc0ce95d7219906760ae819d0ca5031e1019093009a14d40628593018e142428791752a72080c8498d2b219a45e41fe858320be05840d18fbf01fa5294803846b0d85068e01a8203212634ac866917902d6413c0d181b903c206fc004900708d650c4aef87b122e2) (ReplayFast.packedGroup 6 0x14d48be803d21260104274852d0e6e31f2020d17d039e417c7d381f92c9601048bc403d839e00dc9e8905f1f4e07e40d5811b069e16f201bc0c71e4e002c8808037200e010c849804502ae00f48bd80b11f7e00cc074805722f20244866809d22fa161c28880af11de266c3a3844b087a111434a91710c5e0fe4152870d0a821e3443487f724f102be01e917b0086002c8808587018e14ac02c4091806e401c02b9179001644040588fbf01d202bc685803d22f6010c8498157018e04440cf88f7085623bc8ba8f1f2b2d015e01e917b0086424c02b80912199015e01e917b07fa002c880858b01623efc07480432126031c288870d0f1a058c02b9166816300f48bd800b220202c48bc858b018102c601b9007016200f48bd80432126144c8ba80c704ba23ba060c0c7018202c601b9007281e02c43e5886b0f8e00f48bd800b2202010c8498157008a45f40dd858700d21502058c037200e03d40219093001644044a8931d219902be01b9007015e02543ee803d22f6002c88080432126055c8be956b22f203c4b0240af8f861f7401e917b00164404021909302ae3efc07480af22ce02c42e680570e5902c600591010086424c0ab81d0815f002c8808fbf01d21f74021909302ae1e340e8403d801644040579461006e401c01e801702ea05ec8b3905f006e401c0059101018e07248668fa722fa02c4477842b089a3efc07488f71a1604aa058c037200e03ec0219093007a3c9c8ba851911523b5c3e482dd05c61fc489995af043208440f9914d1a0e009c0f58317044e16dc7d582890b8211d406c40af8086424c01b9007007a031c79380b122f2005c0ba817b20be459c0579579062e4534154811f115214648ba411f81f623bc4cd84790cee3d3a057d05f006e401c00591010f821f6c08f80e9015d047e0219093006e401c00591012bf6072486640b1806e401c0e48043212617d482f810d001644040788fa72b0502be7df80952ad645f2021c0370396401a01bc0370a12002c88080af22fa13bc82f804301c602c47f59092816302bc01b8509001644048be84ef20be010c071852109d645d48b8846f07de24943f08d34806f02bc01b90cd01623a6484940b1815e002c880917d09de417c086804301c6061c69440af801644048bd81650086031c2c390eb0fbe4aac05783fd023d02be0059101008645ec0b2858721d61f7c95587dd1a161f6c3d68037219a45f407180c71e4a3c848bc964b1f7e023c05880af1206577433882630d1a229c1fc811f8a8203062848058808700dc8668043038e424a021c01b0e3e002c880917d006e433407180c1018e3c9c09c804322ce1e3404b964b22f2047c8bd84ef20be06ac8b583371656162453d91750a3e016208fc037219a002c880917d0086459c3c6964b22f2055c07180c70b160ff402c85090695010e005910102ae006c16e917d006e43340718043018e015c08f84ef22f6058c8bc964b1f7e06b48b58307155260d4ac0845482c7055c2c583fd00b21424aaa8140823f00dc866805700360b7482f89952af1015e18e81390036002c880917d007a3c9c18b914d00ae07e411582a305560f2ca65405780361c7c005910122fa031c277917b0b0e016411b852b18f24c44afa8057050e13dc0f89298806f0304005817f039a00dc08f800b2202038c8be811302d2002c88084ef09ee45ec8b8814d0b0e0fe4284870c806f047c005910101c6010c063917d03a6058c10584ef09ee44cc8b3805922f622ac8b88037048214241fc8054823f05fc005910101c6417c7d3811f030f1ee4095c7dd1a69047e82f800b220205740bf8fa70ff6002c880905f02fe3e9c0718d3520be002c880815d02fe3e9c095800b02fe3e9c049905f021e1f6c3e68189083a047c0c382670fba342c34684632202031c7928f21033a11bc8bc917522fa11f47df88f72ade19c491994d4823f002c08f817f018207320b1c00b2202006c0d0830122d5047e0059101145a1eb43ed8f2703da54e4284816322ce245c08f917b02ca161c875891d034245aa08fc11309ea047c2a1888482c7058c2fa917a82c7002c88087ad0fb6058c3d892ab02fe161c8be90eb0a8217341fe875322f107b60059101145a1eb43ed817f01c607b2105c00b220213bc42741eda0be3e9c69a41d382fe002c880801b1f420684183916a8347006c5d8400b841606f486681a322f605e41a99093007a031c0e985090a3245d402884071e1257dc06f80590af215f48be87ef09de002a0e9c0c1037a068c8bd81d308221034203857283a700f42b381bd06a6424c866811100a245d423781d30f8e07b41db41d38f66211caee9601145e3efc8bc885522e1068e1a99093037a43340489179020a14440ed811106ea1f1c4238535007a0e4c8b5917d0386401c0d1840b080a45c48ba846f145d068e04587530be224340d38fbe812314442c289d880c307c4afa403d8122417c0d1803d22f6059c03090cd037a071c0e49101212645f480385110b0e038c02084e722f21f04b2587db03f2074a048c03d22f601848668235037a071c0e49101212645f480385110b0e13dc071917107f2270a01ec03d00c20caa01ec0850112031c8be84ef20be00f484980910ad233bc101c50900360b7430340918a9a440403090cd007a424c0d1917d09de417c0b180c700b2))))) (q (q (q (ReplayFast.packedGroup 6 0x7400981370319004e0d5806f003a02e47b881ab00de007405c8a1103260ddc0d581910916002c028804d09de004c0f88963125614ac4a681f90ade253c141894483f3002c038806f00a2012c039807509961334c4d89768027002c0d5894314be263c5348381002627220c9c1ab00de007405c85ba8323002c0d5807100de007c00e804b009a01cc0e6896306f624bc0c8813706e202e449582c70f2d06460d5806f003a063205ec5bf1531002e0058583032606440d5807100de0144026807300ea02f42ca852b03db1b6c4bb40bd8016064c028804b239a16fc0f18946808707b44a6400b83260e4c0c98397017a064403881ab00de064c0f4804f009601341cc837d0086002c537836703f2506c850903322b1064e105801d003e08ac0c9425180a2012c2df422b8416089e038806f00e601d41be8878841707c40c8807100de01cc03a897683e3013402581cc832306ac0c8858329d6014402591cd035f07c41c482da832301c40378191070a07a20c8d8970be2012c0268191039a06bc04e8579129d064600f801d06fe0e140c841d780b202720c6c0b91ee102f60d5807100de014400f801d004201cc03a80bd06f6063400c83732fee4cb43c18137003602e436f86e730ce18a40c983590bf262aa0c6c0bd06fe2bfa05ec0bd0032063205ec0bd031b25bc1c28afe817b5fdc10581ab017a25f44dc898f131226bc4c1989506be0c8c0eb89a4817b5fdc00e806f0172063411389ed059a02f2113d7f700de007405c818d059e02f6bfb81ab00de007405c818d04ca0d8c0108073042209cc00f801b032201c409b86750ed6014402680750bf20e341a198950d2229d441686290efe18bc9ba91ed0e2a5c44245843d09a60e4c2758433017a10b20c6c07300e20cfc0d5801f003a006c0c88137144629944f983231ee20e4c0c6420b87060a240e841af809601340d741f9809e01348509159062e46120f8c947129e15fc4a641ed80a201345a641d3856a26e20e8c07100de01cc03a8977070227a20ddc2b5006d06be0e6894c835724a41c288ec819b51bc9d884ff0a521c6c7ac40318e561e8200bd78f27ee105492d82510e721a64b7884d72f1205bc045801709025a5406689fe802f135cbc4816f27ee153439c86992de2105492d8251011612cc254801727ea52bc6a7871b084a109c4428897030e00c416b88e6834b1c9c463419f8de61b949fb925b0d325b444b2841f0cf6122431782a507a1008e0118029005a00bc139811a833b5f2c3bb41878e3e1714442418386ce5f2ca5e41638cf65a720a5cb2d16ae1ffc5c8401386de004a0a0c52b14da135cbcb93808257091412486ae823f438c8cd83450342507c88a411b8ed619d453b40c7a71e4c8438140c18a9a01da04ec09d1626030463d80c718460d9c08d8be104fa303208dc38318f9031e1bf8c7c818331f404e8b1306fe4c7c5e38c23181a0e0c61b8a0517c102c62359010813b31f41c18be1013a0dfc611409d98ee31f46068b13178e0274bdc928b11b602c42f782af18fa31dc5898bc7013a1a4453a86c118f619cc97b8c72816331dc63e8c0d16262f1c04e97b9105a4a244fc938f18e902be1b882d1205d02761b4836f17ee5fdc63d409180b22c4a047c16b03824f440a482d50619015e36f84fc8087010c038807500e601bcc6b4043808640341c78043201a015c7fc8f63202206b41ca803704f223ca02bc043072e4032021c057009e01342568fef02b2010c3e481408087010c027804d095a400c11d8fef02b25632021c02100e60b7402182111ff9010e16e804280af014480b804d0a323fba021c071003e2832020caf90d26220a01ecd8f309d00de01e91010d8600f488080c7006e015c82f806301ee401c0b8931722f2037c85a8fbf06a6424c020917b02b60d6c02181a722fa433427b91710dd61614288846b1dcd010e0638037007a440402b905f216a3efc03180f7200e023c020917b02e24c5c8bc83fd00660d4c849815b162641ac4b5917d01220c0c8b387f7049207c48bf80430f5e342c2504091807a4404063803702e24ed41364057807a44040638037008245ec1a9909300ae45ac0488fbf035e2c4c04e82e1076d02760938b051dae279429b8b1a812300dc01e9101018e0bfc8b3805722d60b8407e812701220c24582931d034a4332048c037007a440406382ff22ce0d4c849805722d6024418b914d1e4e5124914838305462c7c0d2917d219a0f2cba44091821a2a3c3a087c280af00f41c991008087023cad68a2b22ea0a246794041807a440401b80c702f245f40f480fd1f7e13bc82f8041035e1b0a020c03d22020e4c01e910106a6424c0bc8037018e498c67781e901fa3efc07b9007262e45e4020916722d641ac170890f1e1a1eac8a685c71631010601e8397220100f602090cd007a45ec01b804328c6424a021c03d22f645f4277905f00ae3efc07480430cfa34d202bd17d008601048668037018e592c8bc85891625010e02090cd007a45ec01b80c722fa13bc82f81f90356592ca52916b22f2401c2358589188e222c63b80030e3a1d0a020c04301d2038c0204043a2fa00f48bd84ef1e22417a020c6371f7d00f60e78037007a142428890932d2601047d381f90296060c50b4041806e161c0638b12807b161c06380371626031c2c3803718ae) (ReplayFast.packedGroup 6 0x54c01080b705761d54243448d882612a4010418d8cf61c6c1e4952d26625c54a52848d18fe0632246c3c90cf65c54a52933118fe0f2433d971523aa08340a9871b2a5a4cc401098d9016e0aec02684870e922a7c1d144878cf65c5445d816282a719ec38d83c92a5a054cb3593f3091a0aacc6c846c82a7121c27785750cf61c6c1e4952d26624754215848f082612a4226862b009600840a9813502d205c437c95af092e1dbc7728379292212d479c8eff1e5a3c547998ef31d8208ec1fc8932892f475499884130cf61c6c1e4952d0952008409a84911f76499c2aa83688923107c3b6869d0c59123e1e491d50cf61c6ca969715091a09b4998848f01fe03f418183070745123ea5295d50901123603f8135138a02e2243c67b0e360f24a969331083e117c93f8cf1020202e420998d7004e18ac2b196ff026a13fa23fc73724c911ee76e8f4309ee3d4a039c25300e50106224840b0202010430b8af888eb1124a0f40cd89ae033215cd597090e144c15c432181c60c82239c509255615020fbc3a92c825254afa85e103ee11cc31744618816041c01f44558b222a8a225c24d00e511065d08437870a0272219c1e3063110a62bb84fe87eb4904539435386a6568c7c7435386a602d47c7435386a60fd406280b503c62c7a1fac0b50a9235221a9c01908521a141a980b506e60ddc9ba8bb308662c9459f83f516cd10ce20c86850cc61da459b8b4f174e09942d196c30ad510a61fd8b8486a7123c5c2835306fe2d7a1a9c48f170a0e0c2ac8b53271e2df4214842b140e20245a08ad106a62e02214c48f1706123c05a8b84884f03c42328004884b2e645b792f711aa1c1c2d1876509a218845ae441797160fee1c2831a87eb1c14300820514b50f962c980c487a3005ca7e43cb8a1a589a16cc4db05b222121b4c3690e850546b4993bd02a2053c37b850109fe00b404393b287732f5c1dbc3851a71067e34b876d0e720f8c00b89ff248a067c258438980a649921c3c68704ce169a1b5c2010b410da600d8ba286a71b4c9e9434f86c602b48d28fcf091a02fa1a6c601103d0d1605a8bb286872dd405a8b76802f0f8c00b42238aba1cc4309822330610c6e0638b1e830f1ccc46084d70e224b340b989a2818f0c6c5879321161a031c0c3809c818f53ac58c93210e6e135c9c78b17016a2c74932854927a25c2c35080c7079a2c6c38f8a81160a224c3c894b686374e3c58b85a5016a2c743b28729068a2c64b368b1b0e022c1c1c183430ab208843458b1109a20c6a1a2d38f0706299c35280b521e610da1a1cb07059e0dfc58441878af62c42001c003030d0bb600182ec867f000c2a3433780061a6a195c00306d5046e001811a863b000c2cc431980061b5a184c00306990bfe001850a8523000c14842e5800611fa100c0030401031600180c48543000c15042e3800622da170c00310510b7e001898085b7000c55242bb800616e2155c00319610a9600185568547000c2b3428180060a02145c0030c310a1e0018caa8507000c15d427d8006241a139c0031ce909760018ea684a3000c575422b8006228a114c0031309089e00182e48447000c48d405d80060172105c003152907e6001822883e3000cafb41ef800627320f6c0031dc1074e0018a4683a3000c77b41af80063bc20d5c0031dd9065e0018db48327000c6d64191800633420c6c00308f506160018bc08257000c57e40bd80062bda059c00315dd022e0018ae880eb000c56e407380062b5a038c003114901be001850680a3000c569404f80062b32026c0031591012e00192168043000c045401f8006259a00ec00309ee04cc55840138026305c1bf93211806302405a931f180a302c1418bba80271d9449a89390d3a4e3c6088013266a3052009c7010cc21dcc46a887d11ae222494485a50d0617dc518989f0e465ad4b73800b02561ab40b384172cce22743d1828b03de088a005c6830bee2ce4a8286ac8007000c0d5807100de01cc03a800b03da06ac001800b009601440098481035d002e00e83850016000c00e80770b06004c038806f03d2201200ec04b00a2004c24089988017012c02880130902002c05e4003800600744a3801304a1007600984288007000c0f1804b009a089c0e640039342004c0058051003e0074010804b009e02cc2f88003017b16fc546404f817a06140d5807100de01cc03a804f10f20cea027c013009601440278481031a16fc548418d835606142f88a3f09de320a0c2c1850e3e01c4037807300ea0b440c884d7151225dc005871f05a201c400f81ab09ae2a243b79613017a004c028804b009a12041c386a30326063457a41938ede004c0378051009a559c9ca842b0796110436e4191817a06ac038806f00e601d4c6b810a830b004c0d58051003e0074010804b003602cc2df8946809f02f400581ab00de0144027801d004201cc03a871729f24c8c8f6863f0176118410989ad030a06440cb8ba900361d3c4b141918e2e01443c2804d031b13bc2954185803a06ac0378717264602ec05e85bb00e201bc039807510f102f6009804b00a201c403781e909020e1405e4043830a0a5a009c013003e007452c8a0f0027004c038806f008607a41c28399006e002c0e881d315e1010e00981ab00a201342c185950b2614ac36d8042802706ac038806f003e)) (q (ReplayFast.packedGroup 6 0x468a02acd3b21b5002688680550e160022007c1530041002600280c9233e42848868157234600248cd84f70ea646447e783f901d20d2a004c0052142467c064815701e20ff41a5400580120014032800f00d65a4c18c805880d7003c0328005001201ac021859f03ad01ae0078009063201940028090801f01940028009221a003ca9c8e9920da3c1486d4065801244348d18587233e16248cd8411000a160c0b784ef20da057427585c919b61c440df8f411d32053447490db005a1fb43a6948b2b7a46948c287bd0372465a024c0f1021e466a007c00500123a6441040058092467c004910d02ca14242c3800f23220fe42a092ab0fbe00148cd80f103b100160028101017e0014024800f089a134c27f400580124434024919f0b0e05840b28509001e46441fc854110c61eb4002919700d63f3c0748b9f2336019423c80fb16f64ce42dd406580d60ea2007c009221a01248cf858702c21424035800f085601948cd8449088a2bd4220406582ca03c4773400f80124434024919f02ca161c284806523360ff42a0800f10c50196002919700124434024919f02ca161c0b088ef2022003c3ed886321d6010c24384f715e9003e004910d0092467c2c3850900d61b42002c009221a01248cf81650b0e0584284806b079a0fcc2a0886310ca21046858a2f07aa46440078065233604c4002890518f104c6886842b089211147e78af512a90016032919b0a1201248cf83f300d6002488681650b0e1504431884107aa0e94517919107b621a4098800501d2038c7e7940f202104c611a85ff049211848d280372b6608fc89f40658a1201ac024919f07e6002488681650b0e1504431884107b61744517919110d2217c1e692191e8203c421384a3046a17ec35291a50aaa471a024c009221a0194004910d0092466c2c480f102be14848cb81610a1201ac2208821026240444928866826307149e894a502150126004910d026206fc024413180124434032c15d0ea101260af8521232e012428e85230a1201ac0048f41234613bc27584ed20da010c8c885c9110a28bc42188410f7220e43c78131077608d403282dd0b66513489f415f8a42465c1f7815e837f03a42478fce82c300240b085490b3d058600481608227163c8d1410f81d2038c0898fcf1e164042035c06b0012043c0b0c4a12345043e004806b08c6466c2cf8465050501ae087806b00b20584035c06b0012443404e8589233605ae021831a821f0024886810f02d6467c2c3809c82d7043c2318f410a42465c232846f2336404420880d6821f043c0b0c06b20da118c004910d0b12161c8cd91a3233e10443c084b11f9e40440e287e30d4e436a087c50900d600248868161233e05ac8cd846b021e40440e2833a82d701ac004804308810586035906d08c6002488685210962465c8088465038a466c86d833b02263692035c70b00d6014a089cf4101de03a4071916b1f9e4044a079563087e113c14c410f81e20ff4386406ba7a201ac8cd846b03964042035c009063254e4035871f09ae14248cf8f41021e465c293852512262fb417b8c792e6627741d1410f80d61104004910d02ca4f441f9846f0a82404495581c50fbe12442dd406b8012443402ac587234613bc8cf4009821e466c004805508d6290c808405580124f447a080091382436c089806b233e043c8cd83fd0b0a133428481bf2022039ca1887b1106a4aac8d184f92a6213dc8c885412bc6059c8cb918505ee1492004c00902d641b4a5283bc8013043c8cd80092022039c035919f20da058401a810f23360ff42c284cd0a120e5c1cc9185006e091402a43bda0ca12a20b5c06b099a14248cf810f23360ff42c2906d077a160486d410f993a137486d81f300d6467c8368161021e468c233812d08821eec0b5418988f2465a0b5c4dd21b607cc0b593170ea606fc7e78189202113760f98105146d134e029871f270113360e0941c88cf1d4c832418981261ec43e795dd0af60622120c58500b101ae03581478b22468a035c16b099a01ac1208147262d09060b581c1029101ae1de90db099a14848cb8509233601ac0df901108ce057e8c884eb234501ae2668521232e466c23283f10092148c2848f4125764f4408e906d006a0e6401b80f30eea46445178849072e4614120815f00d513360e093bc899703dc55144b188c611bc141d88f232d09068c2823b048a09048ac916b050644fa254c3bd21b509268c28241049244fa250c58f0189125e0ac941a89230764247c0f101c6468c8cd956d2021121e8d18509233e121c2a087532619121e1fe87532335120602797028493461411d824922b21a048d243a9abba404214dc3f307f2465c1d491908507094c14d950683e7164c8d1418d8036359a0a9c3312fa60c2a07ac3c901ea22ec9f940f5a662054c38d83c9031a1bcc28184150c9619eca96841f0c56158c24680212e2a03d4242418d83e60634043807f266219ec38d83c92a5a1204315828302a6158c4464481a7e64e5450541f3831a021c0a9867b0e360f24a969267266247540f98491141618acac38368831b054c33d871b079254b499891d5091a5c54a52818d03e60f0437c8a0b004e02e426e95872bde120215dca97176906361e4867b26621c6ca96848d2e2a52948ea820d031a31fc1e4867b26621c6ca96848d2e2a) (q (ReplayFast.packedGroup 6 0x3d1c194801b1036461202dc035202200548cf80052142002483683f3137901562318035202200548cf800521420024836810d01920dd48d187c70f6657743a98fce806b01242c18015233e3d042c2919b00c200d41f683f30312035a01ac015233e01242c2919b00c203ec2c3910d000a0324850800920da04340aa8035008a01942318479232e0154517919100b61e3c3e0837480ab005400280c9233e4284004906d021a055401a8045108621043dc8863025a04bc2a28055230a0ca43c74065801241b400290a12c3650ec86d906519d9018600a919f000a0324850800920da04340aa83750f861ee4b3884030259016e205805a80870014850800920da04340aa80430259016e11a824902ee0082024c015000a03240248015233e0014850800920da0434021955680ab0e5c0354043802a467c00290a1001241b4086815507fa0fe420083f30536466c8c891a5232e010c16d918500aa04fc3e187b900b64bc4864405bab6634f4222830480ab00148508f41062e07dc8ac404980ca005400280c8802b0014850800920da043400a858300aa4434024958300b601848cb405b802a01540048043233620fc02d8069221a01242c18005214241b4086815508ca1464595813d20221f1ca07885f2bfd01860048055067620fcb29805b006e08e4123823f22b24694030913e80b7005402a910d0092160c00290a1001241b40aa8035008a01c4021919b00b61e743ef8ad480e3005402a910d0092160c00290a1001241b40aa8035008a57f402d81132335016e00a8055221a01242c1800521420024836810d07ee4644ac18055001213ac14b4055828e005600290a1001241b40868155002a466c03890db00e602742c4910d00aa04b4526906480ab00548cd8005214201cc04e8589221a02440bc800920da1edc3de87c11152142428c857d232e101c2b4805b00aa2fc48798c0080e70014850807121b600548cd800920da04340aa8073221a05e4048801b025a33b4abb87b70f7a142428c87ad232e101c2b4805b230a0c5c8ac81c3089617f4808409182f2001485080152336002483682dd2192181c3db87bd0a1214643e091972af2101c2b4805b230a35cc18b80e880e300548cd800920da0014850807100e606f48864073821a03c42c495830406075a038c015233601c48868589013901c6265801523360014850800920da04340aa901108d602742c4910d234605e451c84551f9e4ed408195dd0f621ebc27587bb1a16464409795a507ee10bc16e948d04f501ae00494a5107d016e00290a1001241b40aa8035008a01c43aa8037234a03cc1ff882680ab0b7400290a1001241b40aa8035008a46149788073006e03cc12292792c120ffc8c889fd2349005600a8055000a4284004906d0882016c8868179020a07a467683851595016e00a90db23461d4c7e78055000a4284004906d021a05540968f010f6e10ac3d6849d00b5015686d800920da119c1cf40158012015400a850900cb0024836800519da428202dc41119f6130c2f38fcf08c60ea200ac009002a0156021817900d500568d18015020a06f422a4015a3460244b258fcf000a4284004906d021a055400a8055232e15e42be812d0f6e1eb4aee901108f22de202ad10d000a428400489bf20d90056886800521420024836810d0a320c4caa240098012005486d8055233605c4035800900aa07cc8cd4015800a4284088800900aa466c082806502e2005402d95d10b2a104455184970042007c09d9185062e45641c2824b158e05b41b4405b800a4284058919e802b1f244128015233e002402a919b020a05c42088021046a00148508595092e0194ae887110e7a3d04551801f230a0cb4197831705ba456457383810e6208c200ac00900aa466c0b880152022468c0e18156802b00148508111001201548cd809301da016c07080e51f9e45ac00a84752321005602a919b001205c40c291a50f9220943e18005214200548ac810f232e10140389185062e5972087c5d3057100560048055233604140b88005214201147a08dbb049a10148cb83a7057200542e881eb045a0a7414a865b2cc903b604980052142056c3e387b30f8604440048055233604140b880452afe0a24076916b030a4694ac5913f04a6008420584052322465c01c83a7057208f400a85d122b207ac11640ed800a42840ad87b3001201548cd810502e20114ad5915903c2469420082472b023d1c8c888551f9d03a690a915880ab1c2c02a40b181920dd202ad19f0b0a467c1fe8005214201548d1806509de467c058824109de0014064800902e202c40f480f7202213dc8c890b51f9e001485084ef233e056c08740b1800a428400484ef233e056c27b91910dc615bc06490112e92043c7e74065801205c400290a10a1201948c8870b233e056c07498150e3e4e04b0b8fcf0262055c8cd80ed02ba160c37180b1173d0576004817101d2019438598150e3e4e0409881572336585c7e780052142467c0ad91910a1207a407b810f2021055e2c99316826300240de80e8821f03842c2846b173d03a603291910e16467c1fc80052142436c69d85090e16467c00290a121b604441ba87c70a5601948c883f902b600240b880450b0616148d1919b262e10141518753046a3f3c4858f4722d64044037899a80d706f498b406589ee) (ReplayFast.packedGroup 6 0x2e5c2b7844101822e5438093db11aa21f446b88890cde2e645c98177170e05845bc83850706067c0a5855882c35b3c0b097c682ef47f447881618bde4cc45c740c18aea057c5cb8b990ade1cbc3888b2d08820e0cb36855917261a1c15a80c10d9200dc3898757074259141cd93cd1515057e1fd815f0682061456d876f02c22cdc0c4855502ee2e2a0c4c56f08822ecc38093db11ae4a241bd855916ba2b2c5c588fd175627e42f79331315906162b7844107f606142bc8b8a830b0fec0af816115162cdc4da8575057606145d988d510221c243b7855505920b5c37c8ba7274208141d982ef024e561a0c2c8d510fa20440c28ba710fe2d720c2d3310bde59cc5ae41778ade15e422041618aea05820afc57502be05861fd8bb482bf0fec0af856f2f8a11020afca490ade057c0b08463088210ac1b2831b070a2ecca038acb11ae2e2c94484d707a22eac07a8723315a2e9c6d3959d1502618c5d897210ab1057e0af816187f62cda0afc15f06360e145ae415f82ba057c1fd8ba682bf057c0ae85750e0e06142ac816102ee0abc5b741858706637c0028379075610945c5417782c206ec5b4416184c60d94121415f80a223420aed32f01e9005e1f180170a55056e2a98432829307940f3839905161b1a0a2c5ed2d0617a203ec42b0e3201f40e7814502910556c4c85a10139052603e81cf14221c64a67801b02450516a658cf91f4901f603e8145015a1c6400d90e7028f086c02d4145a2361c64c0a807d015205141b98304828b1c6400d819482470dcc0ca407d8856048c88d40798b0606543f381290b2e2eb49c0407580f21562036c37901a1010619a805100820e8c557822b2cda0a24036838d0fd60b440b88359262e0afa036c041066a01441d1822b0e3e59b4144822906fa077c0e1875f0eb235cc17f873109de016434f8a5d01d25bca020c0512cda0a241b883ab00ea1b1c0a3804116c20f82020c28906e2051c1d5835b2cda006402c8041060e01b403e81452fa239ca0a2c225133e05143838650828b099cc369329059e269a03ed66d00320512020c051066a01d438f83ab1ad659b400c8041090615dc282404180fa0dc403a83ab06b61bc402886c700820cd43af966d00320c7c3498abd2bb613ac3f38b3d028b105c5da8425174d01f6144833506e2014403a871f0ebe051c1d587590e621c8423b835b2cda006415185db00b20a240a28dcf14a201f20a2c145082e2dbc5da8ba717561da413397b9059e1c1c28a414580b2051444981490d1608840aa8d191c3e39cc132886e82ab08843458225133e099c167886f30da1c1c73341499d36309c75586670e0e0f0a0a3d66d071901f66f392f71bb901d630685ef06e20d6cb36807500f32dbc5ae807d175501d630683ab06e20d6cb36801900ea37846e787290c2a17bcb368019051201d46e08de71bc2377497b868b11ae233c944886d0992275451385d680eb18542f78145112627e403a8e9b00f23aaa0a2d1d10f225ee470f92f71c2903de0288371077d01d62f7860d3111014615782c100a205141c6405186fa0b141cc82c3072a01d402880f70de2051a07bc0f707320b14161839500ea0a3a0a3c991063d051616282c301f20e6416282c3072a01d402880590ebe1af440240d78032035a09fc071162904f655d8b7e82771c141744013870a004a098c9ab052104be00d877c825b1cac10e411d8a9e23aa08bc4e50c39044e21094cc82231dbc16c410f8b1e0f9202ec04f00b90436256900c81ef0b1416180f701f315842b1802081ef0e6416282c3072a01d402883910f0d01d603a80c5068e1d7a028c395058a0b0c152875f03a6588416097550c3e1ae435e86b512b61ccc98182ff14760cf437892d1116a050c0a2863d00a21964242896080a3262c0fe8051261103c6bdf8bb281db0edc1b38d6481d31e241b1899e81cf5e645d840e59856006461640e183de06142cb40d7a3da2a0a06ac27f283e19aa068c4b50009024e2b280928193280c5e840b1b1ba33641b38d188127186c3af409195722afa039c5eb17f901c6038836706c6344a038ccd306de3862035c56f07924cf433d952d032d01a60a4814f09be04745444049a94a0122030c549028101268738a110316012407b81c31486018ca0c838300c201962a4962680c30504b134049872e062c1c98cb300c203dc0c581c307260124521803500c6160c2cb847900ca0fcc69d406181ee05c40e1839300c2018c2ca8069148600d41cc839709e6156c55a832b00d6095c1858137004a03541c1807080d736447ed90ed1825018607b81c30726018403186e70dde1bec3188f89133a06441c682a7055a0344317806b09e61654b0a807196523102035c2d30dce1e1408b89d1050e089cc34867e80d303dc0b881c305522cc406a8027004a04dc03486ef05a23e241c640698726093a032d195034e3f52030cec3034e3cea02dcbbd03022f1202ac733256501267ef81a7233900d601a8f7e808710543344035834e427a004c2cb18dd00160028009037e4432004c005001240440708fcf01ce466c3a991a2801352940028fcf01d60e648b54005802a467c02480f9006a40440248583002a467c00290a1001241b4086815500aa016c8cb80c90b0e0dd488691a30f861f1c3e5810508fa1ee44358ced0c0e3f3c021854505ba)))) (q (q (ReplayFast.packedGroup 6 0x12006c38507260e6401b800506fa0e040068b370ab20ad4073879e801b07041cc8037072e0e4c0e1800d03c60e1400281bd06fa0e0400d801706c609e46e083b9021a0a347db941f29a6637a00bc123002e340c66c8d1103024312006c393070251240e181bd070a078c1cc81df02525e64a7b94f9017e18fc322827b00962cdc242800c82530e4c1be8005070a637a091cd090daa340a084c1f51bb503de0a5848d2679022e2d88b5c811337741c28c0e80df0d8c002403f801e01bc01f808b057e050c199817c807f003c037831d06fe0b4404586c701120afc1ac87a72a22048c01f868f11fa183c3628787004219dca65810901ee05ac18840f7801e0b4438f876f09d222142ef984f028100fe007806f063a03dc168808b057e0d64363871f0ede18a42078409007e04a42748c9f110a14ac39d412985a204a4188412380de0b44007808b057e0d6436387a70ce60a2c362846d14c6357c084809702460c34188820d0b8601341f482f482470b44007808b057e0d641be8a5281130224040812312bd05061bd8d5e80df003c03784ef06fa0292091c02103da28ca037c08b08ee03dc168800f0d8e1e9c38f876f061a257c0bd8021024651e428d806f309e0df44b0412385a2003c04586c7057e0d6438f876f06fa048c2ce84e1218e524c44241299696085a091c00f01160afc16886c712be11dc186817b00420d641bd87a70b3a613c2b78d5f2996042208ec8050139022e1be803b063500fe9c08786801f0df401f800f037100fe007837f0955003e1be8123001e0b441ac808b098212cc25e9511007e4ac42bb8140811700fc168800f06b20df495881230116054c98b8157095e0502045c03f05a2003c1ac837d2562048c01084050a55003e01f82d10e3e09bc007811d05c6084c135400f85a2193c323803f02d2003c0828397004228ccc55400f85a200fc00781530325003e32782d1007e191c38f808b02d21ce40948081001d04a632782d10c8e09bc0b4871f0f0609c4094812304fa62ac1d195bb031a0c441139298831b0c0c0b5c8fb085105a620986c0801f0b44007803f86fa048c19987eb02e20e8c01f831a82870b441ac843b02d228a2094c129067228a40b880f682530cd4094812303a61d7a094c10501ed048e20882d102460c340bd831104aa0084082837d02d5048e1be841102ea048c0948021032612cc45694eb12c104f632c827104de0972094c2d106fa52ac0a9412386fa52ac07b411d84b223fa08dc319100a0162052d89d0b3a0272051c3eb271e589a00fc01f101d01be26b8a8880a34e3c9908e20809711a424484c2807b0414763403b872200fc16183990076131c0ba820b00de10541628f090ab6046c157803d063d00fe1c8803b0732166c47a803f0036027201fc03b0732166c157878709ae0b0c16281ab2d5a2bd201dc03b00a20abc08e8583007e173c08d831e807f014408e85830aee0e641578805094e0c7c0258051023a160c2bb8399100a11141f484b705be029416182c509ae050c4e7852d0dc200fc051411d80a2012c0dd809d03ae15dc00d84d7023a046c38f83c500dd046e2a7854b00dd029601d804b0bf100ee05296ad08a2110c16293950096006c38f8391072a00ec186973b0dea262a052c39911760144157896106123262028c2af2fee006c08d80512fee006c052837300960e642e5411b814a5fdc00d804b073206640918a1a814b5fdc0258399014a086c92496ad03190296025839908b65fdc00d804b07320abc459805191762582025c0a500360e6427780c5013a20141cc82af014a006c27780c5013a012c16087532c8a0144bb0896080a30e6402884fb104616ec3768bb907362f22052c3992fee02940dd84ef013a04d42bb82df100902961cc837d014a160c06282e5025102961be97f7014a13bc025839902361d4c09e411b8096046c0e240a78cee029a0e2c399027b0e442dd411b858a01441cc96ad272a110c4c5880507220e5463c8b2f2e650296bfb86430c9615dc09a806f05be14cc0eb8a550d7d012e1cc965309de0314025876b157615dc00d84f7026a0b7c02f404b872a0e6427780c50096027400d81d707225fdc1cc84ef018a014463c811d05860b141be8b2f193e5ccc560852a80970e6427780c505860b1440280a5240a012cbfb84b70aed0296277811501470e6440286bb0d6e028c06282c1072204f44bc80a5087a2d2c1be83e7023615da09ec35703f6006c09e41bf8732594c17c41bb87320cfc06240a5900a02944bc41898312392c2bc8e46831315f42234185830a006c38f8cd716c2006c38f8cd7254a1aa427f818902f21d74082943d12be03e20c4c18908b2585c1c9839e8313507c0de818a830b13fc0dd93b524c606240f8830506e206120ddc4ff254a15242ca81bb283e0c149d4818a83772ad492785aa831313fc0c4806d037605e41cc8037276a498c98b893703e2335c22c8b29060a1c6c1ce8219231a41dc2718fe48377268c2ae81b986fe1d0a0c4c4ff0e321c5c142801b19ae006449b4185832a062a00fc22b003d05de19e8b60803f0c7426084bf003d058606284fb013903ce07980eb1fb9057e100859c82974cc41e4867b267a117c2099474828b56bc0a240c18ade11040af8b990182052c5bc857d29d62e1a0a5c2af11a103060af8b2d0aea) (q (ReplayFast.packedGroup 6 0x32520d5c01718dd066600b8e968327005c5da418d802e379a0bdc017185905be00b8c8a82d7005c7584169802e32420acc0171ac9055e00b8e5a82a3005c7574147802e34620a2c0171d15050e00b83788283005c61f4129802e33a2091c0170aed047e00b8e7281a3005c2bb85490189023e00b847f06fe0e4c1cb808f01a1046625c869110e2096c939410d8096323a078c0171931039e00b8452807f0dc401f40e586b61f5c57140e199920e145dd408b8e36022a066c04502b234fa063c1192b962212039c073204d030615e832e817f05bc47440b58e76000a04dc3930009022e8ea83c10289021638294bf0a7d02062ce85970f4e363c0bc80e080f7317c2bc8c6c8097325c063804b192a01ec5fe8a3d119e13241bf80c7192a2ff41b68c2b092a5cdcc22407b818e012c64a8bcf06de509400288cf09920dc464a8bcf06de30ac24a82651132305203cc7770ef21b34367863300f60d2203ac54900ed01be9e880cd02a101a60bd87551ab5008e00b80c10aed00661eb8f70802f01a400c8679245e110400b83810635005e0348017166e01d42ac82b50d0e01bc545821b16de008cbda88af23a2535200cc21b00d2005c5b7804b00de2a2c03a8019166e2e9c07882cd06ba15b44f8407580de01a400b80230856086c00c80790cea5894bcc844116de2a2c59b835b173219c420d80810af2105cbf18075175617bc2d297870ab21a2c04540758032086c011801700d219d4b12806f15162cdc5cc979906b60c6c040842b2fc6086c00b8069070201d2040cb6f088210ac5d38579082e5d042f783df315901e60348017176101be03480172fee2ec41bb91ed310e005c03484410436008c0258ba717322dbc1a98579082e2cdc33187690932106c1c3855904ca169c18d868303f22eaa034c02300d201e4037809c80fb135c1e8406f803601e400b83770436384c0378d0880f301f403c97f70036005c011842b0436204c0ca941f2cca24b203ec02300f201f4bfb801b002e086c409819501022ee441184ef1ee102061c9979900f3005c03c8d1500f2008c24c804b0cc6005c10d8cd91a061da420d8bd300360ddc2d48387070232a203cc02300fa160c00b842b0436012c00c80ad01021264042801b06ee5f04002807906c61d4c70a86012fe63f9a042c813032a438c3a98f908103086c00b8e1b06c600141bb801b1925005e1c2801680f310ac24c811f29963f7200bc21b01364fac31f926d0cba5f041bb8081003201e405a84370046005c04280bf08364e3c1c180e5182630a46438be5059e0d8cb4440e5885615e43a7834f183d02fe0c08579183d026e040801900f202d421b802300fa005c215821b0096006c0ca938f0706026c05680bf153606041e983b90ffe300a05fd38f017e24b45dc84c312ca1d4c7c693210eb902fe00d8399072e498c9da941f1f0e590c31590050869026e00d804b028e2f345de8bcb176e5d745dd408180f202d421b8023002e086cbfb86750d2200eca75979900361b141ad848b010202162bc8bc2810319c405696ed109621b4264857913aa307a00bc0b5043602046de8cc506c6005c00d8c0a8103008c03e8571086e02149c780810136008c03e85710b6610ac10d8019017e188c06b8499237625943a98385032a4c5c37e40bf87064e3c02597f70e960d6c05f4081809617bc30085f301023a0a06bc38518d5026e0118717010a086c66680ad07060ee403e85711c0610ac025938f184e17cc11096851126213444391e12e7237d46ba869d06ee1a7c04d80d71f69021610d8085016a0ddc2d497c100de3812042c0b50036302c1c1938f010a47b41ad80230436012c15b80bf1aea309c1dc8ccd064608849e587f50bde020470340bf80362fd45ef845718d1021600d8c6680f3008c05a80698ae201f2011c21b004601a498f8078810300ec53a4079816a01e4040801b1835020603c808106b6006c025938f070630145f78c3908ae2f62040d1ed1b0e0d7c002407986ee5f04a6985a91bda01bc05a406980464c7c71e97c1263e1dc405f83428047086c01180691be6086ca698b6f003630ba034d31f136d008e10d8079263e008c05a806906ee4fac31f988724da10b40eb8579000a0d8c66f4069816a006c025938f070601a400d8bee80d301a46618c13069a34ba034c323059a5eac6728ce3103a3282011c0b50b66012c00c97f70cea1a4401d94eb00361b044408413263e0e0c2169625013a14dc9c7926f0c5256ec36f8081010a348c2628069004657bc6028bef0646425a03cd31f0ee20d0c03c97f7017d01e63b8931f068601e405fc01b188101e698f8e2f310e1dc498f8343030239040258e370af6389c2bc842d1882135c6e4872700f214d4a7e8e3f2eba0e046a140798a1227aca7d94ef2b3a2324713928915020f4471f4073916611343b0404ba63e00641a2821b0032012c63c877100f202fc5fe801b00e6125464b838301ca00641668625069220bc0ee885318d902fe00c804b18f24fac31f8017017e0d8c68b8019002e012c63c93eb0c7e02fc1b18d0124da15e467a40bf9c1215e470e926d1bf901e600c8df119ce0d8c00b801b1879012e38b8019310a621c2b8828526562ff405f801b00fa012c03c84951be238ec4f38205024e42f474684d8817f00641a2404b803201f4673401786ee) (ReplayFast.packedGroup 6 0x411c5009189063a383c8c581d903ae0ff423987de812b0c6c1be8102810b0e641c8810b2ca60cea040c143000901c622289ee80b719843328146808713bc07180a4802b016c032807128d6101c00a8043003610340c284e1022605e43ae8d2303be01641c2831f083e06bc2999893019e1a6405a40718086005400d81df00e1016e02180150036077c02d8071872e05e41c982ed1ae5016e032946b081a005402d404380ca24dc3a190f3008501962c881e300ca152400a8103010201c403a819503aa062ca5283ca810316442a4801500ca040c0c284f10ab60cac0f181e70b2a0e640bc80810d8e18441d78195309e0e4c17681ed01aa19ac08c943b079501c6032810300e2026a032c5490726164400a81e306fe2c7c04a839e80b7048c0c2403f801e00c4bd2805b00ed00c600780a50b3612bc032400f801e0e6400f803f0062191432692e110e201dc2bf8c4129d610b2018c031001e117418d809b06de2efa018c0310b2e12e40b24031801e0e6423b85950d8e1e9c1958257010a52944458030810b451401b845d1fca09dc5df4031a07e01da007c39308560e6418d800f060a5d241cf400f8856003c0b28fe4801f001421580a9034e439c0ca90c7302a003c01886c729b62ca200fc73d003e325c115855d0542166a02dc05b0e02007c1bf803f29d60e0c18d857f183e3024b9a8bdc80b7007c01f94eb0afe028201fcc6d035602cc0558077095e315439280f1178a0504100805b007e05542f78bf50a6a157c042813118cd05060a4839918ce0c6c363836f0bde00143f4837117e903c661084af178a0d94002839302bd02ae05581ab18da03c46388c210e020e0c5ef8215063503c61bf8c7081cf0d9424940b3a9d631c2055cc71071630d2018c03f06e2003c0a4400981e20024944922b015605a41c181c50d0e06ec9c7816f01ce5d4c01881b906fe43cc0bd807704ce11bc1494009905a0c6c1bf817b070607140049231037502ae0d580ab013a15e4a7581e081570dfca7581e10356134418d869102f600241c182af0376071443892310a720502030c137192604dc07880b3026e03c4330868508c615242c185090e7e31046388061021e0c6c8db814f11ae2144444843130fe601c35686b1076602ac2f782b1048e273c4e193d1208902ce37f87110e3604346208c8507ea4cca030c54927624f44030406fa59a152426b87330a520f7411b806f01662a9a037c4a5021e01ba0b6c56f0445053ea128bd280ef053c6298c1d03ba0e0c5ed807713c22fc203bc38317b6301c0ee816d02e21c1c3808c49189e074419a93d3189a4b3403b4171983a06740ee416d983a0b9c0ee414f86fe314a074c31901d20e0c9c790f327a60dfc1c983970636053c3af812f28e206c45f98bdd27e2307a09bc549011d007e2ae801e82531b6c081410580760b1a081c3fb16ba0fec59b819303de04a45d8801702062ecc3809345119e13240824103949209941fd81930cde040c5ae82eb174d04a61fd811783de064ca6483fb03de2cdc46784c916ba04165248265250d040e02082f10ab103a62a9808e81c3222494483850d4a1a741c1819f184e002e391800a819b060c07040bb84760332051c391006d0286738838518bd023e0478318812b585c1824063936208ba02dc4af0d8e0cfc2d0405183060c6a021c31f00ee59b401e4015802a020c0b8804303ce15a2021c4ef002a03f408284f308b213d40818043022e2ca47ab8b8d1646001413d8b2719960d9c0944043802a15740ef8a1e802b005402181e30635010e0318015070a2e8a01ec1891b0500561cc801500c6006c0e084ef072e0e040e1803c806b03a400240158b2216541cc8035002a13cc04a401582e20e4c1cc803503c616442ca855b004213cc22c924f1c66585c79f887100860bf41ac801500ee0f2a00ac0710029010e2c8839302e20e6401a8595072e156c01084f308b2493c79f8ab503c605b42d54035806a13bc0b28063038200d405d802509de05c409b940f072e0e0401ec043056500d61c9803d00361b6c0e181bd0382160c2778397070232cc0218745138e00d40d38fbd1f6636a47b04043a8920e4c0b6830b05a62b1c498403d872605c4551803d072e1154279855b00420144363804304ae016c620837f24de0e0c0ca816d009207b4b798bd880b72acc0cd8bd306fe49bc0ca805b02da07b486c405182e22a8c22a855b004213cc01e839300a2095c05080a2833702b40cd82751f95028e594827b19c9028603b8b2904f633aa028c455007a3f6c551855b08aa00f40288c93271e0e0c050941880a3028c0288c92814731340518626812b116404a961483ab3e94a0f818a82cb5994a0f859c8193135406440e382ea082a033c00d11ea003488d91bd01c61ccc39e850903aa1f7c955806681c742a40f991bd0382071c0e5859b2236439c80f80e302ca3d5c2848385070207646ac87db0fbe1eb49558a4f064215048dc91b308020fe48df91ab2c7e07dc86a41f3838223d20eac71300360752036c7652791005e00b806c81db005c07640d5802e03520f8c01731bd07be00b879e8013005c00440b1802e02c2038c01700e1032600b80c883db005c25a409f802e027a0f5c0170b9d07a600b8b2e827f005c09f41e1802e31820eec01718a1071600b8be88377005c60b41b9802e))) (q (ReplayFast.packedGroup 6 0x2464388022805b00b4011408bae5e008a043d66d004502165058022810353ac01140799e3a008a039c8d1004501c6378802280d7184401140698c1e008a02fc60d00450176349802280a71a44011404f8cee008a026c6730045011e25e8022808712dc011403d8d82008a01cc6c7004500b601d9488804700b41be8022805b00e4011802d0a9210ca016c0230072160c0944023804600e401e80430eca01dc0168c93026e0dfc9c790f318ba30a46098c87191e134416787012d8a60f2016c02300ee00e4021866d0cce30ec9338c808047008c01c802d03c6160c19b86db166500b601e8039192604dc5764023804600b41c283811ac100b65f283831925008e0118463007a011c1c2802c808f00f45768023807a107401c80430eca011c030802319022a1cc1f4047807204dc2a4800d02b603141be81a30086323c38081370a921a34337803d083a1c7c9d893811762049c1d9847b24aa386a01cc047070a011c1be80391762010c6478701007a386c6f1836703020b3c2498d14807300e402684d70e6626742a68711007a010c7498e1b009e2414a7e83cd1d4a378c39582cf17620d9c0c0807911ae233c19a928909924a3c1a485ef0c6a1752027d7c3007901360d180478072324c14f809c807300f402380390139011e1c28a4b00b100f606b8e86807315e462e402580760e8a011c03d004600e48ea933104ae0f24012856f254a13fc2ae855f1cfa065c1d6402580a6107c01191d52662095c07a8699004900f601e815d007a4cc48ea8257008e18ac34c841f0046009602182f30ede00940404047807a4cc430580f4807b00e401e91d52662095c01180470072178c2b791d52662095c1e4862b009a015c0ba826c809b15bc8ea933104ae084401383c901160eb46b484bb0171011e011803923aa4cc412b803d042200ac9aa880f2d4900b6b518e56804b29e41b083651971008e8ea8025027e011c012804d005a008c0278443294a0174b0880f480bb01342b78053807200f2027d1d5041a0f2433d871b0c92120402f82d509b6225c0924023809a15bc01c803d009a11349988413091615bc011802d004a00e41e491d50cf61c6c0ae80f50d32013c281946b00d2014c3fe8a9e80a70c340908072809f03d434c804d089a4cc4209856f004600b401291d504ae19ec38d86f316da4e3c7b882a3192501368ea820d2662095c1e4867b00a635c427f86f309b6013420a804f267a117c080809901f2008473e855f241627d2029d1d5041a4cc412b871b026604d4027806b01ed00b601283c9266204fc01691d5008f0c1c002402d8e4217bc02183e90a6a1d244638c8e804b4754106803926620f2433d876f004a4cbc0ae9471005a1cbc3a49437009e04f4317837b0d4500b61b891d5041a0094997803926620574a38871b022209441e4804f133a19ec05e809708be15bc01e40258ede00e4998867b008e182c01285df241e17744ce812b0c5d009601c933107921c6c1b88053005a00940888133286e09cc952856f00d1014e33d91d507920834023837105a21dbc027813d04a218bc1ac8697031e324a023c2d123aa08349988257079218ac73e8413081250dc240813d04a2025cc2e4039a3aa4cc412b83c90cf61c6c01c876f008e0b4410688fd0aaa03d43158e7d156e29c42099437027a09441838481012e0d62023c0390ede135c99883c90e36011c3999587265e21ec0b99236808f00e426b91d52662095c1e4871b008e140c02987390bc618aa029c3c909ae1c6c023850300a61dbc998934f02222214297808705ae058c2ee805c808f1dbc26b91d52662095c38d8e7d0e724e144424039807201c4023933123aa1c6c1e48039010a14d40488c8f0bde010c1c281a51825021626b850300e21db439b80c680e3068c649404780720f2438d87330a9a561c36c93808073135c1e491d50072011c3998bed2b0d011e03891d52662095c1e4871b0c5629c4183804680e300e48ea84d70e722a7c023c13f000900e616e933f09ae0f248ea867b0086192c32a86570eda01c40a5813f007218246478005280e3a4c18388d90a662fec12f8edf0f2a122c76285350352163201cc0710dd2135c99891d50cf61c6c8fc8039156e39f429440398a124754998825707921cf42a69587078e04d4181830700423cb47998f391e2a037c01c816707f2011c28b40718a120f2421580f507c617447a483d91e89010e0b4838502a100ee021837d00760e4400282af03dd010e18d803b87220e6401d85bb0676001407f82af07224e540f8837b06b204141688f3e80770e6401d858300860cdc36d404380760e441cc8319032a0d540df804302a6549a01dc085055e0e441cc80a50076001407293d109de0474b25816130a606b4846851118c500ee052860301360e44002839507320e0400d8059038e14c401d8af5230e627201dc01b05ba016401d839909de046cb25807130a613ec01981ad13ae423488790f707f202ea052c03b072200141cc80a515c613bc0548107015606541c0801b038e50a40a982c681570e641ca8391014a02a40028ae309de00ec1be8c9f25a214ac0b0810d2c7e06b49a540a9800a2b8c27780a906fa0472054c4ef000a20140f440a5822a025c52c8a5281370e4400283950732440c04a80cb231a06840d690d31f8a180c64f964b09de) (q (ReplayFast.packedGroup 6 0x16e1be873d070a00c408f85790289015e029838500360df402484ef026a015c02d80610062358c069984880c3006c00583ab00c2046a02dc00b0082016a030c75f01f6026a02bc01b070a0e04699800b00823792029c38500360df469083810756014c02b8de500b705ac70e81830cde345a02bc0491a42006c1be800b075600c41c280570246051403c804c80af34841c0804900360df400583ab00a600c402b87012e6a0e1409180791365015e1c2837d031a3704380826711c63752029c01b06fa0eac1c280ed02b20ee46b19407119e21b426489d51aa10126024805700a642d4006839900160e14a0f8073063d014e024805183c6001a024c0492a7201440034049800e01240e68139003604cc0338d0500a5015e5088393194d0156059875e80a73e94839902680a301240e6404d8af6055a025c52b063d00fe37786f50a9a02fa01ec0b5063d00c60048e1318f206643808ddb059e34dc0738d0880472014277989c8027122c01d85b51a5a025405c808d01462034009880726920fc4804402186e2006c04a401f80d601a40104013848a0302008c0eb01de3e7a007d08d0b0e429a005c00706fa0e0401d8009006e045c0f8820700b6002ca6488cf0992003c0668ca8801f0ad413292871a65002e0a382b502b100261c280078026001c005801f011e0024007837f06d60e4c18d80230bca0042011c0070016007c18d808f00120dac1c9800f06fe012c0028367183e018c601401f801e001c03a800a8027122c004800f0cc2002c003838306fe004c03281e507260c6c002938f01d20d9c0258c271806108c1dc40138016001c00780750631003e0038009007e001c005808106fe0024100831b07260324002400b800e00244ba831b001e3104005803b003e00dc64b870100464ccc087830911b200e406f81cf00ca1f642f78c852d1a08fc5e9941f015a0dbc102942101e63f840d983b520f9002e004831b001e3104003814f11aa233c436803118c6004c6388c8509a216bc617804d192e002c60c8c0100da00f2026c31b0012053c0188c6311ae4a240da803d991a0c6c0078c41006200f4b13869910ee2f4a01ec31b001e31040188c630012053c467886d000e31c42d78c2f04020e6401b8bd3056a0dec5f540318012003c6208971000e160c284803100ee01bcbc7849b192d004e004831b001e31040a788cf10da235c915800718c6589c638841b0b5e0824617817f007a0dc41bd82d100262fac1ac8bd3021e098201ec31b001e3104631800918e213442d1866d1802255c60c4013801e0dc47b7803b195a2f4a007c31b001e00240038013029e235c56c962724ce32142b78993156a0ecc46e94c102da325a009c00f000e15bc18d8009267e32147ab814f11ae2b6400983b32982061c64b40138a924e0402b84ff0e3e0e22007c0070ade003a005c33506e202bc0498025041e0caa003c00b000e0dfc00b4011825e0012005c0091832001c6008c7117a6474c46a887d1022235c428801107220d6c01b800b192e04ec43f967303fe32142f780092cc603c48ea83b30d5610c4620400b8022002404e8007180231c48e9857918c6235c56c800b0e1e0e3c02a400b98023214466853e800f001c0058c2f06e20046004800504d20c6a005c341000e3064004831b06ce2f4c1329425119e13244098898800f4e3c00380810026001c1bf809d00121d9400580770706004401e866d278210642be88d7183e316c4ef8bdc807b01dc1c1805300221c9c01d803706fe1db4004857d183e25244a58c5b085a2f741678689009e025c11080dd0bde51c4baa85d720064f2c8ad889301860c9419383cf12a64a0a008c08706fe002461580a119122f9c48f889323a20b9cbdc400b800e021c04e807b013a002c0088c5a8017001c01d801300a6027400585ef0be600f40268c590af2319a005c03b00e6002c21685791869002e39380090e0219b4999847111ae14dc94489f90015004e0038053010e00ec04e800918223054380801300a230242be91fd00ee230c039879127823012028c65f0139004e2f785f3007a013404440118af231a2005c38317b9001e0038011001602741c1831b002615e4604401386fe00243308579183e060c5ee4011800e0dfc00486610021002e003837f001219840058011870630845ef831b0306302a005c00706fe0024030804b0e0202743b294bb11aa21f4005857b00ee0e0c009807d132e00243308be300a2309a005c09d001601f4008400b8e3e001c2678a890012018402587012976235c04e80110016004a008c57b00ed002e444928906fe012c00486610d3a0e0c0c880e1001601445f14007801201840258701013a19843b28c1912ea25c4638881711ae2354944888910fa1d0c28480a9191a2bcc0088a3108725b9cc4f8a81025a1ab410f8167062a14ec24f800727da2a143cc40a98e8601f44b04061875617943a1400f8012003c05440318d4a0182011c0310045003e0078022807f00fc011401f803e008a078d647004503963bd802281c705dc01140a7814e008a06fc149004501060208022813f027c01140d785c2008a06ac2ab0045033e5048022819722ec01140c78502008a05ec641004502ee3d38022816b07ac01140b38452008a055d82d004502a6bbc8022814b62ac011409b83a6008a04bd7ef0045) (ReplayFast.packedGroup 5 0x9500020df40034001801200141c7800d0006005c0078007001600ec00080230072071c1c081c914ae239406d400380020044006801d0016461c001803d0022002c006801d0006048c0238001230e02d400780070a9e03541c08012800700140009187001a001c00a8019038e000a00cc0012b6e5c62001c00d000a005c0009491000e00ec00183812e323d5c15982fb2a2e08ca001c003000d00560088001230e005c006800f003a00544569718802b001c005804107021762008c00700020724002838f0021004e6678109005226cc1128182802300043f38017001a003c003801d001600ec0e388f5100a048cb25804f00f202f4021817d018e58a4025400f801a001c00e801700620eac02c400580120012006c001032a06f4000400581620012001c1c90003001c00d801900160eac19a8001002a0152000c00f1ee2001c00683930002003c7d24001801600640718123001a0064005803b0ea600e402f800100360cd40078393070223941d580710176010438f82dd294a1cf40088451010a51c400f86ef0df6256c01f83b10006295c05b80131f51007e005801900360eac01d8753007202ac19a800f001a0e4ca52830f30f6009c01580b900fe05340e6401980320e4c006401980320076003833716c1006600e801f294a002c01d800d001e001c06581cd004200c401c80191f523e942c4841519b6623c275850906a1007600f800f0c7100360128007002200bc9e7801d001a01640048034804b001c017800f0016038c5b0803b001a409c459802d004a0c643a980d12eee0cc42a8804f08a20244291851d05ea0392017c01b000d007e0078f70802300cc003802f03be00340ed800b070a004401d800f014a062c00f8123019e0c7a019c051005f002c01d864f0c8e003c003801b005e0ccc1988f7101ae022a017c0070036003c7b8800706fa02641c0880a803b003c19d401181fa4e52007c049001e001c00881e3018900462778048801f001c00d800f06020042007c00f07260046002837d070a07c2007c053294a007402b8127005e00941ad940711b21f640db804909de208c019804909de015c00d837d0e7a00c40178025060e014c005853b0a7a00ec6a28037002262940e59283008a003a017c37d00ae1cf4018804909de161c411401d87020072014c04d0289007600d837d00ae1cf401880530016012427784e900b6048c027805d2ac600a40418047003a072c0178ac28053014c024837d00ae1cf4018800b09de016c27b805d2ac6048c27480d9014e00a402181cb15850176091800b013e017451a939517f5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37756 : (runProg 6 (evenMask 217) (s37756,get4 s37756 0) p37756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h63 h64 h78 h86 h91 h95 h96 h106 h109 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37756 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3538,Z6964,(R u1 Z4 1)⟩,⟨Z875,(R Z4284 u109 109),Z875,Z875⟩,⟨(R u4 Z1838 4),(R (R Z4951 u15 15) u63 63),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2677,(R Z5558 u63 63),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z169 68),Z3762,Z7180,(R u68 Z169 68)⟩,⟨Z1099,(R Z4509 u63 63),Z1099,Z1099⟩,⟨(R Z2025 u111 111),(R Z5043 u15 15),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2806,(R (R Z5827 u63 63) u109 109),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z3990 u78 78) u91 91),(R (R Z7433 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1326,(R (R (R Z4733 u15 15) u78 78) u86 86),Z1326,Z1326⟩,⟨(R u106 Z2185 106),(R (R Z5169 u86 86) u109 109),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2947 57),(R (R Z6346 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z609,(R Z4126 u86 86),Z7690,Z609⟩,⟨(R u96 (R u95 Z1587 95) 96),(R Z4856 u78 78),(R u96 (R u95 Z1587 95) 96),(R u96 (R u95 Z1587 95) 96)⟩,⟨(R (R u47 (R Z2426 u15 15) 47) u63 63),Z5352,(R (R u47 (R Z2426 u15 15) 47) u63 63),(R (R u47 (R Z2426 u15 15) 47) u63 63)⟩,⟨(R Z3205 u128 128),(R (R Z6763 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3583,(R (R Z7036 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z935,(R Z4314 u91 91),Z935,Z935⟩,⟨(R u117 Z1903 117),(R (R Z4971 u15 15) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2710,Z5657,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z214 65),Z3803,(R (R Z7256 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1165,(R Z4618 u63 63),Z1165,Z1165⟩,⟨Z2052,(R Z5061 u86 86),Z2052,Z2052⟩,⟨(R u117 Z2848 117),(R Z5861 u63 63),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4042 u78 78),Z7496,(R u65 Z430 65)⟩,⟨Z1397,(R (R Z4751 u78 78) u86 86),Z1397,Z1397⟩,⟨Z2224,Z5201,Z2224,Z2224⟩,⟨Z2999,(R (R Z6489 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z655,(R Z4166 u86 86),(R Z7764 u46 46),Z655⟩,⟨(R u96 Z1649 96),(R (R Z4888 u63 63) u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2506 u128 128),(R Z5393 u109 109),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3357,Z6794,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3642,Z7072,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),Z4378,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1957,(R (R Z5001 u15 15) u63 63),Z1957,Z1957⟩,⟨(R u117 Z2738 117),(R Z5704 u63 63),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,Z3858,Z7321,Z281⟩,⟨(R u96 Z1217 96),Z4658,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2076,(R (R Z5088 u86 86) u91 91),Z2076,Z2076⟩,⟨(R Z2907 u128 128),Z5992,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4067 u15 15),(R (R Z7545 u64 64) u128 128),(R Z518 u15 15)⟩,⟨Z1447,(R Z4788 u78 78),Z1447,Z1447⟩,⟨(R Z2264 u42 42),Z5255,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3073 u64 64),(R (R Z6568 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u95 Z737 95),(R Z4194 u91 91),(R u95 Z737 95),(R u95 Z737 95)⟩,⟨Z1744,(R (R Z4910 u15 15) u86 86),Z1744,Z1744⟩,⟨Z2599,(R (R Z5430 u63 63) u91 91),Z2599,Z2599⟩,⟨Z3422,Z6829,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3696,Z7118,(R u4 Z152 4)⟩,⟨Z1023,Z4409,Z1023,Z1023⟩,⟨Z1976,(R Z5027 u15 15),Z1976,Z1976⟩,⟨(R u53 Z2755 53),Z5798,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3902 u86 86),(R Z7384 u46 46),(R u4 Z335 4)⟩,⟨Z1300,Z4694,Z1300,Z1300⟩,⟨(R u106 Z2163 106),(R Z5131 u86 86),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2931 121),Z6174,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4106 u15 15),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1507,(R Z4817 u78 78),Z1507,Z1507⟩,⟨(R u106 Z2282 106),(R Z5309 u63 63),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3104 u128 128),(R Z6727 u46 46),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z793,Z4246,Z793,Z793⟩,⟨Z1802,(R Z4930 u15 15),Z1802,Z1802⟩,⟨Z2649,(R (R Z5502 u63 63) u91 91),Z2649,Z2649⟩,⟨Z3472,(R (R Z6877 u64 64) u128 128),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3546,Z6985,(R u1 Z9 1)⟩,⟨Z887,Z4289,Z887,Z887⟩,⟨(R u68 Z1854 68),(R (R Z4957 u15 15) u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2694,(R Z5563 u109 109),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z173 68),Z3778,(R (R Z7187 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1129,(R Z4521 u109 109),Z1129,Z1129⟩,⟨(R Z2029 u111 111),(R Z5048 u15 15),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2818 53),(R (R Z5836 u63 63) u109 109),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z384,(R Z4002 u78 78),(R Z7449 u46 46),Z384⟩,⟨Z1335,(R (R Z4737 u15 15) u78 78),Z1335,Z1335⟩,⟨Z2189,(R (R Z5177 u63 63) u86 86),Z2189,Z2189⟩,⟨(R u57 Z2953 57),Z6358,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4132 u86 86) u91 91),(R (R Z7722 u64 64) u128 128),(R Z621 u15 15)⟩,⟨(R u95 Z1595 95),(R Z4871 u78 78),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨(R u47 Z2463 47),Z5358,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3209,Z6769,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,Z7046,(R u65 Z30 65)⟩,⟨Z956,(R Z4346 u91 91),Z956,Z956⟩,⟨(R Z1919 u109 109),(R Z4975 u15 15),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2716,Z5676,Z2716,Z2716⟩⟩,⟨⟨Z228,Z3809,(R (R (R Z7289 u46 46) u64 64) u128 128),Z228⟩,⟨(R u95 Z1172 95),(R Z4626 u109 109),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2060,(R (R Z5072 u63 63) u86 86),Z2060,Z2060⟩,⟨Z2875,(R Z5867 u63 63),Z2875,Z2875⟩⟩,⟨⟨Z452,(R (R Z4048 u63 63) u78 78),Z7504,Z452⟩,⟨Z1409,(R (R Z4757 u78 78) u86 86),Z1409,Z1409⟩,⟨(R Z2236 u111 111),Z5205,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3013 57),Z6493,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z663,(R Z4174 u86 86),(R (R Z7807 u64 64) u128 128),Z663⟩,⟨(R u65 Z1689 65),(R Z4895 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5401,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3375,Z6801,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3651,Z7080,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R Z4389 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1963,(R Z5006 u15 15),Z1963,Z1963⟩,⟨(R u117 Z2742 117),(R Z5724 u63 63),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z304,Z3862,Z7337,Z304⟩,⟨Z1235,Z4674,Z1235,Z1235⟩,⟨Z2080,(R (R (R Z5101 u63 63) u86 86) u91 91),Z2080,Z2080⟩,⟨(R Z2911 u128 128),Z6050,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4085 u15 15),Z7567,(R Z540 u91 91)⟩,⟨Z1472,(R Z4793 u78 78),Z1472,Z1472⟩,⟨(R u106 Z2269 106),Z5278,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3086,(R (R Z6652 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u95 Z745 95),Z4200,(R u95 Z745 95),(R u95 Z745 95)⟩,⟨(R u106 Z1755 106),(R (R Z4915 u15 15) u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2608,(R (R Z5453 u63 63) u91 91),Z2608,Z2608⟩,⟨Z3428,Z6843,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3729,(R Z7133 u46 46),(R u4 Z157 4)⟩,⟨(R u53 Z1041 53),Z4416,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u47 Z1985 47),(R (R Z5031 u15 15) u109 109),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u53 Z2759 53),Z5809,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3970 u63 63),(R (R Z7397 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1310,(R Z4706 u63 63),Z1310,Z1310⟩,⟨(R u106 Z2169 106),(R Z5136 u86 86),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2935 121),(R (R Z6232 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4112 u15 15),(R Z7648 u46 46),(R u68 Z574 68)⟩,⟨Z1517,(R Z4822 u78 78),Z1517,Z1517⟩,⟨Z2293,(R Z5315 u91 91),Z2293,Z2293⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6734,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z806 u78 78),(R Z4252 u63 63),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1815,(R Z4935 u15 15),Z1815,Z1815⟩,⟨Z2661,Z5521,Z2661,Z2661⟩,⟨Z3496,(R (R Z6900 u64 64) u128 128),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R (R Z7000 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R Z911 u86 86),Z4297,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1862 68),(R (R Z4961 u15 15) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2699,Z5570,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z180 1),Z3784,(R (R Z7214 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R Z1153 u31 31),Z4548,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2035,(R Z5052 u15 15),Z2035,Z2035⟩,⟨(R u117 Z2834 117),(R Z5846 u63 63),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4023 u78 78),(R (R Z7473 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1339,(R (R (R Z4743 u15 15) u78 78) u109 109),Z1339,Z1339⟩,⟨(R u47 Z2196 47),(R (R Z5186 u63 63) u86 86),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z6400 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4141 u86 86),(R (R Z7747 u64 64) u128 128),(R Z646 u78 78)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z4878 u78 78) u109 109),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2493,Z5364,Z2493,Z2493⟩,⟨Z3331,(R (R Z6778 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,Z7057,(R u65 Z34 65)⟩,⟨(R Z968 u91 91),(R Z4362 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1945 u46 46),(R Z4991 u15 15),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2724 53),Z5687,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z250,Z3828,Z7301,Z250⟩,⟨Z1182,(R (R Z4645 u63 63) u109 109),Z1182,Z1182⟩,⟨Z2065,(R Z5079 u86 86),Z2065,Z2065⟩,⟨(R Z2883 u64 64),(R Z5872 u63 63),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4057 u15 15),Z7510,(R Z466 u42 42)⟩,⟨(R u96 Z1431 96),(R (R Z4762 u78 78) u86 86),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2240 u111 111),(R Z5215 u91 91),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3027 121),(R (R Z6532 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4182 u86 86),(R (R Z7822 u64 64) u128 128),(R Z675 u46 46)⟩,⟨Z1706,(R (R Z4900 u63 63) u78 78),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5411 u63 63),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3385,Z6808,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3675,(R Z7091 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),Z4396,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1968,(R Z5010 u15 15),Z1968,Z1968⟩,⟨(R u117 Z2747 117),(R Z5737 u63 63),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z323,Z3874,(R Z7349 u46 46),Z323⟩,⟨(R u121 Z1268 121),Z4681,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),(R Z5109 u86 86),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),Z6106,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4093 u15 15),Z7586,(R Z545 u91 91)⟩,⟨Z1479,(R (R Z4799 u78 78) u91 91),Z1479,Z1479⟩,⟨Z2273,(R (R Z5291 u63 63) u109 109),Z2273,Z2273⟩,⟨Z3093,(R (R Z6688 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4225,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1773,(R (R Z4919 u15 15) u86 86),Z1773,Z1773⟩,⟨Z2613,(R (R Z5481 u91 91) u109 109),Z2613,Z2613⟩,⟨Z3446,(R Z6859 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3737,(R (R Z7157 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),(R Z4481 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2000,(R (R (R Z5035 u15 15) u63 63) u109 109),Z2000,Z2000⟩,⟨(R u53 Z2763 53),(R Z5815 u63 63),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z3978 u78 78) u86 86),(R (R Z7410 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1314,(R Z4720 u63 63),Z1314,Z1314⟩,⟨(R u106 Z2176 106),(R Z5141 u86 86),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2939 121),Z6254,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4117 u15 15) u63 63),(R (R Z7666 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R u96 Z1527 96),(R Z4838 u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u106 Z2386 106),(R (R Z5326 u63 63) u91 91),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3158,Z6740,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z840 65),Z4258,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),(R Z4941 u15 15),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2667,Z5529,Z2667,Z2667⟩,⟨Z3505,(R Z6928 u46 46),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R Z7023 u46 46),(R u65 Z21 65)⟩,⟨(R Z916 u86 86),Z4303,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u53 Z1874 53),(R (R (R Z4965 u15 15) u63 63) u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2705,Z5582,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z207 65),Z3795,(R (R Z7247 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1158,(R Z4552 u63 63),Z1158,Z1158⟩,⟨Z2044,(R (R Z5056 u15 15) u63 63),Z2044,Z2044⟩,⟨(R u117 Z2844 117),Z5855,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4032 u78 78),(R Z7484 u46 46),(R u65 Z422 65)⟩,⟨(R Z1363 u31 31),(R (R Z4747 u15 15) u78 78),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u47 Z2207 47),(R (R Z5192 u63 63) u86 86),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2979 121),Z6430,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4158 u86 86) u109 109),(R Z7755 u46 46),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R (R Z4882 u63 63) u78 78) u109 109),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R Z2502 u111 111),Z5386,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3351,Z6788,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3633,(R Z7064 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4368 u63 63) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1949 u46 46),(R Z4997 u15 15),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2732 53),Z5694,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3833,Z7310,(R (R Z275 u78 78) u86 86)⟩,⟨Z1195,Z4649,Z1195,Z1195⟩,⟨Z2070,(R Z5084 u86 86),Z2070,Z2070⟩,⟨Z2898,Z5966,Z2898,Z2898⟩⟩,⟨⟨Z493,(R (R Z4063 u15 15) u91 91),Z7520,Z493⟩,⟨Z1436,(R Z4778 u78 78),Z1436,Z1436⟩,⟨Z2252,(R Z5234 u63 63),Z2252,Z2252⟩,⟨(R u121 Z3039 121),Z6552,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z732,(R (R Z4188 u63 63) u86 86),(R (R (R Z7839 u46 46) u64 64) u128 128),Z732⟩,⟨Z1735,(R (R Z4905 u15 15) u86 86),Z1735,Z1735⟩,⟨Z2582,(R Z5417 u63 63),Z2582,Z2582⟩,⟨Z3413,Z6819,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3689,Z7107,(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),Z4402,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1972,(R Z5023 u15 15),Z1972,Z1972⟩,⟨(R u117 Z2751 117),(R Z5751 u63 63),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z330,Z3878,(R Z7358 u46 46),Z330⟩,⟨(R u121 Z1280 121),Z4688,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5114 u63 63) u86 86),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2927 57),Z6130,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4100 u15 15),(R (R Z7596 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1498,(R (R Z4806 u78 78) u91 91),Z1498,Z1498⟩,⟨Z2278,(R Z5297 u63 63),Z2278,Z2278⟩,⟨(R Z3100 u128 128),(R (R Z6710 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4230,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1789,(R Z4925 u15 15),Z1789,Z1789⟩,⟨Z2639,(R Z5492 u91 91),Z2639,Z2639⟩,⟨Z3456,(R Z6870 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3750,(R (R Z7172 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1090,Z4490,Z1090,Z1090⟩,⟨Z2010,(R Z5039 u15 15),Z2010,Z2010⟩,⟨(R u117 Z2784 117),(R Z5819 u109 109),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3985 u78 78),Z7423,(R u68 Z366 68)⟩,⟨Z1319,(R Z4727 u63 63),Z1319,Z1319⟩,⟨(R u106 Z2181 106),(R (R Z5164 u63 63) u86 86),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2943 121),Z6302,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4121 u86 86),(R (R Z7677 u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z4851 u78 78) u109 109),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u47 Z2402 47),Z5334,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6746,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4270,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),(R Z4947 u15 15),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2672,Z5538,Z2672,Z2672⟩,⟨Z3531,(R (R Z6945 u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,(R (R Z6970 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z879,Z4285,Z879,Z879⟩,⟨(R u68 Z1848 68),(R (R Z4952 u15 15) u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2690,(R Z5559 u109 109),Z2690,Z2690⟩⟩,⟨⟨(R u68 Z170 68),Z3763,Z7181,(R u68 Z170 68)⟩,⟨Z1100,(R Z4510 u63 63),Z1100,Z1100⟩,⟨Z2026,(R Z5044 u15 15),Z2026,Z2026⟩,⟨(R u53 Z2807 53),(R Z5828 u109 109),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z3993 u78 78),(R (R Z7443 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1328,(R (R Z4734 u15 15) u78 78),Z1328,Z1328⟩,⟨(R u106 Z2186 106),(R (R (R Z5171 u63 63) u86 86) u109 109),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2948 57),(R (R Z6348 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z618,(R Z4128 u86 86),(R Z7693 u46 46),Z618⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z4857 u78 78),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2454,(R Z5355 u109 109),Z2454,Z2454⟩,⟨(R Z3206 u128 128),Z6764,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3585,Z7037,(R u65 Z27 65)⟩,⟨Z938,(R Z4316 u91 91),Z938,Z938⟩,⟨(R u117 Z1907 117),(R Z4972 u15 15),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2713,Z5658,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z218 65),Z3805,(R (R Z7271 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u95 Z1166 95),(R Z4620 u63 63),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨Z2055,(R Z5064 u86 86),Z2055,Z2055⟩,⟨Z2857,(R Z5862 u63 63),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4045 u63 63) u78 78),(R (R Z7500 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1398,(R (R Z4752 u78 78) u86 86),Z1398,Z1398⟩,⟨Z2225,Z5202,Z2225,Z2225⟩,⟨(R u57 Z3001 57),(R (R Z6490 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z657,(R Z4170 u86 86),(R (R (R Z7765 u46 46) u64 64) u128 128),Z657⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z4889 u78 78),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5396 u63 63) u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3359,Z6795,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3644,Z7076,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),Z4380,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1959,(R Z5003 u15 15),Z1959,Z1959⟩,⟨(R u117 Z2739 117),(R Z5706 u63 63),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z291,Z3859,(R Z7328 u46 46),Z291⟩,⟨(R u96 Z1226 96),Z4668,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2077,(R (R Z5090 u86 86) u91 91),Z2077,Z2077⟩,⟨Z2908,(R Z6016 u46 46),Z2908,Z2908⟩⟩,⟨⟨Z523,(R Z4068 u15 15),(R (R Z7556 u64 64) u128 128),Z523⟩,⟨(R Z1469 u31 31),(R Z4790 u78 78),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2265 u42 42),(R Z5257 u63 63),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R Z3074 u64 64),(R (R Z6625 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u95 Z739 95),(R Z4196 u91 91),(R u95 Z739 95),(R u95 Z739 95)⟩,⟨(R u106 Z1746 106),(R (R Z4912 u15 15) u86 86),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2602,(R Z5443 u91 91),Z2602,Z2602⟩,⟨Z3424,(R Z6835 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3725,(R (R Z7127 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),Z4410,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1977,(R (R Z5028 u15 15) u63 63),Z1977,Z1977⟩,⟨(R u53 Z2756 53),(R Z5801 u63 63),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3910,(R (R Z7387 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1302,Z4702,Z1302,Z1302⟩,⟨(R u106 Z2164 106),(R Z5133 u86 86),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2932 121),Z6182,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4108 u15 15),(R Z7639 u46 46),(R u4 Z563 4)⟩,⟨Z1508,(R (R Z4818 u78 78) u109 109),Z1508,Z1508⟩,⟨(R u106 Z2284 106),(R Z5311 u63 63),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3105,(R (R Z6730 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u96 Z794 96),Z4248,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1808,(R Z4932 u15 15),Z1808,Z1808⟩,⟨Z2658,(R (R Z5505 u63 63) u91 91),Z2658,Z2658⟩,⟨Z3475,(R Z6879 u46 46),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3548,Z6986,(R u1 Z12 1)⟩,⟨Z888,Z4290,Z888,Z888⟩,⟨(R u68 Z1857 68),(R (R (R Z4958 u15 15) u91 91) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2695,(R Z5564 u109 109),Z2695,Z2695⟩⟩,⟨⟨(R u68 Z174 68),Z3780,Z7191,(R u68 Z174 68)⟩,⟨Z1130,Z4530,Z1130,Z1130⟩,⟨Z2030,(R Z5049 u15 15),Z2030,Z2030⟩,⟨(R u53 Z2819 53),(R (R Z5837 u63 63) u109 109),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z387,(R Z4005 u78 78),Z7451,Z387⟩,⟨Z1336,(R (R Z4739 u15 15) u78 78),Z1336,Z1336⟩,⟨Z2191,(R Z5181 u86 86),Z2191,Z2191⟩,⟨(R u57 Z2955 57),Z6362,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4133 u86 86),(R (R Z7726 u64 64) u128 128),(R Z625 u15 15)⟩,⟨(R u95 Z1599 95),(R (R Z4875 u63 63) u78 78),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨Z2472,Z5359,Z2472,Z2472⟩,⟨(R (R Z3258 u111 111) u128 128),Z6773,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R (R Z7052 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z964 u91 91),(R Z4350 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1924,(R Z4976 u15 15),Z1924,Z1924⟩,⟨Z2717,(R Z5679 u63 63),Z2717,Z2717⟩⟩,⟨⟨Z243,Z3823,(R (R Z7292 u64 64) u128 128),Z243⟩,⟨(R u95 Z1173 95),(R Z4633 u109 109),(R u95 Z1173 95),(R u95 Z1173 95)⟩,⟨Z2061,(R Z5074 u86 86),Z2061,Z2061⟩,⟨Z2878,(R Z5868 u63 63),Z2878,Z2878⟩⟩,⟨⟨Z461,(R (R Z4052 u15 15) u86 86),Z7506,Z461⟩,⟨(R Z1415 u32 32),(R (R Z4759 u78 78) u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2237 u111 111),(R Z5207 u63 63),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3014 57),Z6494,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z664,(R Z4177 u86 86),(R (R (R Z7814 u46 46) u64 64) u128 128),Z664⟩,⟨(R u65 Z1692 65),(R (R Z4897 u63 63) u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5402 u63 63),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3376,(R Z6802 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3671,(R (R Z7081 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R Z4390 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1964,(R Z5007 u15 15),Z1964,Z1964⟩,⟨(R u117 Z2743 117),(R Z5728 u109 109),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z316,Z3866,(R Z7339 u46 46),Z316⟩,⟨(R u57 Z1239 57),Z4677,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2081,(R Z5103 u86 86),Z2081,Z2081⟩,⟨(R u57 Z2916 57),Z6062,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z541,(R Z4087 u15 15),Z7576,Z541⟩,⟨(R Z1473 u31 31),(R Z4795 u78 78),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u106 Z2270 106),Z5283,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3087,(R (R Z6670 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u95 Z748 95),Z4205,(R u95 Z748 95),(R u95 Z748 95)⟩,⟨Z1761,(R (R Z4916 u15 15) u86 86),Z1761,Z1761⟩,⟨Z2609,(R (R Z5463 u63 63) u91 91),Z2609,Z2609⟩,⟨Z3430,(R Z6844 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3732,Z7135,(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),(R Z4417 u63 63),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u47 Z1986 47),(R (R Z5032 u15 15) u109 109),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2760 53),(R Z5810 u63 63),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3974 u15 15) u78 78),Z7399,(R u4 Z346 4)⟩,⟨Z1311,(R Z4708 u63 63),Z1311,Z1311⟩,⟨(R u106 Z2173 106),(R (R Z5137 u63 63) u86 86),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2936 121),Z6234,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4113 u15 15),(R (R Z7651 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1518,(R Z4823 u78 78),Z1518,Z1518⟩,⟨(R u47 Z2306 47),(R (R Z5319 u91 91) u109 109),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6736,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z811,(R Z4254 u91 91),Z811,Z811⟩,⟨Z1816,(R (R Z4936 u15 15) u63 63),Z1816,Z1816⟩,⟨Z2663,Z5525,Z2663,Z2663⟩,⟨Z3498,Z6904,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R (R Z7015 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R Z913 u86 86),Z4298,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1863 68),(R (R Z4962 u15 15) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2700,(R Z5571 u63 63),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z186 1),Z3786,(R (R Z7237 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R Z1155 u31 31),(R Z4549 u63 63),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2036,(R (R Z5053 u15 15) u63 63),Z2036,Z2036⟩,⟨(R u117 Z2835 117),(R Z5849 u63 63),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4024 u78 78),(R Z7475 u46 46),(R u65 Z415 65)⟩,⟨Z1340,(R (R Z4744 u15 15) u78 78),Z1340,Z1340⟩,⟨Z2198,(R Z5188 u86 86),Z2198,Z2198⟩,⟨(R u121 Z2976 121),Z6410,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4142 u86 86),Z7749,(R (R Z647 u78 78) u109 109)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z4879 u78 78) u109 109),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2495,(R Z5365 u109 109),Z2495,Z2495⟩,⟨Z3335,Z6781,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3613,Z7058,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z4365 u63 63) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1946 u46 46),(R Z4993 u15 15),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2725 53),Z5688,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z251,Z3829,Z7302,Z251⟩,⟨Z1185,(R (R Z4646 u63 63) u109 109),Z1185,Z1185⟩,⟨Z2066,(R (R Z5080 u86 86) u109 109),Z2066,Z2066⟩,⟨(R Z2885 u64 64),Z5958,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4058 u15 15),(R (R Z7511 u64 64) u128 128),(R u106 Z476 106)⟩,⟨(R u96 Z1432 96),(R (R Z4764 u78 78) u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2241 u111 111),(R (R Z5221 u63 63) u91 91),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3028 121),Z6540,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4185 u63 63) u86 86),(R (R (R Z7829 u46 46) u64 64) u128 128),(R Z676 u46 46)⟩,⟨Z1712,(R (R Z4902 u63 63) u78 78),Z1712,Z1712⟩,⟨Z2560,Z5413,Z2560,Z2560⟩,⟨Z3386,(R Z6814 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3677,(R (R Z7094 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),Z4397,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1969,(R (R Z5011 u15 15) u63 63),Z1969,Z1969⟩,⟨(R u117 Z2748 117),(R Z5742 u63 63),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z327,Z3875,(R (R Z7352 u64 64) u128 128),Z327⟩,⟨(R u121 Z1270 121),Z4682,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2100 57),(R Z5111 u86 86),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2921 57),Z6110,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z546,(R Z4095 u15 15),(R (R Z7587 u64 64) u128 128),Z546⟩,⟨Z1481,(R (R Z4802 u78 78) u91 91),Z1481,Z1481⟩,⟨Z2274,Z5292,Z2274,Z2274⟩,⟨Z3094,(R (R (R Z6697 u46 46) u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R Z780 u15 15),Z4226,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1782,(R (R (R Z4920 u15 15) u63 63) u86 86),Z1782,Z1782⟩,⟨Z2623,(R (R Z5482 u91 91) u109 109),Z2623,Z2623⟩,⟨Z3451,(R (R Z6862 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3738,(R (R Z7162 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R Z1070 u86 86),(R Z4482 u109 109),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2004,(R Z5036 u15 15),Z2004,Z2004⟩,⟨(R u117 Z2780 117),(R Z5816 u63 63),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z3980 u78 78) u86 86),Z7412,(R u4 Z353 4)⟩,⟨Z1315,Z4722,Z1315,Z1315⟩,⟨(R u106 Z2177 106),(R (R Z5147 u63 63) u86 86),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2940 121),Z6256,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4118 u15 15) u63 63),Z7671,(R u68 Z586 68)⟩,⟨(R u96 Z1530 96),(R Z4842 u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2388,Z5328,Z2388,Z2388⟩,⟨(R (R Z3179 u46 46) u64 64),Z6742,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4260,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1827 4),(R Z4943 u15 15),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2668,(R Z5531 u63 63),Z2668,Z2668⟩,⟨Z3527,(R (R Z6931 u64 64) u128 128),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R (R Z7026 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z917,Z4306,Z917,Z917⟩,⟨(R u53 Z1879 53),(R Z4967 u15 15),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2706,(R Z5583 u63 63),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z208 65),Z3797,Z7250,(R u65 Z208 65)⟩,⟨(R u95 Z1160 95),(R Z4589 u109 109),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z2046,(R Z5057 u86 86),Z2046,Z2046⟩,⟨(R u117 Z2845 117),(R Z5856 u63 63),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4033 u78 78),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1367 u31 31),(R (R Z4748 u15 15) u78 78),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2217,(R Z5193 u91 91),Z2217,Z2217⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z6446 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4161 u86 86),(R (R Z7758 u64 64) u128 128),(R Z651 u109 109)⟩,⟨(R u96 Z1643 96),(R Z4884 u78 78),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2503 u111 111) u128 128),Z5388,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3352,(R Z6789 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3635,(R (R Z7067 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),Z4373,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1950 u46 46),(R Z4998 u15 15),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2735 53),Z5695,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3835,Z7315,(R Z277 u86 86)⟩,⟨(R Z1203 u32 32),Z4650,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2071,(R Z5085 u86 86),Z2071,Z2071⟩,⟨Z2901,Z5970,Z2901,Z2901⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4064 u15 15) u91 91),(R (R Z7521 u64 64) u128 128),(R Z514 u15 15)⟩,⟨(R u96 Z1438 96),(R (R Z4783 u63 63) u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2259,Z5247,Z2259,Z2259⟩,⟨(R Z3050 u91 91),(R Z6556 u46 46),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z733,Z4189,(R (R Z7842 u64 64) u128 128),Z733⟩,⟨(R Z1736 u42 42),(R (R (R Z4906 u15 15) u86 86) u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2583,(R Z5419 u91 91),Z2583,Z2583⟩,⟨Z3415,Z6823,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3690,Z7112,(R u4 Z148 4)⟩,⟨(R u68 Z1015 68),Z4405,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1973,(R Z5024 u15 15),Z1973,Z1973⟩,⟨(R u117 Z2752 117),(R Z5752 u63 63),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z332,Z3879,(R (R Z7361 u64 64) u128 128),Z332⟩,⟨(R Z1282 u91 91),(R Z4689 u63 63),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5127 u86 86),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2928 57),Z6140,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4101 u15 15),(R (R Z7617 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1500,(R (R Z4807 u78 78) u91 91),Z1500,Z1500⟩,⟨(R u106 Z2279 106),(R Z5302 u63 63),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3101 u128 128),(R (R Z6712 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u96 Z790 96),Z4234,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1790,(R Z4926 u15 15),Z1790,Z1790⟩,⟨Z2644,(R (R Z5493 u63 63) u91 91),Z2644,Z2644⟩,⟨Z3469,Z6872,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3756,Z7173,(R u68 Z166 68)⟩,⟨Z1093,Z4497,Z1093,Z1093⟩,⟨Z2013,(R Z5040 u15 15),Z2013,Z2013⟩,⟨(R u117 Z2785 117),(R (R Z5822 u63 63) u109 109),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3986 u78 78),Z7424,(R u68 Z367 68)⟩,⟨Z1320,(R Z4729 u63 63),Z1320,Z1320⟩,⟨(R u106 Z2182 106),(R (R Z5165 u86 86) u109 109),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2944 121),Z6306,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4122 u86 86),(R (R Z7681 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z4852 u78 78),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u47 Z2403 47),Z5336,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3183 u46 46),(R (R Z6747 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u65 Z854 65),Z4280,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1834 4),(R Z4948 u15 15),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2673,(R Z5541 u63 63),Z2673,Z2673⟩,⟨Z3533,Z6954,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3540,Z6976,(R u1 Z7 1)⟩,⟨Z882,Z4286,Z882,Z882⟩,⟨(R u68 Z1851 68),(R (R Z4954 u15 15) u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2692,(R Z5560 u109 109),Z2692,Z2692⟩⟩,⟨⟨(R u68 Z171 68),Z3775,(R Z7184 u46 46),(R u68 Z171 68)⟩,⟨Z1101,(R Z4511 u63 63),Z1101,Z1101⟩,⟨(R Z2027 u111 111),(R (R Z5046 u15 15) u63 63),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2809 53),(R (R Z5831 u63 63) u109 109),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3994 u78 78),Z7447,(R u68 Z378 68)⟩,⟨Z1329,(R (R Z4735 u15 15) u78 78),Z1329,Z1329⟩,⟨(R u106 Z2187 106),(R Z5173 u86 86),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2950 57),Z6350,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z619,(R (R Z4129 u86 86) u91 91),(R (R Z7696 u64 64) u128 128),Z619⟩,⟨(R u96 (R u95 Z1589 95) 96),(R (R Z4858 u63 63) u78 78),(R u96 (R u95 Z1589 95) 96),(R u96 (R u95 Z1589 95) 96)⟩,⟨(R u47 Z2459 47),Z5356,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R Z3207 u128 128),Z6767,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3586,Z7038,(R u65 Z28 65)⟩,⟨Z940,(R Z4322 u91 91),Z940,Z940⟩,⟨(R u117 Z1909 117),(R Z4973 u15 15),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2714,Z5659,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z219 65),Z3806,(R (R Z7282 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1167,(R Z4621 u109 109),Z1167,Z1167⟩,⟨Z2058,(R (R Z5065 u86 86) u109 109),Z2058,Z2058⟩,⟨Z2859,(R Z5865 u63 63),Z2859,Z2859⟩⟩,⟨⟨Z436,(R (R Z4046 u63 63) u78 78),Z7501,Z436⟩,⟨Z1403,(R (R Z4754 u78 78) u86 86),Z1403,Z1403⟩,⟨Z2230,Z5203,Z2230,Z2230⟩,⟨(R u57 Z3002 57),(R (R Z6491 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z658,(R Z4172 u86 86),(R (R Z7768 u64 64) u128 128),Z658⟩,⟨Z1659,(R Z4891 u78 78),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5397,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3372,Z6796,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3645,Z7077,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),Z4385,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1961,(R (R Z5004 u15 15) u109 109),Z1961,Z1961⟩,⟨(R u117 Z2740 117),(R Z5707 u63 63),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3860,(R (R Z7331 u64 64) u128 128),(R Z302 u15 15)⟩,⟨(R u96 Z1228 96),(R Z4670 u63 63),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2078,(R (R (R Z5094 u86 86) u91 91) u109 109),Z2078,Z2078⟩,⟨(R Z2909 u128 128),(R (R Z6028 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z526,(R Z4076 u15 15),(R (R (R Z7563 u46 46) u64 64) u128 128),Z526⟩,⟨(R Z1470 u31 31),(R (R Z4791 u78 78) u109 109),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2266 u42 42),Z5261,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3075 u64 64),(R (R Z6628 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z742,Z4197,Z742,Z742⟩,⟨(R u106 Z1749 106),(R (R (R Z4913 u15 15) u86 86) u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2605,(R (R Z5446 u91 91) u109 109),Z2605,Z2605⟩,⟨Z3425,(R (R Z6838 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3726,Z7131,(R u4 Z155 4)⟩,⟨(R u53 Z1032 53),Z4412,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u47 Z1982 47),(R (R Z5029 u15 15) u109 109),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2757 53),Z5803,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3926,(R (R Z7391 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1305,Z4704,Z1305,Z1305⟩,⟨(R u106 Z2166 106),(R Z5134 u86 86),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2933 121),Z6184,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4109 u15 15),Z7641,(R u4 Z564 4)⟩,⟨Z1509,(R Z4819 u78 78),Z1509,Z1509⟩,⟨Z2285,(R Z5312 u63 63),Z2285,Z2285⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6732,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4249 u63 63),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1813,(R Z4933 u15 15),Z1813,Z1813⟩,⟨Z2659,(R (R Z5507 u63 63) u91 91),Z2659,Z2659⟩,⟨Z3489,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R (R Z6991 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z899,Z4291,Z899,Z899⟩,⟨(R u68 Z1859 68),(R (R Z4959 u15 15) u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2697,(R (R Z5565 u63 63) u109 109),Z2697,Z2697⟩⟩,⟨⟨Z175,Z3782,(R (R Z7201 u64 64) u128 128),Z175⟩,⟨Z1135,Z4540,Z1135,Z1135⟩,⟨Z2032,(R (R Z5050 u15 15) u63 63),Z2032,Z2032⟩,⟨(R u53 Z2822 53),Z5838,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4016 u78 78),(R (R Z7452 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1337,(R (R Z4740 u15 15) u78 78),Z1337,Z1337⟩,⟨Z2193,(R (R Z5182 u63 63) u86 86),Z2193,Z2193⟩,⟨(R u121 Z2973 121),Z6364,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z637,(R Z4134 u86 86),(R (R (R Z7729 u46 46) u64 64) u128 128),Z637⟩,⟨(R u95 (R Z1605 u91 91) 95),(R (R Z4876 u78 78) u109 109),(R u95 (R Z1605 u91 91) 95),(R u95 (R Z1605 u91 91) 95)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5360,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3317,Z6774,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,Z7053,(R u65 Z32 65)⟩,⟨Z966,(R Z4354 u91 91),Z966,Z966⟩,⟨Z1931,(R Z4977 u15 15),Z1931,Z1931⟩,⟨Z2718,(R Z5683 u109 109),Z2718,Z2718⟩⟩,⟨⟨Z248,Z3826,Z7295,Z248⟩,⟨(R u95 Z1175 95),(R Z4637 u109 109),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨Z2062,(R Z5076 u86 86),Z2062,Z2062⟩,⟨(R Z2880 u64 64),(R Z5870 u63 63),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4054 u15 15),Z7507,(R Z462 u42 42)⟩,⟨(R Z1419 u32 32),(R (R (R Z4760 u78 78) u86 86) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2238 u111 111),(R Z5208 u91 91),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3015 57),Z6496,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z666,(R Z4178 u86 86),(R (R Z7817 u64 64) u128 128),Z666⟩,⟨(R u65 Z1698 65),(R Z4898 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5406,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3382,(R (R Z6805 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3672,Z7085,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4392 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1965,(R Z5008 u15 15),Z1965,Z1965⟩,⟨(R u117 Z2744 117),(R (R Z5731 u63 63) u109 109),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z317,Z3868,(R (R Z7342 u64 64) u128 128),Z317⟩,⟨(R u57 Z1242 57),Z4678,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2082,(R (R Z5107 u86 86) u109 109),Z2082,Z2082⟩,⟨(R u57 Z2917 57),(R (R Z6098 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4088 u15 15),(R (R Z7577 u64 64) u128 128),(R Z543 u91 91)⟩,⟨(R u95 Z1474 95),(R Z4797 u78 78),(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R u106 Z2271 106),(R Z5284 u63 63),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3088,(R (R Z6672 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R Z753 u111 111),Z4206,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1765,(R (R Z4917 u15 15) u86 86),Z1765,Z1765⟩,⟨Z2610,(R Z5479 u91 91),Z2610,Z2610⟩,⟨Z3441,Z6846,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3733,(R (R Z7136 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u117 Z1064 117),(R Z4418 u63 63),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1990,(R (R Z5033 u15 15) u109 109),Z1990,Z1990⟩,⟨(R u53 Z2761 53),Z5812,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3976 u15 15) u78 78),Z7400,(R u4 Z347 4)⟩,⟨Z1312,(R Z4717 u63 63),Z1312,Z1312⟩,⟨(R u106 Z2174 106),(R Z5139 u86 86),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2937 121),Z6238,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4114 u15 15),Z7662,(R u68 Z580 68)⟩,⟨Z1519,(R Z4824 u78 78),Z1519,Z1519⟩,⟨(R Z2320 u46 46),(R Z5320 u91 91),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6737,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4256 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z4938 u15 15),Z1818,Z1818⟩,⟨Z2665,Z5526,Z2665,Z2665⟩,⟨Z3501,Z6910,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,(R Z7018 u46 46),(R u1 Z18 1)⟩,⟨Z914,Z4301,Z914,Z914⟩,⟨(R u68 Z1864 68),(R (R Z4963 u15 15) u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2703,(R Z5576 u63 63),Z2703,Z2703⟩⟩,⟨⟨(R u65 Z202 65),Z3787,Z7238,(R u65 Z202 65)⟩,⟨Z1156,(R Z4550 u63 63),Z1156,Z1156⟩,⟨Z2038,(R Z5054 u15 15),Z2038,Z2038⟩,⟨(R u117 Z2836 117),(R Z5851 u63 63),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4025 u78 78),(R (R Z7478 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1343,(R (R Z4745 u15 15) u78 78),Z1343,Z1343⟩,⟨(R u47 Z2202 47),(R (R Z5189 u63 63) u86 86),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u121 Z2977 121),Z6412,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4145 u86 86),(R Z7750 u46 46),(R (R Z648 u78 78) u109 109)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R Z4880 u78 78) u109 109),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2498,Z5366,Z2498,Z2498⟩,⟨Z3337,Z6783,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3620,Z7062,(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,(R (R Z4366 u63 63) u91 91),Z970,Z970⟩,⟨Z1947,(R (R Z4994 u15 15) u109 109),Z1947,Z1947⟩,⟨(R u53 Z2729 53),Z5689,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z254,Z3830,(R Z7303 u46 46),Z254⟩,⟨Z1186,(R (R Z4647 u63 63) u109 109),Z1186,Z1186⟩,⟨Z2067,(R Z5081 u86 86),Z2067,Z2067⟩,⟨Z2892,Z5962,Z2892,Z2892⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4061 u15 15) u91 91),Z7512,(R u106 Z482 106)⟩,⟨(R u96 Z1433 96),(R (R Z4766 u78 78) u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2242,Z5223,Z2242,Z2242⟩,⟨(R u121 Z3036 121),Z6542,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4186 u63 63) u86 86),(R (R Z7832 u64 64) u128 128),(R Z677 u46 46)⟩,⟨Z1724,(R (R Z4903 u63 63) u78 78),Z1724,Z1724⟩,⟨Z2576,(R Z5414 u63 63),Z2576,Z2576⟩,⟨Z3390,Z6816,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3679,Z7096,(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),Z4398,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1970,(R (R Z5021 u15 15) u109 109),Z1970,Z1970⟩,⟨(R u117 Z2749 117),(R Z5746 u63 63),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z328,Z3876,Z7356,Z328⟩,⟨(R u121 Z1271 121),Z4683,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2102 57),(R Z5112 u86 86),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2925 57),Z6114,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4097 u15 15),Z7589,(R u4 Z548 4)⟩,⟨(R u95 Z1485 95),(R (R Z4804 u78 78) u91 91),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2275,Z5293,Z2275,Z2275⟩,⟨Z3098,(R (R (R Z6698 u46 46) u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4228,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1787,(R (R Z4922 u15 15) u91 91),Z1787,Z1787⟩,⟨Z2634,(R (R (R Z5487 u63 63) u91 91) u109 109),Z2634,Z2634⟩,⟨Z3454,(R Z6865 u46 46),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3739,(R (R Z7166 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1087,Z4486,Z1087,Z1087⟩,⟨Z2007,(R Z5037 u15 15),Z2007,Z2007⟩,⟨(R u117 Z2781 117),(R Z5817 u109 109),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3982 u78 78),Z7417,(R u68 Z361 68)⟩,⟨Z1316,(R Z4725 u63 63),Z1316,Z1316⟩,⟨(R u106 Z2178 106),(R Z5162 u86 86),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2941 121),(R (R Z6292 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4119 u15 15) u63 63),(R (R Z7672 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1533,(R Z4847 u78 78),Z1533,Z1533⟩,⟨(R u106 Z2391 106),(R Z5332 u109 109),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3180 u64 64),Z6743,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4265,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),(R (R Z4944 u15 15) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2669,(R Z5534 u109 109),Z2669,Z2669⟩,⟨Z3528,Z6934,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3577,(R (R Z7030 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z926,(R Z4309 u63 63),Z926,Z926⟩,⟨(R u53 Z1885 53),(R Z4968 u15 15),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2707,(R Z5585 u63 63),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z212 65),Z3799,Z7252,(R u65 Z212 65)⟩,⟨Z1162,Z4610,Z1162,Z1162⟩,⟨Z2047,(R (R Z5058 u86 86) u91 91),Z2047,Z2047⟩,⟨(R u117 Z2846 117),(R Z5859 u63 63),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4037 u78 78),(R (R Z7488 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1394,(R (R Z4749 u15 15) u78 78),Z1394,Z1394⟩,⟨Z2219,Z5194,Z2219,Z2219⟩,⟨(R u121 Z2981 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z653,(R Z4162 u86 86),(R Z7759 u46 46),Z653⟩,⟨(R u96 Z1644 96),(R Z4885 u78 78),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z5389 u63 63),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3353,Z6791,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3639,Z7070,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),Z4374,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1952,(R Z4999 u15 15),Z1952,Z1952⟩,⟨(R u53 Z2736 53),(R Z5697 u63 63),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3837,(R Z7316 u46 46),(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1207 u32 32),Z4652,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2072,(R Z5086 u86 86),Z2072,Z2072⟩,⟨Z2904,Z5974,Z2904,Z2904⟩⟩,⟨⟨(R Z515 u15 15),(R Z4065 u15 15),(R Z7527 u46 46),(R Z515 u15 15)⟩,⟨(R u96 Z1439 96),(R (R Z4784 u78 78) u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2261,(R Z5250 u109 109),Z2261,Z2261⟩,⟨Z3052,Z6562,Z3052,Z3052⟩⟩,⟨⟨(R u95 Z734 95),Z4190,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u95 Z734 95)⟩,⟨(R Z1738 u42 42),(R (R Z4907 u15 15) u86 86),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2585,(R (R Z5423 u91 91) u109 109),Z2585,Z2585⟩,⟨Z3417,(R Z6825 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3691,(R Z7114 u46 46),(R u4 Z149 4)⟩,⟨(R u68 Z1016 68),Z4406,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1974,(R Z5025 u15 15),Z1974,Z1974⟩,⟨Z2753,(R Z5792 u109 109),Z2753,Z2753⟩⟩,⟨⟨Z333,Z3881,(R (R Z7376 u64 64) u128 128),Z333⟩,⟨Z1288,(R Z4690 u63 63),Z1288,Z1288⟩,⟨(R u121 Z2123 121),(R Z5129 u86 86),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),(R (R Z6165 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4104 u15 15),(R (R Z7622 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1505,(R (R (R Z4812 u63 63) u78 78) u91 91),Z1505,Z1505⟩,⟨(R u106 Z2280 106),Z5305,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3102,Z6716,Z3102,Z3102⟩⟩,⟨⟨Z791,Z4238,Z791,Z791⟩,⟨Z1796,(R Z4928 u15 15),Z1796,Z1796⟩,⟨Z2645,(R (R Z5498 u63 63) u91 91),Z2645,Z2645⟩,⟨Z3470,(R (R Z6873 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3757,Z7174,(R u68 Z167 68)⟩,⟨Z1097,Z4501,Z1097,Z1097⟩,⟨Z2022,(R (R Z5041 u15 15) u63 63),Z2022,Z2022⟩,⟨(R u117 Z2787 117),(R Z5823 u109 109),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3988 u78 78),Z7428,(R u68 Z371 68)⟩,⟨Z1322,(R Z4730 u63 63),Z1322,Z1322⟩,⟨(R u106 Z2183 106),(R (R Z5167 u86 86) u109 109),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2945 121),Z6310,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z595,(R Z4124 u86 86),(R (R (R Z7684 u46 46) u64 64) u128 128),Z595⟩,⟨(R u96 (R u95 Z1582 95) 96),(R Z4854 u78 78),(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,⟨(R u47 Z2406 47),Z5338,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3203,Z6749,Z3203,Z3203⟩⟩,⟨⟨Z859,(R Z4281 u109 109),Z859,Z859⟩,⟨(R u4 Z1836 4),(R Z4949 u15 15),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2674,Z5556,Z2674,Z2674⟩,⟨Z3534,(R (R Z6958 u64 64) u128 128),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3545,(R (R Z6981 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z885,Z4288,Z885,Z885⟩,⟨(R u68 Z1853 68),(R (R Z4955 u15 15) u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2693,(R Z5562 u109 109),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z172 68),Z3776,Z7186,(R u68 Z172 68)⟩,⟨Z1102,Z4520,Z1102,Z1102⟩,⟨(R Z2028 u111 111),(R Z5047 u15 15),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2810 53),(R (R Z5834 u63 63) u109 109),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4001 u78 78),Z7448,(R u68 Z379 68)⟩,⟨Z1331,(R (R (R Z4736 u15 15) u78 78) u91 91),Z1331,Z1331⟩,⟨(R u106 Z2188 106),(R Z5176 u86 86),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2951 57),Z6354,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4130 u86 86) u91 91),Z7713,(R Z620 u15 15)⟩,⟨(R u95 Z1593 95),(R (R Z4868 u78 78) u109 109),(R u95 Z1593 95),(R u95 Z1593 95)⟩,⟨(R u47 Z2461 47),Z5357,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨(R Z3208 u128 128),Z6768,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,Z7042,(R u65 Z29 65)⟩,⟨Z941,(R Z4344 u91 91),Z941,Z941⟩,⟨(R u117 Z1913 117),(R Z4974 u15 15),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2715,(R Z5662 u63 63),Z2715,Z2715⟩⟩,⟨⟨Z225,Z3808,(R (R Z7286 u64 64) u128 128),Z225⟩,⟨(R u95 Z1169 95),(R Z4625 u109 109),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2059,(R Z5070 u86 86),Z2059,Z2059⟩,⟨Z2869,Z5866,Z2869,Z2869⟩⟩,⟨⟨Z440,(R (R Z4047 u63 63) u78 78),Z7502,Z440⟩,⟨Z1404,(R (R Z4756 u78 78) u86 86),Z1404,Z1404⟩,⟨Z2235,Z5204,Z2235,Z2235⟩,⟨(R u57 Z3003 57),(R (R Z6492 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z660,(R Z4173 u86 86),(R (R Z7802 u64 64) u128 128),Z660⟩,⟨(R u1 Z1663 1),(R (R Z4893 u63 63) u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5399,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3373,Z6798,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3647,(R Z7078 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),Z4388,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1962,(R Z5005 u15 15),Z1962,Z1962⟩,⟨(R u117 Z2741 117),Z5721,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3861,Z7333,(R Z303 u15 15)⟩,⟨(R Z1231 u86 86),(R Z4672 u63 63),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2079,(R (R Z5095 u86 86) u91 91),Z2079,Z2079⟩,⟨(R Z2910 u128 128),Z6046,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z532,(R Z4080 u15 15),(R (R Z7566 u64 64) u128 128),Z532⟩,⟨(R Z1471 u31 31),(R Z4792 u78 78),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2268 u42 42),(R Z5267 u63 63),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3076,(R (R Z6650 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u95 Z743 95),Z4198,(R u95 Z743 95),(R u95 Z743 95)⟩,⟨Z1750,(R (R Z4914 u15 15) u86 86),Z1750,Z1750⟩,⟨Z2607,(R Z5447 u91 91),Z2607,Z2607⟩,⟨Z3427,Z6842,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3727,Z7132,(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),Z4414,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1984,(R (R Z5030 u15 15) u109 109),Z1984,Z1984⟩,⟨(R u53 Z2758 53),(R Z5806 u63 63),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3963,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1309,(R Z4705 u63 63),Z1309,Z1309⟩,⟨(R u106 Z2167 106),(R Z5135 u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2934 121),Z6194,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4110 u15 15),(R (R Z7642 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1510,(R Z4820 u78 78),Z1510,Z1510⟩,⟨Z2287,(R Z5313 u91 91),Z2287,Z2287⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6733,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4250 u63 63),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1814,(R Z4934 u15 15),Z1814,Z1814⟩,⟨Z2660,(R (R Z5508 u63 63) u91 91),Z2660,Z2660⟩,⟨Z3491,(R (R Z6883 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,(R Z6997 u46 46),(R u1 Z14 1)⟩,⟨Z905,Z4294,Z905,Z905⟩,⟨(R u68 Z1860 68),(R (R Z4960 u15 15) u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2698,Z5568,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z176 1),Z3783,Z7205,(R u1 Z176 1)⟩,⟨(R Z1151 u31 31),Z4542,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2033,(R Z5051 u15 15),Z2033,Z2033⟩,⟨(R u117 Z2833 117),(R Z5842 u63 63),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4017 u78 78) u109 109),(R (R Z7467 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1338,(R (R Z4742 u15 15) u78 78),Z1338,Z1338⟩,⟨(R u47 Z2194 47),(R Z5184 u86 86),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2974 121),(R (R Z6398 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z639,(R Z4136 u86 86),(R (R Z7732 u64 64) u128 128),Z639⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z4877 u78 78) u109 109),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2491,(R Z5362 u63 63),Z2491,Z2491⟩,⟨Z3319,(R Z6775 u46 46),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3595,Z7056,(R u65 Z33 65)⟩,⟨(R Z967 u91 91),(R Z4358 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1937,(R (R Z4978 u15 15) u63 63),Z1937,Z1937⟩,⟨(R u53 Z2722 53),(R (R Z5686 u63 63) u109 109),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z249,Z3827,Z7297,Z249⟩,⟨Z1178,(R Z4638 u109 109),Z1178,Z1178⟩,⟨Z2064,(R Z5077 u86 86),Z2064,Z2064⟩,⟨(R Z2881 u64 64),(R Z5871 u63 63),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4056 u15 15),(R Z7508 u46 46),(R Z464 u42 42)⟩,⟨(R Z1420 u32 32),(R (R Z4761 u78 78) u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2239,(R Z5210 u91 91),Z2239,Z2239⟩,⟨(R u121 Z3026 121),(R (R Z6530 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z669,(R Z4180 u86 86),(R Z7819 u46 46),Z669⟩,⟨(R u65 Z1700 65),(R Z4899 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5407 u63 63),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3384,Z6806,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3674,Z7087,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),Z4393,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1966,(R Z5009 u15 15),Z1966,Z1966⟩,⟨(R u117 Z2745 117),Z5734,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z322,Z3873,Z7343,Z322⟩,⟨(R u57 Z1248 57),Z4679,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R Z5108 u86 86),Z2083,Z2083⟩,⟨(R u57 Z2918 57),(R (R Z6100 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4092 u15 15) u109 109),Z7578,(R Z544 u91 91)⟩,⟨(R u95 Z1476 95),(R (R Z4798 u63 63) u78 78),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u106 Z2272 106),(R Z5286 u109 109),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3092,(R (R Z6686 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z758,Z4220,Z758,Z758⟩,⟨Z1771,(R (R Z4918 u15 15) u86 86),Z1771,Z1771⟩,⟨Z2611,(R (R Z5480 u63 63) u91 91),Z2611,Z2611⟩,⟨Z3445,(R (R Z6847 u64 64) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3735,(R (R Z7151 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R Z4420 u63 63),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u47 Z1995 47),(R (R Z5034 u15 15) u109 109),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2762 53),(R Z5813 u63 63),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z3977 u78 78) u86 86),Z7401,(R u4 Z351 4)⟩,⟨Z1313,(R Z4718 u63 63),Z1313,Z1313⟩,⟨(R u106 Z2175 106),(R (R Z5140 u86 86) u109 109),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2938 121),Z6253,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4116 u15 15),(R Z7663 u46 46),(R u68 Z581 68)⟩,⟨Z1520,(R (R Z4825 u63 63) u78 78),Z1520,Z1520⟩,⟨(R u106 Z2385 106),(R Z5323 u91 91),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6738,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4257,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1822 4),(R Z4940 u15 15),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,Z5528,Z2666,Z2666⟩,⟨Z3503,(R (R Z6916 u64 64) u128 128),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R (R Z7021 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z915 u86 86),Z4302,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1871,(R (R Z4964 u15 15) u91 91),Z1871,Z1871⟩,⟨Z2704,(R Z5580 u63 63),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z206 65),Z3789,Z7243,(R u65 Z206 65)⟩,⟨(R u95 Z1157 95),(R Z4551 u63 63),(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨Z2042,(R (R Z5055 u15 15) u63 63),Z2042,Z2042⟩,⟨(R u117 Z2843 117),(R Z5852 u63 63),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4026 u78 78),(R (R Z7482 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1349,(R (R Z4746 u15 15) u78 78),Z1349,Z1349⟩,⟨Z2204,(R (R Z5191 u63 63) u86 86),Z2204,Z2204⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6422,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4157 u86 86) u109 109),(R (R Z7753 u64 64) u128 128),(R (R Z649 u78 78) u109 109)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z4881 u78 78) u109 109),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z5372 u63 63),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3341,Z6787,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3632,Z7063,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4367 u63 63) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1948 u46 46),(R Z4995 u15 15),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2731 53),(R Z5692 u63 63),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z258,Z3832,(R (R Z7306 u64 64) u128 128),Z258⟩,⟨Z1189,(R (R Z4648 u63 63) u109 109),Z1189,Z1189⟩,⟨Z2068,(R Z5082 u86 86),Z2068,Z2068⟩,⟨Z2895,Z5965,Z2895,Z2895⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4062 u15 15) u91 91),(R Z7518 u46 46),(R Z487 u78 78)⟩,⟨Z1435,(R (R (R Z4767 u63 63) u78 78) u86 86),Z1435,Z1435⟩,⟨Z2248,Z5229,Z2248,Z2248⟩,⟨(R u121 Z3037 121),Z6550,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4187 u63 63) u86 86),(R (R Z7836 u64 64) u128 128),(R Z678 u46 46)⟩,⟨(R Z1734 u42 42),(R (R Z4904 u15 15) u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2581,(R Z5416 u63 63),Z2581,Z2581⟩,⟨Z3412,(R (R Z6817 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3684,(R (R Z7106 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u68 Z1012 68),Z4400,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1971,(R Z5022 u15 15),Z1971,Z1971⟩,⟨(R u117 Z2750 117),(R Z5749 u63 63),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z329,Z3877,Z7357,Z329⟩,⟨(R u121 Z1279 121),Z4686,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5113 u86 86),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2926 57),Z6126,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4098 u15 15),(R Z7593 u46 46),(R u4 Z551 4)⟩,⟨(R u95 Z1487 95),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2276,Z5294,Z2276,Z2276⟩,⟨(R Z3099 u128 128),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4229,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1788,(R Z4923 u15 15),Z1788,Z1788⟩,⟨Z2635,(R Z5488 u91 91),Z2635,Z2635⟩,⟨Z3455,(R (R Z6868 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3741,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1088,Z4489,Z1088,Z1088⟩,⟨Z2009,(R Z5038 u15 15),Z2009,Z2009⟩,⟨(R u117 Z2782 117),(R Z5818 u109 109),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3984 u78 78),(R (R Z7422 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1317,(R Z4726 u63 63),Z1317,Z1317⟩,⟨(R u106 Z2180 106),(R Z5163 u86 86),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2942 121),Z6294,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4120 u15 15) u63 63),(R Z7674 u46 46),(R u68 Z589 68)⟩,⟨(R u96 Z1539 96),(R (R Z4848 u63 63) u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2398 u78 78) u109 109),Z5333,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6744 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4266,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),(R Z4945 u15 15),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2671,Z5535,Z2671,Z2671⟩,⟨Z3530,Z6940,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z932,(R Z4310 u63 63),Z932,Z932⟩,⟨(R u117 Z1900 117),(R Z4970 u15 15),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2709,(R Z5586 u63 63),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z213 65),Z3801,(R Z7253 u46 46),(R u65 Z213 65)⟩,⟨(R u95 Z1163 95),(R Z4617 u63 63),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2050,(R Z5059 u86 86),Z2050,Z2050⟩,⟨(R u117 Z2847 117),Z5860,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4038 u78 78),Z7491,(R u65 Z428 65)⟩,⟨Z1396,(R (R (R Z4750 u15 15) u63 63) u78 78),Z1396,Z1396⟩,⟨Z2223,(R Z5200 u109 109),Z2223,Z2223⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6454,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z654,(R Z4165 u86 86),(R (R Z7762 u64 64) u128 128),Z654⟩,⟨(R u96 Z1646 96),(R Z4887 u78 78),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z5391 u109 109),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3355,(R (R Z6792 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3641,Z7071,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),Z4376,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1954,(R Z5000 u15 15),Z1954,Z1954⟩,⟨(R u117 Z2737 117),(R Z5701 u63 63),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3854,(R (R Z7319 u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨(R Z1208 u32 32),Z4656,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2073,(R (R Z5087 u63 63) u86 86),Z2073,Z2073⟩,⟨(R Z2906 u128 128),Z5986,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z517,(R Z4066 u15 15),(R (R Z7530 u64 64) u128 128),Z517⟩,⟨(R Z1444 u91 91),(R Z4785 u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2263 u42 42),Z5251,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3072,(R (R Z6566 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z736,(R Z4193 u91 91),(R (R (R Z7851 u46 46) u64 64) u128 128),Z736⟩,⟨(R u106 Z1743 106),(R (R Z4909 u15 15) u86 86),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2598,(R Z5425 u91 91),Z2598,Z2598⟩,⟨Z3420,(R (R Z6828 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3692,(R (R Z7117 u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1018,Z4408,Z1018,Z1018⟩,⟨Z1975,(R Z5026 u15 15),Z1975,Z1975⟩,⟨(R u53 Z2754 53),(R (R Z5795 u63 63) u109 109),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z334,(R Z3895 u78 78),(R (R Z7382 u64 64) u128 128),Z334⟩,⟨Z1299,(R Z4692 u63 63),Z1299,Z1299⟩,⟨(R u121 Z2125 121),(R (R Z5130 u86 86) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),(R (R Z6168 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4105 u15 15),(R (R Z7626 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1506,(R Z4815 u78 78),Z1506,Z1506⟩,⟨(R u106 Z2281 106),(R Z5306 u63 63),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3103 u128 128),Z6719,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u96 Z792 96),Z4242,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1799,(R (R Z4929 u15 15) u109 109),Z1799,Z1799⟩,⟨Z2647,(R Z5501 u91 91),Z2647,Z2647⟩,⟨Z3471,(R Z6874 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3759,Z7176,(R u68 Z168 68)⟩,⟨Z1098,Z4502,Z1098,Z1098⟩,⟨(R Z2024 u111 111),(R Z5042 u15 15),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2805 u86 86),(R Z5824 u109 109),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z3989 u78 78) u91 91),Z7429,(R u68 Z372 68)⟩,⟨Z1325,(R Z4732 u63 63),Z1325,Z1325⟩,⟨(R u106 Z2184 106),(R (R Z5168 u86 86) u109 109),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2946,Z6312,Z2946,Z2946⟩⟩,⟨⟨Z599,(R Z4125 u86 86),(R (R Z7687 u64 64) u128 128),Z599⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z4855 u78 78),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R u47 Z2412 47),(R Z5339 u63 63),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3204,(R Z6760 u46 46),Z3204,Z3204⟩⟩,⟨⟨Z864,(R Z4282 u109 109),Z864,Z864⟩,⟨(R u4 Z1837 4),(R Z4950 u15 15),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2675,Z5557,Z2675,Z2675⟩,⟨Z3536,Z6961,Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37756 ok37756)
