import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s31380 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 6715398561535624495238) (lf 8043618181331607306286) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528773) (lf 17181728848) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 127550328799258) (lf 1958091) (lf 1958091))) (node (node (lf 7379454317793767374980) (lf 1144001175831429150) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105904783) (lf 9298113878533520130106) (lf 105015105904783) (lf 105015105904783)) (node (lf 7583965257) (lf 7305586271203111387150) (lf 7583965257) (lf 7583965257)) (node (lf 974931) (lf 7010591500505180471332) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 14228168788) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1130491476929937422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384981) (lf 972865486348091412) (lf 14564384981) (lf 14564384981)) (node (lf 8389566525) (lf 882806687403638840) (lf 8389566525) (lf 8389566525))) (node (node (lf 34636696838159) (lf 1135032459483644004) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564735) (lf 1022424878559035428) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 738672807629848598) (lf 1892579) (lf 1892579)) (lf 3293467))) (node (node (node (lf 1597575) (lf 3539303) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 9298140893534214635566) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 828739301008375820) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 6789194540624220913696) (lf 8389501005) (lf 8389501005))) (node (node (lf 13758472331) (lf 810743599498428462) (lf 13758472331) (lf 13758472331)) (node (lf 91882494582086001678942224) (lf 117661971955796) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569875) (lf 1153009475066789902) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 1153049058962374692) (lf 8389566565) (lf 8389566565))) (node (node (lf 7896026205551422750854) (lf 16107217008) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 15234367508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331868874) (lf 140749299908628) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304358887647) (lf 7969876248729490063420) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 999903581619609750) (lf 112160789856286) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 105015642808479) (lf 1130522264866586662) (lf 105015642808479) (lf 105015642808479)) (node (lf 1062975421309026468) (lf 7010609507207108591638) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3440941))) (node (node (node (lf 122887) (lf 3359091) (lf 122887) (lf 122887)) (node (lf 12550791339) (lf 9298113875234985246772) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 7010555458514021908492) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 8191201133424225517600) (lf 8523735087) (lf 8523735087))) (node (node (lf 6420178585566483398790) (lf 954862085975212084) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550840499) (lf 139652607492186) (lf 12550840499) (lf 12550840499)) (node (lf 14497259716) (lf 7010609502809062080526) (lf 14497259716) (lf 14497259716)) (node (lf 2023607) (lf 1153049059096592422) (lf 2023607) (lf 2023607))) (node (node (lf 14563942553) (lf 1026932874152804428) (lf 14563942553) (lf 14563942553)) (node (lf 12416639129) (lf 1130525562327777302) (lf 12416639129) (lf 12416639129)) (node (lf 6376054815) (lf 118753162035220) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 1153040264614051902) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 9372026940224896368670) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 140754334187576) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498665) (lf 1153040261929697302) (lf 57731273498665) (lf 57731273498665)) (lf 3522871))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 8486421108292781178934) (lf 34637904994343) (lf 34637904994343)) (node (lf 129756131000460) (lf 8560262104693537964044) (lf 129756131000460) (lf 129756131000460)) (node (lf 13577312605488510795824) (lf 8191327234213792120864) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456909) (lf 1035927978913873974) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 9298140914424935563348) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415255) (lf 82468740972564) (lf 135804250415255) (lf 135804250415255)) (node (lf 15638143161) (lf 1153030368069730352) (lf 15638143161) (lf 15638143161))) (node (node (lf 18144022454295) (lf 1144030862511161428) (lf 18144022454295) (lf 18144022454295)) (node (lf 1126004373065261234) (lf 1022425977802244128) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1144036915530088606) (lf 1044917583901573142) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3326223) (lf 1153043563685855302) (lf 3326223) (lf 3326223))) (node (node (lf 1026919682161262724) (lf 16107044908) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412634141899923931268) (lf 1022435875822960708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8855486620552901755048) (lf 96762392346650) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227973)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 117659421818926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416069) (lf 1044959922616074328) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 1044957166320730138) (lf 2056395) (lf 2056395))) (node (node (lf 1812062219) (lf 1105964) (lf 1812062219) (lf 1812062219)) (node (lf 7010555477762724118670) (lf 8412697184591615311930) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 720654007852548110) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 7010609514903689986084) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517438318590189256710) (lf 14362001415) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 137998239399950) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368537) (lf 882795691481792532) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609606910140) (lf 1044936275599687736) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 88521357582479) (lf 1135039056553410672) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576082975) (lf 1022435873675477028) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731139018789) (lf 7305658333195195957270) (lf 57731139018789) (lf 57731139018789)) (lf 3277089))) (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 9297978767246163886132) (lf 11879653541) (lf 11879653541)) (node (lf 6107521091) (lf 6493929530858903093260) (lf 6107521091) (lf 6107521091)) (node (lf 16980517101) (lf 792721500716531744) (lf 16980517101) (lf 16980517101))) (node (node (lf 81604190059559036492267526) (lf 11677319175) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318457376912) (lf 131955623329876) (lf 97318457376912) (lf 97318457376912)) (node (lf 5704933397) (lf 6494001589552452780046) (lf 5704933397) (lf 5704933397)) (node (lf 7852564533) (lf 8560081975002093977638) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410071) (lf 16912523388) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651826838) (lf 127558583386132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6107603021) (lf 855787287454646292) (lf 6107603021) (lf 6107603021)) (node (lf 9445881521099733975230) (lf 999902477678149692) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1297054836638023696) (lf 125354929586206) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 860289795624386718) (lf 1022424879364341808) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 108203214782563847118798886) (lf 8191210135125922136086) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457327))) (node (node (node (lf 1171591) (lf 3506547) (lf 1171591) (lf 1171591)) (node (lf 837765199679471754) (lf 8855274924974350483510) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436448837) (lf 1153018271025725452) (lf 5436448837) (lf 5436448837)) (node (lf 16175194287) (lf 8191210140623480274976) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473615) (lf 1026919680013271092) (lf 3288473615) (lf 3288473615)) (node (lf 12282388643) (lf 139653278580836) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1153029266276384782) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 8560118009296671146032) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738740763) (lf 1080976069815566412) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 15234367514) (lf 1531963) (lf 1531963)) (node (lf 69825364451359) (lf 1044953867785797652) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227913) (lf 999906875724660804) (lf 3227913) (lf 3227913))) (node (node (lf 55528894341157) (lf 12080021548) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 138001326407740) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282160193960348811304) (lf 792721498568917018) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3277113))) (node (node (node (lf 1384583) (lf 3506559) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 9372080996614564446262) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966907023) (lf 78067070566414) (lf 14966907023) (lf 14966907023)) (node (lf 132507057856689) (lf 1153043561135718432) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1543675923) (lf 12483354682) (lf 1543675923) (lf 1543675923)) (node (lf 846777897163571364) (lf 9371972927815693402198) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 135804653068487) (lf 140747554865172) (lf 135804653068487) (lf 135804653068487)) (node (lf 135255501242552) (lf 140749300170800) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 18144022421519) (lf 1135024762902249558) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548349) (lf 1130522264463933472) (lf 1548349) (lf 1548349)) (node (lf 6376071249) (lf 6789122477532624715798) (lf 6376071249) (lf 6376071249)) (node (lf 3277077) (lf 140751984590928) (lf 3277077) (lf 3277077))) (node (node (lf 56628540203047) (lf 981901273039798316) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 140752723673156) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 101160438923290) (lf 909387) (lf 909387)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 138550143057966) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 1130531064717836382) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 738678305187987488) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 117656670355500) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 116561923440716) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 78070694494222) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 1153029267752779812) (lf 2023603) (lf 2023603))) (node (node (lf 100615985488019) (lf 14630838362) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 140752723230734) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107521051) (lf 91264834125844) (lf 6107521051) (lf 6107521051)) (node (lf 69826975227967) (lf 1153043562746331192) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 122606352326799) (lf 95668115193886) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823216672799) (lf 1022420480646676518) (lf 69823216672799) (lf 69823216672799)) (node (lf 107598678076771388835266596) (lf 7231916392896497319958) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227941))) (node (node (node (lf 106501) (lf 3539307) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 117659824472116) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 792710503452590092) (lf 13758980291) (lf 13758980291)) (node (lf 16980484301) (lf 1153018272367902752) (lf 16980484301) (lf 16980484301))) (node (node (lf 9961448981879698046982) (lf 1035923580867362862) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1080961229026295952) (lf 126458199326806) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48933972254741) (lf 7231916388498450808846) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 1153022670817132582) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893717) (lf 17046741118) (lf 5972893717) (lf 5972893717)) (node (lf 11511025036863824265240) (lf 1022405086409916438) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1024085) (lf 104458973855764) (lf 1024085) (lf 1024085)) (node (lf 17249067249) (lf 1153040264479834172) (lf 17249067249) (lf 17249067249))) (node (node (lf 1335331) (lf 139648580960286) (lf 1335331) (lf 1335331)) (node (lf 1144019320927797406) (lf 140754334122032) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 135805189808295) (lf 1153029266813255702) (lf 135805189808295) (lf 135805189808295)) (lf 3309873))) (node (node (node (lf 139271) (lf 3187075) (lf 139271) (lf 139271)) (node (lf 33538393350157) (lf 116560447045686) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827885064449117683724) (lf 7010609501709550452748) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2089199) (lf 8560172043696106668064) (lf 2089199) (lf 2089199))) (node (node (lf 5435957261) (lf 12214255621) (lf 5435957261) (lf 5435957261)) (node (lf 6863008549520194945170) (lf 138554572243056) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610110882003) (lf 1044913185855504398) (lf 122610110882003) (lf 122610110882003)) (node (lf 17249001689) (lf 1153024870511509552) (lf 17249001689) (lf 17249001689))) (node (node (lf 10404369013426501148682) (lf 981901276059746388) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 94905178124558541550600218) (lf 1022408385615937568) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245099679) (lf 140753058463764) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178765) (lf 1153040265016705092) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414894044227608580) (lf 12482723884) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 117111747289283) (lf 1022424880303865918) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175145191) (lf 87966299193370) (lf 16175145191) (lf 16175145191)) (lf 3440955))) (node (node (node (lf 1384581) (lf 10603446279) (lf 1384581) (lf 1384581)) (node (lf 97318524510351) (lf 119859250413626) (lf 97318524510351) (lf 97318524510351)) (node (lf 122059348295822) (lf 1044913185855012878) (lf 122059348295822) (lf 122059348295822)) (node (lf 9445818464107210014896) (lf 1153012775078117412) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013723795) (lf 981886982274367546) (lf 12013723795) (lf 12013723795)) (node (lf 103366442524836) (lf 9372081016405773746266) (lf 103366442524836) (lf 103366442524836)) (node (lf 8191327264458147414166) (lf 104457765601300) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 1153043562209460272) (lf 1040507) (lf 1040507))) (node (node (lf 52229017165839) (lf 1035947769988956250) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570810925) (lf 1130531060557086752) (lf 68723570810925) (lf 68723570810925)) (node (lf 729121) (lf 7305631311597431685142) (lf 729121) (lf 729121)) (node (lf 3211543) (lf 1153049062452035672) (lf 3211543) (lf 3211543))) (node (node (lf 88859811120685952419553286) (lf 1080989262411497516) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503794375) (lf 1130525565549002822) (lf 15503794375) (lf 15503794375)) (node (lf 109412288176133264657432618) (lf 140750105313306) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 9371900848231422787630) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 6493893502061884063756) (lf 15638012103) (lf 15638012103)) (node (lf 7584194605) (lf 6789149504627947126816) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887652990688889487364) (lf 131950321729580) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695688721) (lf 126457528238156) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698602707) (lf 7010483402019495477262) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 999889283538616356) (lf 1859795) (lf 1859795))) (node (node (lf 6715326495144419672198) (lf 15436128358) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 124805575901204) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331868874) (lf 96762392346644) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14093884496544365527102) (lf 7969849227131725791292) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 122608365592727) (lf 9371756724247253647390) (lf 122608365592727) (lf 122608365592727)) (node (lf 140200551866551) (lf 1022425978204897318) (lf 140200551866551) (lf 140200551866551)) (node (lf 130307497435301) (lf 1153018271696814102) (lf 130307497435301) (lf 130307497435301)) (lf 3227943))) (node (node (node (lf 1155205) (lf 3441009) (lf 1155205) (lf 1155205)) (node (lf 3154485291) (lf 131953475846196) (lf 3154485291) (lf 3154485291)) (node (lf 1794251) (lf 8560027917512914272268) (lf 1794251) (lf 1794251)) (node (lf 8523751535) (lf 8560118000500578123808) (lf 8523751535) (lf 8523751535))) (node (node (lf 96217938911371) (lf 12080685108) (lf 96217938911371) (lf 96217938911371)) (node (lf 3959857203) (lf 125358956118106) (lf 3959857203) (lf 3959857203)) (node (lf 118761551708356) (lf 8560081961807954444302) (lf 118761551708356) (lf 118761551708356)) (node (lf 7986667575) (lf 8560181054193896308774) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780631) (lf 963882479369502796) (lf 10805780631) (lf 10805780631)) (node (lf 101717107974313) (lf 1022424877619511318) (lf 101717107974313) (lf 101717107974313)) (node (lf 6376087639) (lf 107757508788244) (lf 6376087639) (lf 6376087639)) (node (lf 3195139) (lf 999903577189777470) (lf 3195139) (lf 3195139))) (node (node (lf 11208532131) (lf 8043744273325080887326) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 138001057972280) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 1044917583902015510) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473717))) (node (node (node (lf 598033) (lf 3416479) (lf 598033) (lf 598033)) (node (lf 90673421184014633310388236) (lf 126456051843126) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 112713499443340) (lf 972854491232206860) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856913457) (lf 972865486348484640) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731956877) (lf 918834388467810358) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286613) (lf 9298113888429124780108) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653084887) (lf 720658405899026452) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577667257) (lf 8191237171017337569328) (lf 16577667257) (lf 16577667257))) (node (node (lf 12617777292) (lf 1035944471588290644) (lf 12617777292) (lf 12617777292)) (node (lf 105016045559979) (lf 1022420480244023328) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114587351) (lf 855766396733440022) (lf 17114587351) (lf 17114587351)) (node (lf 3162383) (lf 999907975236288582) (lf 3162383) (lf 3162383))) (node (node (lf 125906229469349) (lf 14362001452) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840344261) (lf 140754334236734) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241481) (lf 1044925280483049498) (lf 15638241481) (lf 15638241481)) (lf 3309885))) (node (node (node (lf 1646737) (lf 981871589245796382) (lf 1646737) (lf 1646737)) (node (lf 131404458762415) (lf 138550948364346) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071978770662473870) (lf 6124994650483552600078) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1153054011597586608) (lf 792723699739787300) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10182981044251920580612) (lf 13691297868) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772698647) (lf 124803965648908) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 17180082196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 1153024871048380472) (lf 2089211) (lf 2089211))) (node (node (lf 52228882915351) (lf 1144034161046044762) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100906021045) (lf 1022413883442593828) (lf 139100906021045) (lf 139100906021045)) (node (lf 827491) (lf 8560009908611962896406) (lf 827491) (lf 827491)) (lf 3162395)) (node (node (lf 100617059360931) (lf 8043600166933097791534) (lf 100617059360931) (lf 100617059360931)) (node (lf 127008023044291) (lf 124809468690512) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941707) (lf 140750642249754) (lf 1941707) (lf 1941707)) (lf 3424599))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 8486285992611741450374) (lf 8855274920576303972398) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 17181925456) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 17180524570) (lf 1958059) (lf 1958059))) (node (node (lf 1138699) (lf 95666571690028) (lf 1138699) (lf 1138699)) (node (lf 105015105872015) (lf 8043744288718243676218) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965201) (lf 675618014800035854) (lf 7583965201) (lf 7583965201)) (node (lf 974899) (lf 828752496758816804) (lf 974899) (lf 974899))) (node (node (lf 47830836371475) (lf 14228185172) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730988573316399126) (lf 1022408384407977998) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384969) (lf 1044923081459761172) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347516) (lf 1153029269094957112) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 52228882882575) (lf 1080990363332509798) (lf 52228882882575) (lf 52228882882575)) (node (lf 34638576148527) (lf 1022425978070679588) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859779) (lf 8191093041535610290198) (lf 1859779) (lf 1859779)) (lf 3178785))) (node (node (node (lf 1204363) (lf 3228009) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 9298194936729743179822) (lf 11879653543) (lf 11879653543)) (node (lf 5167996995) (lf 76971182817292) (lf 5167996995) (lf 5167996995)) (node (lf 8389500973) (lf 7010555469509138186272) (lf 8389500973) (lf 8389500973))) (node (node (lf 13758505101) (lf 837765197262700590) (lf 13758505101) (lf 13758505101)) (node (lf 11216124826914795094032) (lf 119860995244116) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8043744303020015894674) (lf 6493992582353198022670) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566549) (lf 6789194543922755797030) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253401) (lf 16107044871) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 16844980244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 745557) (lf 855785088431357972) (lf 745557) (lf 745557)) (node (lf 141304358756543) (lf 1153029269363392572) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 999903581619609742) (lf 116558836432926) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 140200551833775) (lf 1130525563401519142) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892455) (lf 846759198686937110) (lf 1892455) (lf 1892455)) (lf 3457325))) (node (node (node (lf 188423) (lf 3391859) (lf 188423) (lf 188423)) (node (lf 11745452171) (lf 9298140896832749518900) (lf 11745452171) (lf 11745452171)) (node (lf 5167996997) (lf 7231916387398939181068) (lf 5167996997) (lf 5167996997)) (node (lf 16175194343) (lf 1153024869437767712) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 954862086109429812) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 126459138850916) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1153024868229808142) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 7010591507102250238000) (lf 17114783975) (lf 17114783975))) (node (node (lf 14564139161) (lf 1035940073407561804) (lf 14564139161) (lf 14564139161)) (node (lf 12416622761) (lf 124805575901210) (lf 12416622761) (lf 12416622761)) (node (lf 8523603999) (lf 122052099571732) (lf 8523603999) (lf 8523603999)) (node (lf 3383707) (lf 1153043563148984382) (lf 3383707) (lf 3383707))) (node (node (lf 12013887651) (lf 9372080983420424912926) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 1130507972691607612) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454227529) (lf 8560289131788860375062) (lf 62129454227529) (lf 62129454227529)) (lf 3178809))) (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 9371900852629469298742) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966939847) (lf 1153040261258608652) (lf 14966939847) (lf 14966939847)) (node (lf 141303419363561) (lf 8560262115688654241824) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11879587985) (lf 1080963975053443126) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447603) (lf 9298140915524447191126) (lf 103916265447603) (lf 103916265447603)) (node (lf 122609976631495) (lf 972859988789870612) (lf 122609976631495) (lf 122609976631495)) (node (lf 140753999036632) (lf 972874282441506864) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 18144022454287) (lf 981902375437156438) (lf 18144022454287) (lf 18144022454287)) (node (lf 1126004373065261226) (lf 124805307826208) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 778329) (lf 140747554897942) (lf 778329) (lf 778329)) (node (lf 3178773) (lf 1153049061244076102) (lf 3178773) (lf 3178773))) (node (node (lf 1026919682362613892) (lf 16912449580) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412670170696942895236) (lf 1130522266879852612) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 909421) (lf 999895880608120858) (lf 909421) (lf 909421)) (lf 3260741)))) (node (node (node (node (lf 286731) (lf 3514795) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 119858445107246) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 1130531064315183192) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 140752387293210) (lf 2056363) (lf 2056363))) (node (node (lf 9597722763) (lf 112159112134700) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 9371927876426256826426) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 792711602964217870) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 1153024869706203172) (lf 2056439) (lf 2056439))) (node (node (lf 84023517546404981246148614) (lf 14630469637) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 1022435872199081998) (lf 105015777091735) (lf 105015777091735)) (node (lf 977398781112287384) (lf 90165322481684) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 140754468946108) (lf 140749837041720) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 105014166282391) (lf 10603560990) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705583) (lf 1044959919126413348) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280644) (lf 747680006884605974) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359011))) (node (node (node (lf 1597587) (lf 3359083) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 102266661453876) (lf 12416524453) (lf 12416524453)) (node (lf 6107521035) (lf 675616915288408076) (lf 6107521035) (lf 6107521035)) (node (lf 16175177933) (lf 7969786161343779700768) (lf 16175177933) (lf 16175177933))) (node (node (lf 9961376916589078724614) (lf 11678048302) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 131953275027624) (lf 138552693194836) (lf 131953275027624) (lf 131953275027624)) (node (lf 46734814781461) (lf 1153012773601722382) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852433461) (lf 1153018272770555942) (lf 7852433461) (lf 7852433461))) (node (node (lf 5972893719) (lf 16912449543) (lf 5972893719) (lf 5972893719)) (node (lf 9076653868811560468630) (lf 138004279394324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389353557) (lf 882808885621522452) (lf 8389353557) (lf 8389353557)) (node (lf 9408965512754617893054) (lf 1044938474622943292) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805829785) (lf 126454441230366) (lf 10805829785) (lf 10805829785)) (node (lf 1144019321196298414) (lf 124806381568048) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 108203214782563297027211302) (lf 8560145016600784257046) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211569))) (node (node (node (lf 1237127) (lf 3539315) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 9297996782744185028662) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 828739302619283468) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 8560145022098342395936) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957263) (lf 1080962875541815348) (lf 5435957263) (lf 5435957263)) (node (lf 12282388627) (lf 131956831289446) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 891790796914212878) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 1153022671488221232) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404224882845061103626) (lf 1135019265209892940) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638710399003) (lf 16844980250) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364418591) (lf 140751984590868) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260681) (lf 1044942872669454404) (lf 3260681) (lf 3260681))) (node (node (lf 88253503491431971867082756) (lf 918833285130780716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 1130522266342981692) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282160193960214593576) (lf 846764694902669338) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3309881))) (node (node (node (lf 1646727) (lf 3539327) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169870) (lf 112162668904506) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040648847) (lf 720654007852498958) (lf 16040648847) (lf 16040648847)) (node (lf 141303419347121) (lf 1153049058693939232) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1812111379) (lf 918836587491065914) (lf 1812111379) (lf 1812111379)) (node (lf 103366442524850) (lf 9298194958719975735382) (lf 103366442524850) (lf 103366442524850)) (node (lf 135804653068439) (lf 87963077918740) (lf 135804653068439) (lf 135804653068439)) (node (lf 140753059381432) (lf 8191327243009885143088) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 34636831121431) (lf 1144031962022789206) (lf 34636831121431) (lf 34636831121431)) (node (lf 33539064504365) (lf 1022439171941974048) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376071201) (lf 6936696430122569564182) (lf 6376071201) (lf 6376071201)) (node (lf 3293461) (lf 140752387293264) (lf 3293461) (lf 3293461))) (node (node (lf 88858040197222780681601030) (lf 1135023662652096556) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027664485213765386246) (lf 140754334285892) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 909355) (lf 1044936275599491098) (lf 909355) (lf 909355)) (lf 3244363)))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 139649654702126) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 140754334498910) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 8560027928508030550048) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624270987) (lf 119855693643820) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 117661435084876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698586323) (lf 999877188910268430) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 891802891542118436) (lf 2056419) (lf 2056419))) (node (node (lf 118208171532435) (lf 15301640197) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669463) (lf 140754333843470) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 972868784883023892) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529118) (lf 1153049060304551992) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 122608365609119) (lf 8855220868584682405918) (lf 122608365609119) (lf 122608365609119)) (node (lf 69823216607263) (lf 1022421580158320678) (lf 69823216607263) (lf 69823216607263)) (node (lf 130307766132933) (lf 792716003158392854) (lf 130307766132933) (lf 130307766132933)) (lf 3260709))) (node (node (node (lf 172037) (lf 3285391) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 119858847760436) (lf 15637881001) (lf 15637881001)) (node (lf 14698520779) (lf 76971182866444) (lf 14698520779) (lf 14698520779)) (node (lf 1135039063399366860) (lf 7010591498306157215776) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 96216999387275) (lf 1080959577141149742) (lf 96216999387275) (lf 96216999387275)) (node (lf 131953274978448) (lf 131955757547606) (lf 131953274978448) (lf 131953274978448)) (node (lf 5704818709) (lf 7305703364793423233038) (lf 5704818709) (lf 5704818709)) (node (lf 8523800631) (lf 1153024869840420902) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825475609) (lf 17046683655) (lf 3825475609) (lf 3825475609)) (node (lf 11511025036863824265240) (lf 1130491477466808342) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1024077) (lf 972881979022753812) (lf 1024077) (lf 1024077)) (node (lf 17249050865) (lf 1153043563014766652) (lf 17249050865) (lf 17249050865))) (node (node (lf 2617548835) (lf 8043699237328807100446) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1022420481854636088) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 891795194960723990) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3326257))) (node (node (node (lf 139269) (lf 3219847) (lf 139269) (lf 139269)) (node (lf 33538124849165) (lf 117659958689846) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 1153024868095590412) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 891800692518862880) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288604689) (lf 12214902838) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 139654083887216) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 140747018469390) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249001657) (lf 855780691592855600) (lf 17249001657) (lf 17249001657))) (node (node (lf 12684894349) (lf 1026937272199315540) (lf 12684894349) (lf 12684894349)) (node (lf 94905178115550791936065562) (lf 1130494776672829472) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17114587355) (lf 720658405899059222) (lf 17114587355) (lf 17114587355)) (node (lf 3195149) (lf 1153043563551637572) (lf 3195149) (lf 3195149))) (node (node (lf 99517145063587) (lf 1135009369000722476) (lf 99517145063587) (lf 99517145063587)) (node (lf 125907840311491) (lf 124807321092158) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257865) (lf 999887084514967578) (lf 15638257865) (lf 15638257865)) (lf 3473723))) (node (node (node (lf 1646725) (lf 10604306462) (lf 1646725) (lf 1646725)) (node (lf 105015240155303) (lf 125356808634426) (lf 105015240155303) (lf 105015240155303)) (node (lf 130855441318030) (lf 140747017977870) (lf 130855441318030) (lf 130855441318030)) (node (lf 1085498367919587504) (lf 6789194542823244169252) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161207443) (lf 1035930177802911802) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 9298194966416557129828) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 5368922132) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007707) (lf 1153049059767681072) (lf 1007707) (lf 1007707))) (node (node (lf 52231030448159) (lf 1080983766262743130) (lf 52231030448159) (lf 52231030448159)) (node (lf 1423171021246464044) (lf 140752723378208) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 663585) (lf 720658409120333846) (lf 663585) (lf 663585)) (node (lf 3227927) (lf 1153049062854688862) (lf 3227927) (lf 3227927))) (node (node (lf 127004935774371) (lf 98967723868206) (lf 127004935774371) (lf 127004935774371)) (node (lf 127008023060679) (lf 140752723689542) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958125) (lf 999903577189629978) (lf 1958125) (lf 1958125)) (lf 3375445)))) (node (node (node (node (lf 1138823) (lf 3408231) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 8043744282121173909550) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 639588118269378572) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 7010510433512864399392) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887797105876965343236) (lf 131950455947308) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695672361) (lf 131955086458956) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 7231844330904412749838) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 1044925280483409956) (lf 1859763) (lf 1859763))) (node (node (lf 7895918115861830975622) (lf 15435874311) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015642742935) (lf 124806918242324) (lf 105015642742935) (lf 105015642742935)) (node (lf 137453853434066) (lf 972874282441244692) (lf 137453853434066) (lf 137453853434066)) (node (lf 115457101795695841518534718) (lf 8191210156016643063868) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122608365592719) (lf 100066161770526) (lf 122608365592719) (lf 122608365592719)) (node (lf 105015911243935) (lf 124805710479398) (lf 105015911243935) (lf 105015911243935)) (node (lf 1062977070778040516) (lf 828744800177422358) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3260711))) (node (node (node (lf 1351813) (lf 3457393) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 138550545711156) (lf 3959791659) (lf 3959791659)) (node (lf 1663115) (lf 1153011673955860492) (lf 1663115) (lf 1663115)) (node (lf 7584210991) (lf 1153022670414479392) (lf 7584210991) (lf 7584210991))) (node (node (lf 10671480971) (lf 12080021511) (lf 10671480971) (lf 10671480971)) (node (lf 3959873587) (lf 126458467762266) (lf 3959873587) (lf 3959873587)) (node (lf 14497259730) (lf 1153018271159943182) (lf 14497259730) (lf 14497259730)) (node (lf 2089207) (lf 1044926379995037734) (lf 2089207) (lf 2089207))) (node (node (lf 12416393367) (lf 963882479503720524) (lf 12416393367) (lf 12416393367)) (node (lf 101717107974297) (lf 124804636737558) (lf 101717107974297) (lf 101717107974297)) (node (lf 8523604059) (lf 140750642249748) (lf 8523604059) (lf 8523604059)) (node (lf 3227907) (lf 1044939574134571070) (lf 3227907) (lf 3227907))) (node (node (lf 11476967587) (lf 9371909846634584522782) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1130525564609478712) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 140747555340310) (lf 1908841) (lf 1908841)) (lf 3408183))) (node (node (node (lf 335897) (lf 3441021) (lf 335897) (lf 335897)) (node (lf 90673421238057828838834188) (lf 131953610063926) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062962225558880396) (lf 999876089399083020) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129454063665) (lf 999887084515360800) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715087) (lf 963870384741597238) (lf 10805715087) (lf 10805715087)) (node (lf 31339638464533) (lf 8855419052257054507084) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 792716001010696212) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248887001) (lf 1153029268558086192) (lf 17248887001) (lf 17248887001))) (node (node (lf 1540236) (lf 1080980467862077524) (lf 1540236) (lf 1540236)) (node (lf 103916399648939) (lf 1130506871300915232) (lf 103916399648939) (lf 103916399648939)) (node (lf 14967038111) (lf 882787994900316182) (lf 14967038111) (lf 14967038111)) (node (lf 3211535) (lf 1044943972181082182) (lf 3211535) (lf 3211535))) (node (node (lf 810740302977712260) (lf 14630469676) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 125908377215173) (lf 1022425980218163268) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241449) (lf 140748494503962) (lf 15638241449) (lf 15638241449)) (lf 3350935))) (node (node (node (lf 1384601) (lf 1035914784640122910) (lf 1384601) (lf 1384601)) (node (lf 131403519221903) (lf 139650460008506) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418185) (lf 6493929531958414721038) (lf 62127843418185) (lf 62127843418185)) (node (lf 974965) (lf 8191147092427720228900) (lf 974965) (lf 974965))) (node (node (lf 83418980840614172431630340) (lf 13690830855) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 30239992635415) (lf 140752723214348) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 792721498568917012) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 855785089639366712) (lf 2056411) (lf 2056411))) (node (node (lf 34636696870927) (lf 1144034161180262490) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091067) (lf 1022418281489170468) (lf 16980091067) (lf 16980091067)) (node (lf 843875) (lf 1153009475603660822) (lf 843875) (lf 843875)) (lf 3195163)) (node (node (lf 127005338427555) (lf 8855256906177794457646) (lf 127005338427555) (lf 127005338427555)) (node (lf 15503909063) (lf 138003608223824) (lf 15503909063) (lf 15503909063)) (node (lf 1941675) (lf 108857020432410) (lf 1941675) (lf 1941675)) (lf 3490135))))) (node (node (node (node (node (lf 155655) (lf 3490139) (lf 155655) (lf 155655)) (node (lf 8486322021408760414342) (lf 112161863598126) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286983) (lf 1022439175700070488) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 999917870841004058) (lf 1859787) (lf 1859787))) (node (node (lf 1006739467) (lf 360453) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 8855401027962940342330) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716465226405969936) (lf 8191029986742780477454) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811059) (lf 8560118002699601379364) (lf 811059) (lf 811059))) (node (node (lf 47832447049751) (lf 14362001413) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091763) (lf 1022424877082640398) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564384921) (lf 140748226035732) (lf 14564384921) (lf 14564384921)) (node (lf 141304224653501) (lf 891813886658396216) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 52231030431767) (lf 1135033558995271782) (lf 52231030431767) (lf 52231030431767)) (node (lf 34638576148511) (lf 124805576261668) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859747) (lf 8560027923010472411158) (lf 1859747) (lf 1859747)) (lf 3211553))) (node (node (node (lf 1335435) (lf 3260777) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 9298239972726016966702) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 1044912086343385100) (lf 6107537483) (lf 6107537483)) (node (lf 7315497005) (lf 7231916398394055458848) (lf 7315497005) (lf 7315497005))) (node (node (lf 918813498284261508) (lf 11677319173) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030849705) (lf 125358553464916) (lf 132503030849705) (lf 132503030849705)) (node (lf 1744981) (lf 738668409583337486) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 792724799251415078) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910037) (lf 16107233392) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 124809065988116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 745549) (lf 101160438923284) (lf 745549) (lf 745549)) (node (lf 9445881521099734106334) (lf 1153030368875036732) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 999903581552427150) (lf 117658348077086) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200551833759) (lf 1044959919260631078) (lf 140200551833759) (lf 140200551833759)) (node (lf 57731273252903) (lf 1153024868766679062) (lf 57731273252903) (lf 57731273252903)) (lf 3522861))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 102266795671606) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 792710505600253964) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114734831) (lf 855771895499833376) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973581) (lf 963869285229969460) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 131956697071716) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 8191210130727875624974) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783959) (lf 828759093828583472) (lf 17114783959) (lf 17114783959))) (node (node (lf 32437673615379) (lf 1035940073541779532) (lf 32437673615379) (lf 32437673615379)) (node (lf 12416622745) (lf 124806918242330) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451415) (lf 127550328799252) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178761) (lf 891820483728162884) (lf 3178761) (lf 3178761))) (node (node (lf 8338730055520019054755) (lf 11677319212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1022424880169648188) (lf 1613893) (lf 1613893)) (node (lf 62129454227497) (lf 1153043560464629782) (lf 62129454227497) (lf 62129454227497)) (lf 3211577))) (node (node (node (lf 1187975) (lf 3441023) (lf 1187975) (lf 1187975)) (node (lf 34637904994319) (lf 9298122883533751631926) (lf 34637904994319) (lf 34637904994319)) (node (lf 13624729743) (lf 1153049057351761932) (lf 13624729743) (lf 13624729743)) (node (lf 141303419363505) (lf 1153040262600785952) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 792721505079378060) (lf 1135007170581987382) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 103915996995749) (lf 9371927891819419615318) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976631447) (lf 999881586956746772) (lf 122609976631447) (lf 122609976631447)) (node (lf 140753999036600) (lf 999895880608383024) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 34636831121435) (lf 1026938371710943318) (lf 34636831121435) (lf 34636831121435)) (node (lf 1126003273486450858) (lf 137999447359520) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 778321) (lf 6125039690877872898070) (lf 778321) (lf 778321)) (node (lf 3195157) (lf 999917870841004112) (lf 3195157) (lf 3195157))) (node (node (lf 1368103) (lf 17046683692) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 1022439174357893188) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 892971) (lf 1044931877552914458) (lf 892971) (lf 892971)) (lf 3342661)))) (node (node (node (node (lf 548875) (lf 3375461) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 125356003328046) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 140752723837016) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 140753058463770) (lf 1663147) (lf 1663147))) (node (node (lf 11476770955) (lf 116557158711340) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 9372026955618059157562) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 855761998686928910) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 1153025969217847332) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279848181766) (lf 14630821978) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802505339063) (lf 1130522263255973902) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 1044925280483049492) (lf 1794139) (lf 1794139)) (node (lf 139105000063164) (lf 1153040264211398712) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 122606352326807) (lf 918821190502809630) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823216705567) (lf 140752723410980) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304280612) (lf 6789194535126662774806) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522851))) (node (node (node (lf 1597603) (lf 3391851) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 112162266251316) (lf 15637749925) (lf 15637749925)) (node (lf 12175256454401242972170) (lf 8559964867118130970636) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 16980484325) (lf 8191147090228696973344) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961448974183116652550) (lf 954858787574546478) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1080961229026295952) (lf 139652204838996) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5973385285) (lf 6789194530728616263694) (lf 5973385285) (lf 5973385285)) (node (lf 2023543) (lf 828753596270444582) (lf 2023543) (lf 2023543))) (node (node (lf 2214797333) (lf 16912539772) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 17181728788) (lf 1515577) (lf 1515577)) (node (lf 8389353549) (lf 972880879511109652) (lf 8389353549) (lf 8389353549)) (node (lf 17249067261) (lf 140750105477180) (lf 17249067261) (lf 17249067261))) (node (node (lf 10805829777) (lf 131951999451166) (lf 10805829777) (lf 10805829777)) (node (lf 1144019321196298398) (lf 1044959919931719728) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 135805324288167) (lf 1153025968278323222) (lf 135805324288167) (lf 135805324288167)) (lf 3244337))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 33538393350181) (lf 9371783759039157452854) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436448781) (lf 8560117989505461846028) (lf 5436448781) (lf 5436448781)) (node (lf 1958119) (lf 1153025968949411872) (lf 1958119) (lf 1958119))) (node (node (lf 2214731789) (lf 1080962875676033076) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 138553901154406) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 1153030365788028942) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 7010609521500759752752) (lf 16577650871) (lf 16577650871))) (node (node (lf 10404368998033136959498) (lf 1135019265344110668) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 94905178124558541550665770) (lf 138003205521434) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967070935) (lf 1044957166320730132) (lf 14967070935) (lf 14967070935)) (node (lf 3293449) (lf 140750642348100) (lf 3293449) (lf 3293449))) (node (node (lf 88255274378863047984037892) (lf 12214255660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 1044959920737026108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404901) (lf 855771894291628058) (lf 132506789404901) (lf 132506789404901)) (lf 3359035))) (node (node (node (lf 1187973) (lf 10603446277) (lf 1187973) (lf 1187973)) (node (lf 97318524510375) (lf 116560715481146) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040845455) (lf 792711602964168718) (lf 16040845455) (lf 16040845455)) (node (lf 141303419314353) (lf 7010510435711887654948) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5570207763) (lf 918836587625283642) (lf 5570207763) (lf 5570207763)) (node (lf 101167217918116) (lf 9298194960918998990938) (lf 101167217918116) (lf 101167217918116)) (node (lf 135804116066455) (lf 96760244682772) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 1153040263674527792) (lf 2056315) (lf 2056315))) (node (node (lf 52229017165847) (lf 1026940570734198874) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570860085) (lf 1130525562998865952) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376005665) (lf 7010483406417541988374) (lf 6376005665) (lf 6376005665)) (node (lf 3326229) (lf 140753058463824) (lf 3326229) (lf 3326229))) (node (node (lf 88859811084653856798556166) (lf 1135024762163740716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736542807803314182) (lf 124807857963078) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 811051) (lf 855787287454646298) (lf 811051) (lf 811051)) (lf 3457357)))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 8855355985369596788782) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 140753059471464) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 1153011675298037792) (lf 8389533805) (lf 8389533805))) (node (node (lf 909820592747806859) (lf 125353251864620) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1450033) (lf 119860458373196) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 140747018027022) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 1153030367264423972) (lf 2056403) (lf 2056403))) (node (node (lf 118209782145171) (lf 15301910628) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841255) (lf 15233925140) (lf 105015642841255) (lf 105015642841255)) (node (lf 50033349713947) (lf 1044926379994693652) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544902529086) (lf 7231979464182001549372) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105014031999119) (lf 6862999530218191224862) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911309487) (lf 1130507971215212582) (lf 105015911309487) (lf 105015911309487)) (node (lf 130307766132901) (lf 7969786155846221561878) (lf 130307766132901) (lf 130307766132901)) (lf 3162407))) (node (node (node (lf 303109) (lf 3375473) (lf 303109) (lf 303109)) (node (lf 8560118009301034123428) (lf 125356405981236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980235) (lf 6493992581253686394892) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 7231952427191074488352) (lf 1957999) (lf 1957999))) (node (node (lf 10671497359) (lf 1135002772669693998) (lf 10671497359) (lf 10671497359)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 792711605111881742) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986798679) (lf 7231979452087373643814) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959257) (lf 17046757502) (lf 5972959257) (lf 5972959257)) (node (lf 1405154423445192728) (lf 1022407285433204758) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 8389304397) (lf 1044939574134423572) (lf 8389304397) (lf 8389304397)) (node (lf 141304291885296) (lf 1153049060572987452) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 2885984291) (lf 9298077834343338311710) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 1022424879901212728) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394278) (lf 972859988790345750) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375413))) (node (node (node (lf 204817) (lf 3375485) (lf 204817) (lf 204817)) (node (lf 90671650296583557193433100) (lf 119858981978166) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886822541) (lf 8191237151226128269324) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958063) (lf 8560181050895361425440) (lf 1958063) (lf 1958063))) (node (node (lf 5436088337) (lf 12214255623) (lf 5436088337) (lf 5436088337)) (node (lf 31339638579221) (lf 139654889193596) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748119) (lf 1153043559927758862) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577798361) (lf 1153025970023153712) (lf 16577798361) (lf 16577798361))) (node (node (lf 1310860) (lf 1026937272333533268) (lf 1310860) (lf 1310860)) (node (lf 94905178124557991190806554) (lf 1022413883174158368) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14967070879) (lf 792716001010728982) (lf 14967070879) (lf 14967070879)) (node (lf 3244301) (lf 1153049061109858372) (lf 3244301) (lf 3244301))) (node (node (lf 125905424130211) (lf 13690830892) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377182403) (lf 138001460625470) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638257833) (lf 1044923081459761178) (lf 15638257833) (lf 15638257833)) (lf 3506491))) (node (node (node (lf 1253521) (lf 954849991481524254) (lf 1253521) (lf 1253521)) (node (lf 97318524477583) (lf 126456320278586) (lf 97318524477583) (lf 97318524477583)) (node (lf 130856783528078) (lf 675618011176157198) (lf 130856783528078) (lf 130856783528078)) (node (lf 1153054011731837104) (lf 7010555471708161441828) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 115460667523219) (lf 1080966174210916410) (lf 115460667523219) (lf 115460667523219)) (node (lf 34638441930791) (lf 124805576613924) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 122052099129364) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007675) (lf 7010609525898806263864) (lf 1007675) (lf 1007675))) (node (node (lf 17044242358287) (lf 1135026961791287386) (lf 17044242358287) (lf 17044242358287)) (node (lf 1423205656064065580) (lf 140754333990944) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 5973352481) (lf 7969714098252183502870) (lf 5973352481) (lf 5973352481)) (lf 3277079)) (node (node (lf 127005338443943) (lf 9297969756748374245422) (lf 127005338443943) (lf 127005338443943)) (node (lf 14430036163) (lf 124809065988176) (lf 14430036163) (lf 14430036163)) (node (lf 1941731) (lf 1044939574134423578) (lf 1941731) (lf 1941731)) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 8855401021365870575662) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 738667307118788620) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 7231871362397781671968) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797121270329483268) (lf 138547391594540) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62125695672337) (lf 138552156323916) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 720654011073822734) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 140748494864420) (lf 1728691) (lf 1728691))) (node (node (lf 7896026202252887867526) (lf 15436144742) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322647) (lf 124807186710548) (lf 135802505322647) (lf 135802505322647)) (node (lf 137453853434058) (lf 999895880608120852) (lf 137453853434058) (lf 137453853434058)) (node (lf 141304358953183) (lf 8560145037491505184828) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 855771900802154638) (lf 102265185058846) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 140200551866543) (lf 137999850012710) (lf 140200551866543) (lf 140200551866543)) (node (lf 1062977070778040484) (lf 8560117995003019984918) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3309863))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 139650057355316) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 6789149493632830849036) (lf 14698504387) (lf 14698504387)) (node (lf 8523735143) (lf 7010609512704666730528) (lf 8523735143) (lf 8523735143))) (node (node (lf 11745222795) (lf 918833288956182580) (lf 11745222795) (lf 11745222795)) (node (lf 3959840803) (lf 131956025983066) (lf 3959840803) (lf 3959840803)) (node (lf 118761551708356) (lf 828740402130911246) (lf 118761551708356) (lf 118761551708356)) (node (lf 2023655) (lf 140748629082150) (lf 2023655) (lf 2023655))) (node (node (lf 14563877015) (lf 981896877879017548) (lf 14563877015) (lf 14563877015)) (node (lf 12416639157) (lf 137998776270870) (lf 12416639157) (lf 12416639157)) (node (lf 6376087583) (lf 108857020432404) (lf 6376087583) (lf 6376087583)) (node (lf 3260675) (lf 140750239694910) (lf 3260675) (lf 3260675))) (node (node (lf 12013838499) (lf 9298140884738121613342) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1044959920468590648) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 8191327228716233981974) (lf 62129454243941) (lf 62129454243941)) (lf 3424567))) (node (node (node (lf 598041) (lf 3473789) (lf 598041) (lf 598041)) (node (lf 90673421238059478307602444) (lf 138550679928886) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 129756131049612) (lf 1044912086343876620) (lf 129756131049612) (lf 129756131049612)) (node (lf 13577312605488510992464) (lf 1044923081460154400) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456911) (lf 981884783251111990) (lf 11879456911) (lf 11879456911)) (node (lf 33538661720085) (lf 9298140910026889052236) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 828744798566531092) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248886969) (lf 891809488611885104) (lf 17248886969) (lf 17248886969))) (node (node (lf 12617777292) (lf 1135023663256404052) (lf 12617777292) (lf 12617777292)) (node (lf 105015911276715) (lf 1022424878290599968) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202699579551) (lf 82468741005334) (lf 140202699579551) (lf 140202699579551)) (node (lf 3244303) (lf 140750776565830) (lf 3244303) (lf 3244303))) (node (node (lf 1026913085091496068) (lf 15301640236) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125908377247941) (lf 124807723745348) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175145161) (lf 828753594659684378) (lf 16175145161) (lf 16175145161)) (lf 3547567))) (node (node (node (lf 1646745) (lf 1134993976576671774) (lf 1646745) (lf 1646745)) (node (lf 105015105904807) (lf 7822338323837052616762) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965261) (lf 7010438366023221690382) (lf 7583965261) (lf 7583965261)) (node (lf 958515) (lf 8560081973902582349860) (lf 958515) (lf 958515))) (node (node (lf 10182981059645083369476) (lf 13691314252) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638307581975) (lf 140754333827084) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401685) (lf 828750296124751892) (lf 5973401685) (lf 5973401685)) (node (lf 2056379) (lf 8560145035292481929272) (lf 2056379) (lf 2056379))) (node (node (lf 52228882915343) (lf 1035953267681312868) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091061) (lf 1022420480512458788) (lf 16980091061) (lf 16980091061)) (node (lf 811043) (lf 6125057705276382412822) (lf 811043) (lf 811043)) (lf 3244315)) (node (node (lf 127005875298467) (lf 9297978763947629002798) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466154191170060422) (lf 127558583386192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958115) (lf 118753162035226) (lf 1958115) (lf 1958115)) (lf 3178841))))) (node (node (node (node (node (lf 548871) (lf 3539291) (lf 548871) (lf 548871)) (node (lf 8486322024707362447494) (lf 116559910174766) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047028807) (lf 1130525566756962392) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 1044953867785797658) (lf 1859755) (lf 1859755))) (node (node (lf 1812045835) (lf 1089580) (lf 1812045835) (lf 1812045835)) (node (lf 131404458745999) (lf 9371909862027747311674) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 1153003977508569102) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 1153022670682914852) (lf 679987) (lf 679987))) (node (node (lf 84022336846697872777953286) (lf 14362386518) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957911) (lf 124804099866638) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368585) (lf 855774093314916372) (lf 14564368585) (lf 14564368585)) (node (lf 140754468946156) (lf 999900278654894136) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 52231030431759) (lf 1144040758250029158) (lf 52231030431759) (lf 52231030431759)) (node (lf 69823216705591) (lf 137999715794980) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 1153011674626949142) (lf 1876069) (lf 1876069)) (lf 3244321))) (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 100067638165556) (lf 15637749927) (lf 15637749927)) (node (lf 5167996939) (lf 140746883760140) (lf 5167996939) (lf 5167996939)) (node (lf 16175177957) (lf 7305703374689027883040) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171471) (lf 11678031918) (lf 1171471) (lf 1171471)) (node (lf 132503030849681) (lf 126458065109076) (lf 132503030849681) (lf 132503030849681)) (node (lf 5973385299) (lf 1153011674090078222) (lf 5973385299) (lf 5973385299)) (node (lf 7852564565) (lf 8191147093527231856678) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214797335) (lf 16912449541) (lf 2214797335) (lf 2214797335)) (node (lf 9076626847213796245654) (lf 138003608223764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1024091) (lf 1044936275599491092) (lf 1024091) (lf 1024091)) (node (lf 9445881521099734106302) (lf 972880879511273532) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1318945) (lf 119857371365406) (lf 1318945) (lf 1318945)) (node (lf 140200551768223) (lf 140752723427366) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563847118798918) (lf 855766397941694486) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408175))) (node (node (node (lf 581639) (lf 3473779) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 8043618185729653817398) (lf 12550758539) (lf 12550758539)) (node (lf 5167996941) (lf 8560081960708442816524) (lf 5167996941) (lf 5167996941)) (node (lf 1974511) (lf 7969849211738563002400) (lf 1974511) (lf 1974511))) (node (node (lf 2214731791) (lf 981883683739484212) (lf 2214731791) (lf 2214731791)) (node (lf 12550856883) (lf 138553766936676) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 1153025967741452302) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783927) (lf 8191183127821809025072) (lf 17114783927) (lf 17114783927))) (node (node (lf 32437673615371) (lf 1080976069681348684) (lf 32437673615371) (lf 32437673615371)) (node (lf 833265998702641304) (lf 124807723647002) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 52232909938719) (lf 17180524564) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211529) (lf 972885277557784644) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 1135002771930857516) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 1022425979681292348) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282128667113555558440) (lf 1153049058022850582) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227961))) (node (node (node (lf 1253511) (lf 3473791) (lf 1253511) (lf 1253511)) (node (lf 34637770711055) (lf 9371927874227233570870) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966939791) (lf 675618010907705358) (lf 14966939791) (lf 14966939791)) (node (lf 141303419347177) (lf 8560289137286418513952) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1204243) (lf 12483338298) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 9298185951520720978006) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 1044917583901540372) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753998905528) (lf 1044931877553176624) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 52229017165851) (lf 1035945570965700694) (lf 52229017165851) (lf 52229017165851)) (node (lf 1126004372998078634) (lf 1022435873407041568) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778273) (lf 6493974572352735019030) (lf 778273) (lf 778273)) (node (lf 3227925) (lf 1044953867785797712) (lf 3227925) (lf 3227925))) (node (node (lf 30239724199971) (lf 981896874993221676) (lf 30239724199971) (lf 30239724199971)) (node (lf 8412670172896167501956) (lf 1044959921273897028) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 909411) (lf 140749299908634) (lf 909411) (lf 909411)) (lf 3260743)))) (node (node (node (node (lf 286739) (lf 3391845) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 131953073193006) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 140754334449752) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 6493992592248802672672) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624254603) (lf 116557292929068) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 9372080998813587701818) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107586579) (lf 882783596853805070) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 882795692287361060) (lf 2023635) (lf 2023635))) (node (node (lf 100615985504407) (lf 14630469639) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 1044959917650018318) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376087579) (lf 140748494503956) (lf 6376087579) (lf 6376087579)) (node (lf 2089087) (lf 8560289150480558047288) (lf 2089087) (lf 2089087))) (node (node (lf 105014166282383) (lf 1134993975837818910) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216672815) (lf 1022413883576811558) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598382910851810972958756) (lf 7010555464011580047382) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 116560312827956) (lf 12416589993) (lf 12416589993)) (node (lf 1679563) (lf 1153003977374351372) (lf 1679563) (lf 1679563)) (node (lf 15906676941) (lf 8560081971703559094304) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961448981879765196806) (lf 963865986829303854) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 131953275027600) (lf 119861129461846) (lf 131953275027600) (lf 131953275027600)) (node (lf 5973385237) (lf 7010555459613533536270) (lf 5973385237) (lf 5973385237)) (node (lf 8523800679) (lf 8560118003799113007142) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410069) (lf 17046683653) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813337) (lf 17181925396) (lf 31339772813337) (lf 31339772813337)) (node (lf 696397) (lf 140750105313300) (lf 696397) (lf 696397)) (node (lf 141304359002353) (lf 8191327249606954909756) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 88521290481808) (lf 138549069316126) (lf 88521290481808) (lf 88521290481808)) (node (lf 1144019321196232862) (lf 140752723509296) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108608413863) (lf 882787995705966614) (lf 128108608413863) (lf 128108608413863)) (lf 3260721))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 112162400469046) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167947789) (lf 1153022669072302092) (lf 5167947789) (lf 5167947789)) (node (lf 16040911023) (lf 882793493264105504) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 1144013270325116980) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 139653412798566) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038389123694614) (lf 972855590743834638) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249001705) (lf 846773492338098224) (lf 17249001705) (lf 17249001705))) (node (node (lf 10404369013426501148690) (lf 1144026464464650316) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 94905178124558541550665754) (lf 1022407286104293408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612375) (lf 140752387293204) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326217) (lf 8560262135479863541828) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414891845003001860) (lf 1135007169977434156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904068) (lf 140754334220348) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638257893) (lf 882793492458504218) (lf 15638257893) (lf 15638257893)) (lf 3391803))) (node (node (node (lf 1253509) (lf 10604290078) (lf 1253509) (lf 1253509)) (node (lf 105015240155307) (lf 117660227125306) (lf 105015240155307) (lf 105015240155307)) (node (lf 130856783528134) (lf 78070694445070) (lf 130856783528134) (lf 130856783528134)) (node (lf 1153054011731837160) (lf 8560036937906308562980) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1812127763) (lf 954865384644313146) (lf 1812127763) (lf 1812127763)) (node (lf 103366241173668) (lf 9371981937213971415130) (lf 103366241173668) (lf 103366241173668)) (node (lf 9076798002144061571270) (lf 101158828064788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 8560289146082511536176) (lf 1024123) (lf 1024123))) (node (node (lf 34636831121423) (lf 1026940570868416602) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860077) (lf 1044959918857977888) (lf 68723570860077) (lf 68723570860077)) (node (lf 729169) (lf 7231844335302459260950) (lf 729169) (lf 729169)) (node (lf 3162391) (lf 1153043564893814872) (lf 3162391) (lf 3162391))) (node (node (lf 88859811120682653817520134) (lf 1135026961187029036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430052551) (lf 1022435875957178438) (lf 14430052551) (lf 14430052551)) (node (lf 614443) (lf 999902477677985818) (lf 614443) (lf 614443)) (lf 3490125)))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 8855392014166615818286) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 140754334580840) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 6494001599448057430048) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 126452763508780) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 125358016593996) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916691) (lf 6493974567954688507918) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 972867685371740196) (lf 2056371) (lf 2056371))) (node (node (lf 118209782210711) (lf 15435874309) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841239) (lf 124805307432980) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825607806998102042) (lf 828759092217905172) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902398014) (lf 855787288662622268) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 122606218043535) (lf 98966650126366) (lf 122606218043535) (lf 122606218043535)) (node (lf 105015911309471) (lf 1022424878693253158) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108474179749) (lf 8191147084731138834454) (lf 128108474179749) (lf 128108474179749)) (lf 3211559))) (node (node (node (lf 565253) (lf 3408241) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 738667310071709708) (lf 1663171) (lf 1663171)) (node (lf 7584211047) (lf 828750297735561248) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745239183) (lf 12080021509) (lf 11745239183) (lf 11745239183)) (node (lf 3691421747) (lf 139652339056726) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 7969786151448175050766) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798647) (lf 855775194034716710) (lf 7986798647) (lf 7986798647))) (node (node (lf 5973155865) (lf 954875280248963148) (lf 5973155865) (lf 5973155865)) (node (lf 1405154423310975000) (lf 1022420479572934678) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1826911) (lf 140750239547412) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 972881979022901310) (lf 3162371) (lf 3162371))) (node (node (lf 87650737709102135901454371) (lf 9298113863140357341214) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5570650179) (lf 124806918438968) (lf 5570650179) (lf 5570650179)) (node (lf 9076843046387410583718) (lf 999881586957221910) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424565))) (node (node (node (lf 335889) (lf 3391869) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651620) (lf 125356540198966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 129756131049668) (lf 1153029266142167052) (lf 129756131049668) (lf 129756131049668)) (node (lf 1974385) (lf 1153030366995988512) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 12214919222) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286629) (lf 8043735291414593568844) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881991) (lf 82465117093908) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577798329) (lf 882802289357127728) (lf 16577798329) (lf 16577798329))) (node (node (lf 1540256) (lf 1035944471454072916) (lf 1540256) (lf 1540256)) (node (lf 105016045559987) (lf 1022418281220735008) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202699612319) (lf 846759197344481302) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260685) (lf 972886377069412422) (lf 3260685) (lf 3260685))) (node (node (lf 125906229436579) (lf 14227767340) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747322053) (lf 1130525565012131902) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175145189) (lf 140748226035738) (lf 16175145189) (lf 16175145189)) (lf 3522875))) (node (node (node (lf 1384593) (lf 963857190602063902) (lf 1384593) (lf 1384593)) (node (lf 105015240155279) (lf 131953878499386) (lf 105015240155279) (lf 105015240155279)) (node (lf 130856783495310) (lf 5903633721598635327502) (lf 130856783495310) (lf 130856783495310)) (node (lf 1153054011731804336) (lf 7231916400593078714404) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10182836929063844724740) (lf 13690830853) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930775) (lf 1022424876948422668) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061472918) (lf 127550328356884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072827) (lf 8560136028093227171896) (lf 2072827) (lf 2072827))) (node (node (lf 34636696870935) (lf 1135026961925505114) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685107381) (lf 1022408385884373028) (lf 12685107381) (lf 12685107381)) (node (lf 1859683) (lf 8191075027137100775446) (lf 1859683) (lf 1859683)) (lf 3293463)) (node (node (lf 127005875314855) (lf 100067235512366) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503777987) (lf 138003205521488) (lf 15503777987) (lf 15503777987)) (node (lf 2056429) (lf 140750239547418) (lf 2056429) (lf 2056429)) (lf 3408215)))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (node (lf 7046897705) (lf 9298122879135705120814) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 792710503452540940) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 8560036935707285307424) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731940491) (lf 138547525812268) (lf 9731940491) (lf 9731940491)) (node (lf 11215841098488869093392) (lf 139651667968076) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 8191075022739054264334) (lf 14698569923) (lf 14698569923)) (node (lf 1126035161941164210) (lf 1153040262869221412) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 7896026205551489900678) (lf 16107044869) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 124807723646996) (lf 135801968320663) (lf 135801968320663)) (node (lf 137453652033738) (lf 1044931877552914452) (lf 137453652033738) (lf 137453652033738)) (node (lf 141304358953151) (lf 1153025970828460092) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 999887088878010510) (lf 8855274911780210950174) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 140200551866527) (lf 1022435873809694758) (lf 140200551866527) (lf 140200551866527)) (node (lf 1044961022799544484) (lf 1153022669743390742) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3375405))) (node (node (node (lf 1105927) (lf 3539313) (lf 1105927) (lf 1105927)) (node (lf 11745452195) (lf 8412634130898297126964) (lf 11745452195) (lf 11745452195)) (node (lf 14698504331) (lf 6789194529629104635916) (lf 14698504331) (lf 14698504331)) (node (lf 7449927727) (lf 846764696245076000) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745353871) (lf 918833289090400308) (lf 11745353871) (lf 11745353871)) (node (lf 12282405043) (lf 138553095848026) (lf 12282405043) (lf 12282405043)) (node (lf 14295908548) (lf 8560117990604973473806) (lf 14295908548) (lf 14295908548)) (node (lf 2023639) (lf 8560262118987189125158) (lf 2023639) (lf 2023639))) (node (node (lf 12416458905) (lf 981896878013235276) (lf 12416458905) (lf 12416458905)) (node (lf 12416639145) (lf 1130522263792844822) (lf 12416639145) (lf 12416639145)) (node (lf 8523604055) (lf 140750776483860) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 8191327250706466537534) (lf 3416479) (lf 3416479))) (node (node (lf 11476983971) (lf 9371927861033094037534) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1130531062167699512) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 8560262110191096102934) (lf 57731273498697) (lf 57731273498697)) (lf 3473719))) (node (node (node (lf 598057) (lf 3359103) (lf 598057) (lf 598057)) (node (lf 1433647) (lf 139650191573046) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 140746884251660) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510992432) (lf 140748226428960) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715085) (lf 1026920779524898870) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337380) (lf 8486484175180238897236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 855766396733407252) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248755897) (lf 8191246178216592326704) (lf 17248755897) (lf 17248755897))) (node (node (lf 1302559) (lf 1135023663390621780) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029098) (lf 1130511269347491872) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114587295) (lf 999881586956779542) (lf 17114587295) (lf 17114587295)) (node (lf 3260687) (lf 8560262136579375169606) (lf 3260687) (lf 3260687))) (node (node (lf 8412526037914533249156) (lf 15435874348) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7822338331541218279556) (lf 138001863278660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175145129) (lf 855780690384781338) (lf 16175145129) (lf 16175145129)) (lf 3178821))) (node (node (node (lf 1646761) (lf 1144001175697211422) (lf 1646761) (lf 1646761)) (node (lf 96218744414351) (lf 8043735281518988918842) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418129) (lf 7231799294908138962958) (lf 62127843418129) (lf 62127843418129)) (node (lf 974947) (lf 1153018272636338212) (lf 974947) (lf 974947))) (node (node (lf 10182981059645284720644) (lf 14227767301) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730989123407855654) (lf 1022405085873045518) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691760790363645214744) (lf 87966299193364) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2072701) (lf 1153025970560024632) (lf 2072701) (lf 2072701))) (node (node (lf 52231030431771) (lf 1080989263820882020) (lf 52231030431771) (lf 52231030431771)) (node (lf 138551150198964) (lf 1130506871569350692) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876195) (lf 7305649325995941199894) (lf 1876195) (lf 1876195)) (lf 3277083)) (node (node (lf 127005875364007) (lf 102266258800686) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 138004279394384) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 122052099571738) (lf 2056431) (lf 2056431)) (lf 3211609))))))
set_option maxRecDepth 524288 in
private def p31380 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eb2862cad507162842861d0bf15a9430615c82bb14511ef642787bca17b1aa485dc84f108b2114344475990a21d6285cc0bf07592dfe85385d10bbe16ec84f90ab0d1642e437390bd16fe01d41a086fd217e0aa485d8acca17f29e41c38a5ca1772f6413b85790dda18242ff90a4972b1abc31e84f5172a13ca852c6af0c7a11d42398b958a6e0fa438d881d0b4d2dfe2ef868b0dce18242ff8b7f054e42947e6827708e52dfe2ef85d10d161b9c85e86fd16fe0cf453c892d21762b3452e838b17292dfe2c386fd03c629e437e837f13c628ec1b581c916fd42f637c8ad4a16718242ff90b28ea7214c3a950b98bfe182485990b8a17702041538a10a17342ac85385df216e300c2b98b74a16f050485ac0e3010142ce024804f08e5427e2ff909f2163175c33750ab8bfe42a62ee866ea13f427c56386fd179e29cc1b789dca13f1a2c85586e72162427c0a08b74a13f42c434590ab0dca17742ef909f16ea18242ff86752152038c0408fcd009211ca858c573180525be4b7896d01012e560f486f90dfa0eac1038b94a15f3e3c3dd474b8e9603e44198768a157429c3708c0f2156054c2b88b74a157427c601860915fa117485550ad8e9221343f850ab889a2a5a854cc030c1200f401c845b17d62bf42258940a14f17fc33750a58c1617fc7ec808100920a4a3c8c84d0f21427e37e909f06fd428e0f28326a143050c040509f8d261a2c2eb86e505ce167284ec649051d1c3637b870c900f0d444038516a1370b3c166902ea07b1be4329903c900f1f5c3ee8806a1331be4361864b0e4d425e37a838720b51c1e37b8706a12b038c0d747f9909e1fe2849c7dd0fad42463df908f907a207a808c6f5070e4042846c3fb0b65422e42f87cd0e2b1bc438a8683069942267d98854a10f197c14a828aa10b094c62050838d5e18f438950818c0a1a6428f507f87a200ba83ec42f08ad41ee20e8080a0f310cc249851ea0671bf47be83651efe0b3416790328ef321443bc47898f12400e80180609efb1bf43068245048e3df23e3c84d0f8d1f2e40487caa0ef123426650758c5619ba839c6390e2520be41785f0a0e3191439250478872411a837c649051540c636287248a431bf434e82cd059e40c429048578dfa147428d860d0d3a0d9a39fc73f10ad41b616390168e871d0c42a8702a0d709043075069a05e183a833c6fd04820e74329872b20cb1a441b35063817e11d2830c3dd08ad411682287f8a0bf1a7425d480190c2200238cc6f10e3141761fd8f789f571bf47d5505b8d661c5a82cc6390d661c4a82bc4fd0999415637e82c7072e0d82829c495092e00ba828c6fd073e1caa827c6fd1ef5413605a82a8855f08c415442ab855e01dc155504b859e1a7a27bc6cd022e0caa278c4f70d1e13c2824c6410de21acc1c78714a08f191c3075045909e2192821c43b086e00ba820c6f10d5e18f438a45ab8af616aa81fc5810c9a0fec36485b8a07b0e74393503b87461c9a81cc2270442167281bc5810b0a080a415c743105617c2416c5f104d220b442c87a6900b17c442a886110551d063a08804a04f1bf4813503590b2200a819c43f206310f4017502f886a10c4017502d8b7a16a240ec81d10c940ae2c18585005d1fb641e87eca0533e0441a502786f61c32810c5812041409631c90238de21c52810c5f90b39407e317860ea03b15fc316859ca0371bf41b35019817e09041cd828ea02f1b3408b8324a02b402c42f481d909e2072809c239052e09a27c2cf850be1404615d834ca01f08f415d8354a01b122426547138de21c4a805c86110a91ea641e87a8a01308043278204a00f0134100864f1f85401619a80610f92400e419874aa0030b2c34f80f306493ffe01d82210372077a7fec30b068d3fee026822304e608020a8c76510a61e120a7c1510012053a7fcc2c106bd3fde08c86cd02353fd615f83249ef31b2c7bc4ff389a2136434f4ff19fe2388410f8e2e9fe3086c10e8e389fdf3fbc73184111cb13fbe209840f1cb93f462d784191fa13fb60dc81dc9fd715fc2c183e09fcf3f9c72884091cb93fa60df82489fcf10442068e4e9fcb118c7f183fd0772115a7f1c41508ad3f860a1841f1fb13f7e3268fdd885e183a7e8c04d1fa13f6e10e82191c1d3f66026822501013f5e1d4865307593f5610d83309fa710cc3074fd1840a00b41fe4fcf89d2138c34f4fcd809e10640404e6b9cd6196c72f4fcb8b021be4361869e9f930bbc1a34fc782a60bba7dfc04d1f7d3f0e1108fc29f8b04fc0d74fc3809a06e41024fc181be038c61f4fbf840a005c0404fbd8de21acc1c8871a9f77211442787d09f7301d42854fb7891213f42654fb58caa11e27d9c8610f993ec608b81a49ef73dec2904f8b8af21aa430f8f8a9f5f0b041774fad8afe166a7d5c3630bf61c327d4c773109a1d727d3c6cd0d3d3e9637d84330a3d3e8e37d8f889f431bdc318870c9f3f05241aa4f9d87a600ba7cdc6fb0932153421c85209f3315fc1ee85a09f2f1a9431183710e053e56219845e9f271bc438b87190cf6178c3814f9190c63e3e42c87ce9f1b0ae41a64f8b839216427c4c439093214827c3c5f110c63e1642c882c9f071bcc0a483509f03218442f4f7f8a3e1a741b24f7d8a3e3dee24f84a1005d3de62c0864f03fe16e27bbc6c70e553dd603a807b0565) (ReplayFast.packedGroup 6 0x812104c04d04110ff602783fc8e531be439447278df21c9a392c6f90e491cae37c872a9eef1be47bb4207809a081a0eec03b03b9147637d851c8a371bec28d45198df6146228fc6fb0a3d1c2e37b870a838b16140e243c38b060f0a2dcc5810b71046e025811a823b012c08e41218096048208fc04b023d030602480c0814b00e40524119809604622cec57f0b39167e2bf859e8b6f16042db45b58b0216d22d9c5810b65076e01d81da83c700ec0f141df8076077a0f0c03b03c10f8601e83e087bf00f41ef43e5807a0f921f1c03d07c50f9e01e83e686bf1bf41af43618dfa0d821b1c6fd06c50d9637e83649f2f1bbc7cb45a18afe1682384c6f70e1141e637d90788b37189c2cd50818df6420281bc04d206d3fae01e8fea987709441268c3a8e6f1cdc008513781a6035c71b513581820244899c0930c1d3b06760865b1d7944c65688a11052e278a897c3fd0b060efc34f51298d3e03d4894512d8c0e091c122869f2257126c24e802ea253181c30280952055449e1918199064d449631e85a8a2471a34371512180920134146510b8b0207fc885511f8c3e072412b511d858e0e5c27b511b8a8614ec4de508d8d7e191c2c085d12119446631f86af0e352bce2bc857b15e5445e28486e695d71abc3588aeaa0170d0480551158d7e14043734a238c8218f4511510f887602ec04a50fd827a04ec37350f38d2243c637186e502860d1a877c647215310bc23a506589261a7a805c33f0101373e025804d0655326e64d8d6f02ea373a087c6c10682043c1924f898c8e42a2746c7d70fba43ca738cf81101939b62bd863f0d6e39b26bfc61b0d4208f41c58d7e9cdb07a42d44d7f8c8235f6377900a966b04bc802485f8af220343da858d05be16ec19686e48f9b1a8430d87038dde1c0a3a1c5812215018e49486ef007a166c3768063122a22e4443861b0d424394469911111ce08ec1b787430f7e24c43e690108f7f1aec86b47438576221c1b7823b007a166c48a86a10c361bbc1c090fc80c724a401e859b00760b4c48a888706e2072487787bf00c624c41b3c6bb2079018e3df82410dda018c832806300de0b4c03886ed0f7e00f42cd8915110e07241b3834711a601b401d80731d1a3a1c17a8e711f7e1744372406380de0b4c03886ed12521efc01e859b122a221c0e48367068e234c30d86a500da0054031803b00e60e6c08c885f0e8616045bd8b351f7e0be45bb485f90de005403780630232234c2bc806d003200ec03880730d7a1afc48c8fbf07fa241c31e81050a9635f46bf8fbd0b4a219c57e858c8e871efc1cd886f0dda24a401e859b122a221c1b388d306e2186c35286ef1cda246431e8f891f7a1d0c42f436784820b1c1ca83669d6b1ee43d1c83d0f4539b632485d10b6a09cc882481f9d1634bc16d8ef8903300e401e84608f7f1efc49486050d3200e401e845f097e23e43e7c53512011efe01e859b00c6005c01d80710dda2064887870f21e2245445388e7117215e4320823d0716439410088d30756442c35982bb123207a475a8e6d0b1216a440d881f10b220f43e787bf20220bfc1b4832d05e144461bb8faf80763eba887d111221e43c601d90f11171444687288b8903300f42cd8063002e01c440c820122164442889c64708ed444648a88d3114e24640f4806300e2005c100803b110e0724738510f92621aec83890d70abe0ea27c6c23d1f19443601c8154a217174435e90b2903300f42cd88191229441e88281e5052a09a240cc6c112520b4c03680710dda0aa4882881906fe00ec443837103923a2a40cc06d00e20aa430d85790d4a0b1c8458931110e0dc40e488a71232190411c86af220e0e041b386030ce216ec2c6880d1022218442788190f4216a41308256a20f186c377803b220e3a32884c6470ce9441e48c86af114e19042bc839710de441c2dd858d101a218442f8f890e35441e3238670a20b17443218670a1170e6486b4f898a6e15242a5890d1f12241a805c7032016422a881cf1d0b123c52880c5450e2543fe01c815ca1fb0d343e6c7430f9943ee22f88f8a1f3134c34f50f785a21a7a87ac6f5047a0e0c1a650f390d64102878c2c106ee0bba409c2df102620f43dc50ef86fe3a2a876c25721d7204442787a0a1d3180c33a50e78f521f4a422c84f090e21127ddcfbb0d11439601d90e3857e0cf417650e183922df286fc20d1749432e8658060a1bb09c413b8366a1b70184865809ca1b301b403882a8a1af191439350b38c8616d24bac975215b124c25f459b8afe175c2cd4beb8a0213ba57ec83d10251bb63768039007a182422d8039007a23e46018beb08962bf2855c6f90dfa09dc1d750a7933a427e1c88a44981f0e2c5ea45a78c7a169a3a4c84d0e9201825bad0ad00c12b764c8838b13391bb685590a70bbe17fc33a909f15ba42cc2dd86ed0d2e2dd43708c0f21ab1a8430d857905da0bac0e383690b1a1c0c867c811109e216a607c6fd06fe43345e74b7598061a2c8678b750aea303a869c13b010143461398202a19f42dc85a86e68ffb1ff43b7c8510edd42d609f90b4908721644218688a19b43344e8836d139143361b7837114551d2e3a580608ecb214c3b250cb8ea61d1a5bfc0e902112b762ff8b7f0ce92b6656e85230a4a2b6256ecadd0a5e2b82864c13d0231431e15183350f8e)) (q (ReplayFast.packedGroup 6 0x10bc8f483ef010204ec279869d0d322d6a5e5c1b303952d6e7e78bc908e9218639987310dba1b4c5ad83410c8e18ac339822f009e10bc8f4886107de0204070845c90c3191c3158673045e168c2178bc910c211d25e4c27701ba0aa25adc6470c5619cc2d1842f232a0a9c7f1842f232a09dc23a826f045e013c8f4883301020d148f6837f075a156c8f5860f16b6433455a4b5b96b62f2c2ba8bc8a3db10bc37e860f0b0615fc34c907d09760f8a8f4c03d0072116a8cac22f009e10bc1d583b10dfa47a48f5860f06ba0d64154912f00da46528f5c5830d320ff42ad8475032a13ca8f4c22f23cf01e415451e5861209cc8bf51e38dfa0b1c7d351cd858e47328f0c139023d477e32681fd0b71477607b91db8eca1dc28ecc64d0c1d475e320871aa3ab05d464c51d3856e46328e8c2c70649467e120919ea34318748d051cf8eae1da28e6c3952397090480d47fd8ffa13fa8e4d12d06bd46ae36091aaa38f07fc19551ad867a46b28e2c1050601470e36383990e4d47061c68a76a37f0b1c34f51bd8c9a1b241fd85b2a3770724354858ca3730e4441251b78bde0d528dac3930e2d46ce1c991aea3630db442051af8c821c628d6c2bf05d521263638653109146ae19e86e6a3530afc19e82e8a34f05241a951a583920b7a4f8c61b0c4627c28d1c653073a1caa8d0c3c90b2145b61bb82c122da462a8cfc3771ff1462e1bb918aa33b0b048968ff8a3371a6c1b25199a086183a8cbc7c7066d46568968364a3271b2434f5191885e45a63269168a31f1af42dc5091903a39b217fd09105fd46362bd86b72175462e1608360951b0e1454651898b7616d23c4c7890351461e3a4875ca30b1e342665183820a1ae482bc48920ad41de08286b920ed0d3e15d834ea30304f408f517f844a081a8bec5ef0a2d45ee24884baa2f30f4425c517785820baa8bac7650e8945ce31783e2a2e31954307516f85821a7a8b6c36504820ec25bacb7509093eae1bd8faaa2d709141239052a0731af481c516987f611ba8b3c5cf216945961de83dea2c71b0c3258724a2c31aac85d515784fe183a822d045099940e62e785b30b6e17cc327903922ae08028afd0150e05457632785b2a2b706f40ed51598c66183a8abc1b90b3941fe161907f097d1e363fd878ca2ab124425c515382c236b28a8c227040101861e587db00c1453e3168706a29b3dec23943d98c5e0f647d6514b8de20e3415c871b2293210c431514784820a4a8a2c62d1f59450e11985e0a2830ddc1b2513f845e0d1a89ec28f052208fc102513b84261d2289ac24106bd1f5e1c687d70d0d44963a387b10545404e30e90128e731ce43ad511982161dbc39e50dd885e41863179060a1b710bc23750d58ca6434635d8724a16b18bc1ee8faca14b1944818508b8c621c1a832cca102d6321a82dc22903c540ee11885e0a05b126428c50138792162a807c6bb1ffb194439244718c0211c27f2c3b907f93e167c2881a90bf1aa442f4b958de22e527cfc6f121493e3601890da9eff1bbc86a48078dea201a7bdc04922692dfe37d8f7a90c3013c7f248598dfa3dfa429c6f51f3d21462bd9124909f1bc488c484d8df64192425c6f92115212637c903a908f1bf486e48418dea3e3241ec04316fd169e2bd85a6907701348684833845e42d2418c13b1ff920be31d901290530e0c80748258de2416a411c0e105650d4637a83508b1715e42c540f7806603da0e6c0350399073e01a81ce839700d40e543cb806e0f2a1e6c037079902660188098813700c404d409d80620272085c043021504260218108821b010c08641078086041a07dc03301f502a602080a8815b010405640ab808202aa058c041016102be02080ae83db01140f641ef808a07ba0f5c04503d503fe01980fe879f00dc1e741d1806a07420f8c04503e103f601980fc81f300cc07c43ed808e0fb21f5c04707d51c5e37887168b5315ec2d4480f90b2203a3a7c8610e9d1d36430874c802320cc00847e390661f8a3cdc8330f351e4e41987928eaf20cc3ab480b906620923d7c8330f5d1d7e419875e8fcf20cc3f3473b909a1cea3f0c84d10451f7642687e08f3321343cc4773909a1dca3b3c84d0ecd06de3ee81b68f831f743e047a58fba1e923fdc80b0ff51fbe40587ee904f20f44174811907a20ea3dbc84f0f6d1fd642787f48fcb213c40847db8fb61f92404c7db10511fa63ed87e88fd7202441347d990121f623d8c8090f611e76404879c8e73214c39c477b90a61dea39bc8510e6d1e5642887948d13212c344478d90921a223c5c8470d111d3e42086888be320c42f8442d8fd610b20dbc78d036d1d363c581b680c31d3c03047478e9a01823a2c74700c11cf63a2806080231cf4008473b8e76004239cc73900211f5e3eb87dd10d61c6a401c6370af640b2343c549071a05241a786870de20d442f786830bd61c6c43188591006145a1a6c6f506990d5637a8354869f1bd41a743538dea0d4a38dc6f10e35145e37985168b1b15e42c6458f8af2163a2c8c5790b21432602590c88f7f1be43df50d78df2435a859c581216544e631591088ddb1bdc37650718df241c2818c6f920613fde0258ff6a00f08848035009809a402281cc57f2071406632a90189ff31bf47fc4fed84423fb27e8c2271fa108060268200840701341014205809a) (ReplayFast.packedGroup 6 0x4a6e5bd858917694a5e11581de999b2d5c5a782db162d32ae328855f1eed2a0e29f8a828ffb0d1c17987fd02150c660218319190d2c4e2f985fb051d1bae0e082d08b630ee41f14319808a32ac0238ccd16262c44375813d09be105c18c811d00561fa42d883fc8633012c18f8319061e1b942d7912e89db10e423a44e789ce13b434f46eb808a32ac0238ccd16262c4437584e709da1a7c18c81c1252e081411386e2a52f011c1fd8ccc8dd701146558047199a4a5c0228cab008e333494e8fd1253604ec375529d863e0c3c373529b823a3f4401486eb2533089410252978b5e16c437152958372076a8a8c5b922a216ca949c5a1045a3eb2948c0e108b54a3e369869ea51b012c02481a496ff14845bf528b88661472944c3d108ad2dfe5bf901a8a431a742904b7f8c1a09141238b7ea50f1acc81152858456078a941c6430ba219ba940c5810d9249f293fc3790e1149f6248869ea4f71b041924679a2be1c4a33bc6790be619da93cc139023549de34e8f7d203549d6328855f20a149ce396908aa4e304ec08f45218a3210fc290526f87f61b2427751018d624402936c6c124d53f7e2c08fdea4d71bf48df52699f02420a933d09310d6408a932c22905510a7e067829f01321d4c3d55263a04617ac1a652618d9216ca1afc2c706bd497e3f2858ca4bb08b40f1525b883a0f9a92cc68f092a1b8c20e83e0a4af173c37452558df21b1c929c2bf0d3d494631c861708fa1972927c23b0699493629d9082a49716ec14a865ea4930f742cd524783720802922c3dd097d20de4078836a4870b141755241892612ea91fc68f0dd148f6360833d1fe948ee352836d0e0548e68148712a33b12647d248218dfa46723e0ce6d03d220843e08302a46f48dc09e811b2192135418b923493d7046c1d2811c93d348e44f4852713d548e6291853113dd018e2ef8063010148de07880f3246b1b5434f523382ea41ea918c26703d548be7ef83fca45b04743f4c0f301e21a7a3b0c7e90ec148ae11f81fb0c9e0a2a07dc0e901f5463e8c785e088c311842fc8458a4530b0c1648346a44f0b341228364a44b03dc911c33124431f2c3b5521f88020ecc07c876d079548762d281ec9fbb0f8c1ef862f1fb9486e12f80c0a43317ec306845c88ef04fc06d8b4c88e311c423b5217820e003c0f552158926146a854c6512151484e34784baa42317cc300845c9fc705e43edc50f1fc51db63ed876ca41f196c7b9520d85e604148f08dc0a4170afc5b452098d96193c0ff85b48653085c01a80430252400a190c3290d220c82903c13101d2131c08543338f960cca902c6bd0d3d480e25b869ea40310bc22e51ffa11e1e2a586c0d9161947f63b3875ca3f703a407c51f98ed61f2c19b51f581ee002404c400b80ba0164005800f23e947de18983070d3d47d604c91f3a39e03e28f5c1bb03b947a607580f8a3cf1dc48ecc76501f1465617c81b303dd41ee042907aa19f1d4c3ad50b981ee476c08440ad810a02b283dc0ab20f61d6a855c0ef029a04243b9877ca0f71d4c04d4fe3810e02647e7c14d0ef21d4238ac69b0d1a0c9a342c6f50cfe209c3e988670e2919fe33f86851a13408c605cf9106992fbe21c85550a312f8e11481de9743410c8ec4b9f85d60bbc5b8c22b03b92da6360832296bf064c5adc0e31f892d4e0b4812710c203bc3ae877302112d3601e907a967f433451d89e306d629e2586c08b0149014e323862b00a62c32587d0b907552b7e56685310a4e2b7a585c49909e52c06867858a83331a0c1a640538c8e10bc0298475045e2f22029c0530c56191c36e86730332066c58041998c8e18ac36e86730e46014c21791e908e6013c3698b0b161e1bf40cc91f3075e0fbc153900b075906668f2842f08e6156c7f2819908b52c3e027822f085e183c13791e7232a0c147e7912e961708bc3a18b0b04e608041d581bf0dfa183a585c30d061242ca581c0c9018e38a2430c08901551fc606a80cb192d1f860198037006a3422242c20f03e1014e36e862b0c8e19cc1178bc90cae191c31588610ce6014c2c0868d085e11cc7f191ea80a710bc22e858123ca2cfc5a68b0b045e15fc2c2844101c2077458180451f8a014c5878b6f17fa2e2c0658135081e00d45af4053808a104c10985c90fc21fac3f8805316c62e145838135006a031c3a34053890a01540298b5a96072ddc5cd8ba5160608642078b5296bf08345ba4b5b96ea032c06a8afe961711045fa8b9f1812084c2088b0b16a7032c24287f10fc217225a6c68d0d261604217846901ba09dc5ad80c11fca022c22d4b3f845e10bc5e4847290c318ac217864710c211cc237819b0dba19cc06e82770182022c22e4b3397de2e7c2d28c08961b1b743394b09895e03e2580c0dd04ee42ac7bd419982be10bc23a819903262c045868b4d17ee2f8c5d08b3f16d2302c02080cb011202ac01b84090426049c8c34b0181c208bc154825f1602102c209840f1e952c06584857516662d4c5af8b0116e2010c0958213006e032c8c380ae96132d945ce8b0917be2ffc09a80450426031c0578037230d47ce37d90ab0ac211d22e5c7470fd6172a8f6cbfb098a2cf2430c62b085e168c43084c323d947c631186a30e05169e3579041103a169a8f7c0f5005d47b67f2845684d708f41354fe5882a3f925adc22f009e))) (q (q (ReplayFast.packedGroup 6 0x16f4736524f85720dac927520d82be4832031c5dd00c548162c09204974316045d051c98dfa47225cac57b17293e7e2bd8f9e9f0f1bc47c353678c2a4e2a992c56b264913fe09884fe8e8f084c3a35259896e4962912c12f244944b637e912ca25f013c89752678d66499a998c41326cd0a460ba8290a653084c994532f81964cba96ec0cb266148ce04492dc950714ec54147c1818a48ca33fc6b70f81179e2f3867e8faf15243eb538d85764e32943c639250d4dee09e937aa6f304ac9bc425d825e09729cdc0cb10c14e6606580aaa72f15fc92952cd82564b325e5c20d179511de1198476a43b084c90e474d8a8646e22bec57d0e9906de2be81b6a70303849c0537d827a4df29cac37d0e193fe61bc8ff8a5c7107497151a38d8a468a905c33d2415477e36591de815b0314056539384520772581c0cb16051fc606b87f093e318544f848518d5e214241ec125107920ee111883a90531bd44145391845e208a425c6c710954ab606c92aca48f0884923431980820c622d8c4150b6132ae1d28caa8ddb17dc37650078372401a7f6c03b1fd94e3e32a80bf0525499e1c3926720214e3611d838706993e1e2bd8f8720810d7e1cc835ea6c30b149b0538ba2be4a1a838c6bb20e14e260d681ab01014e1e16282ee8bc7178c2f28d08a70b1b2c2dc50a1845e42829c1c3e1004e02929c0c22905654dfe11481daa6fb138408e537b861e135408e4ffb86123fea99bc3df266e0f8a9bcc4c701de042a9bbc02501494dd636485b6a6e7010c0958748a6e33eb40ee536f8c8e0ac29b6c55b09e10a16121828522654dae2fc8474a6d319542394b0981d604c45845367843e04dc3a44007806e1f743a4800707950176301860d08f10166140860e8017017402c800aa6cb070c12453638d7e13e29b0c2c3005d4d7e01681dca6bb191c217862b0c1d42be15d8303215e0d32838c73120e145be37e916ea6b7194c1d38726a6b30b0c1629042a6af18ac21790ef26ab09ec9a9c0dd1ef54d4634786e6a64718a43834291a5b203bc99142898522180c144534f8b9e48229a6c62d0e193fe67fc85fb0e194d2e4358718a69342642f05173a2e6117222cc45908ba18bc2d85347a0560ee434f82cd005d44d61639134a68b160c2bf83e2a68712642a78518a1bf03a486f51fb824a47ea7fbcff725921a7a9a0c13b0616046299fc6270b394cf697383fca677113499cc08526713e663178f98a653099c9945339818a026a99bc62f0b394cd601b840920054cce20b8080a5d7049c9755331889a48ca997c17b01554cb613e860ea65710343c453298b4a07c2993c6d10fd14c9620b84d7240a0ff2988c08701a2432c9885187a30e02aa991cfa9020d47660a092d48fff165c25f44ff89fe47643ff532188ae2b5a98fc3b307d54c7620e83e2a63710641fe4b45968a06a297ad2f501ed4c661dc841507bd4c5e0a080db262b06440d753138836142a988c0d10896026a987c0d1261b1134985c08701354c26362855925a54c1e249851ea60b0504981c0db035d4c06094821f020e0cd43bbc7cb0eed41ee062844f20f5437e09291e721bd4bfe062907aa5fb08941a352fb810a031405546718bae189c33852f98fd2046a97bc0f925eb1d943c281a891030c5c18e869e8f7f1cc43df430d88920f2a182c30d060a1a7a43fc22d1f991ca63638728803b220443f8080802b005400e8080a5e706f416852f18026006c04052ef889e026a976c07500ee0c141718346a5d7010c0b087888f231fa43ce41cd87760f8202fc6bf0d7a0ff2005c05f049e002c0e687910f261d543b48099001203e2974cfe525cf19342da52e5825a47a2047c08d011e183a971c59707c14b8613380a8a5bf088494a52dd82ea098c05452db80ee01fc052802707bd4b660ba88608e9700cc3a552d7806604c4207874aa5ab00e406f8080a5a7194439552d188e210bc2379211255b195495651a38ab2468a852c55921492b661de83e495af4b4456c85310a662b5a968c52715b111ae232846b0c1d09ee138827b0c1d4b3e07584b3243d4b36263810884bb03ac16d80f684ab09542f2825c8f3b04f426d811a8e8f011420385a50e8e1e740f752cb80f201dc1f1802d03bd4b2627280f302353ee603c8fb8a58f080c01280c0a58b08340d981cea587124428084bca583022405452bf8b1a203c40d4b53898e031c5a952bd867a2d0a95dc04b009a1c52853d0a714f6297c1c289b0a14f429c1c3838d13354ae61c6899696372c745bd8bb305ba2c6a95bc0c7160d4ad632d8b62a5670b6409780f6a563049486fc0e9020d2eb65d68be708122ff2602cc0521be2e2a5e5c2dd17954abe06c92ad81160302950c08701312f8e2bf858517c547d60c88292963b47d458e82d7163147d616c82db16f9301610c821316ed2fd601b803517012eb6208840d17b92e963a487450eaa1d948fa4b6b96d62eb41078ba496d708741098b8e8ad7105c95045698ad62d9c5b5856916c515ae6028bf50ad62fe2602c5750ada30125a2c7830ede041a5a1c57f0b0a4a5a58acb4516860b6c58a52ab8b122d72954c0b508e94a76953929d16cd4a9e2b9857117e94a962bf8585045a077a606cbe909623032951d08b1fd51fae3f58746a54316042c184d707f94a7e6068c010aea2dca94ec56f16c53a361c58e8d1081) (ReplayFast.packedGroup 6 0x3faa79c0e90e9553c605f913ca9df109441354ed8c521c32a75d01d25be16d2a74c9e5039228f2a73c37d26991a061c68680a0d71bf483554e58dee494aa02c62f28093f4e37d8fd2a65f02249975233819248ca8c9c6fb2325468635391a08b571abc2d554e38c56116a9ebc60727614dee2aa93d6a377187c8dd40f381e64dea23bc04908ed53261bd94c910b153867e68081009211c23fec12b0ff94d1e02793469027187c8dd81c91025537e096874aa8871b0ca2154dd8c524e52a6dc5530a3553660df8208a9af09cca3454d58c961b0c92385b4a9a70df438554d18a622a72a67c62d287953367c78828a99702fc7da54c98bf21c32a63ca05052e275287ac2bb21e942e607490b8a98b08f41a654a78d92529aa61c53b15451d063068740a98310e428f503587720f8228bcf8f206a145a8fac19323e952fe3238472a97b02fc0ce54bb88fa185c33054218c7219724f3c5270a66279a8ccc64723310c0e0228043060546de32e942108a1145e8db8516a9731bd411d8619104d52de20d84bea96b2c349f194b3887611d2a57c3c5097d1d0632a94ae8d031a1c7c886808bd3424c43587d50e8212342a2871b0bd2145aa58c60d051952be05f828ca94f0fec27c5467847652ba2f1c2bb070e178c3819467294d52be31c9266a3ff15ec8ff8e6ca95b044c0d054ab814210d422e54a98c5e40bc01783d308ad500637d9400a94f178c8af546790aa17ac7d99010a32716048c952618c9e4982a30c64728cd4f6e2a9843927b651829b3c63926cd20663158818a94b0ee49b454a3a77e16e2a50c3f50785527e02580490339464e24c9192a93b08ec933549b8fd20482925c23f2495526611d836f23e242241a6436384820dec1b1549786f22082a4ac6392201524e7f68326a1d743ac88f542f8d9650baa48c5b108ad523e1c6924e9a130e2c320823d1a115236306828ea9173ecc406548986fa1c22a43c6490df618aca2c54858d8e51f2a41c73b085952060fc8322a7471a749d19402a8ff10fc28c45ab8c7a16aa8f8c36f23e151f63288726a8bf0e248d854038592500a9a1d45f0c024d0aa3dc6c50d3d51e621c94788e5f18a43978706a8f3155428e54778aa23e8aa3ac2e50d3d44360d7910ca8e700ec17754718aa64b4a8a8c3fb0d9219348a84f878c7a3e1aa37c64122bd51b680d86910e5520b62bd863f03d220b27d8c3a11f6151ae05f8288a8af191c33945e78de2179a82ac37b20a9498e05f90ee9feb19048114689a102515c28f45ed87423fd22f3c5e70d1242ec849886524c5179e2f685e6a0d7192483544b19e623c8c2588d2ea8d3088c1545467a6ae44e2a06c4f309e21a5434c849d0936013ca06546586f63e82a31c55327d951862a98ffca8bf153c818545d8d8e0e9486b545b8aae4a2aa2cc4331f4a4204a2bc49f09425036a06860ea8ab18ac900445b885e116aa29c3a51eed51462b98ee2a89f0674391819ea3bb03a409291dca89b0e9ca25c55f25a5512608084cca88f0dec89a5445828206ba19dc2bf06760baaa21c64b0b65510620d83e6a87f18b42d0543d807a00ec2d0543b8b7646f2a1cc653074e1caaa1bc62b08661172a1ac241228150ce302869ea8631afc160912d228150be32685b2a85b4d8434f542b89124fdaa14c4390a392c2e35f8b0aa49707ec92554278d820cf4374514185824502a12c4110e91508e32a8474a38b1ae48e254218b760f147d6541f84820e6c1b1541d8d7a16caa0dc6910dd15066026804f0b71505e0f4882ea82b3f9423754138372080aa08c377206547768ee8106a81f03ac07b53f78af64fda87bc02b005a43daa06c243047e00ba9ebc43920c5404e353861727ae404aa05c3a1238d50261d09016a80f126434f5405805a0f4c9495403859600baa00c6550872183a9ffc63127294ff6184828ea7f7195423753b981c24ee241bc8370cb94fe65868154a7ef1ad485d51898f522044134865f03ca46229fac64b0d8616d29f9c101064d4fc620d83dea7df08fc0fd81c4a7db194c1d18f76a7d7028c05080c0a7d30e6c8cf53e78bf219ca7e9c62b1fa54f9603d807505514f8e07080a4a7c338b46e481791acd4f7e11782a8a7bb146c28e869d0c1a0d929edc68f0a31114e22984550c1d472e1ce91caa7b31afc27953d7906e197a9eac74f10194f4e2179062a7a317cc3008456a79f0eec1f253cd88360f8a9e5c63b0cbd4f262e793c78d7a16d27cec62f1f5a3e742ce5135872a44d29e2c3bb07bd4f0e2e79039278316742cf8415077218bc1ef53bf809e0fe401753bd858e405c88e822504054eee3008518a7673fb4145829304524eca8a6c6030c0e18348a653b984620aca8e3c6cb238d4ede32781fb038a49742da53b58de6122c42153b381ba0aca7cec1d71f394a4e2d0929303b54ec616383972035418e32a9062a75f09041cd901aa75b20ac41a53ab95fa20442c6824d0cbd492e327828b249616d29d4c0b508e10d3e15d8149091a3eec1a753a7a74a146c28e84a1087e00ba9d2c49f274710f428c51078472447a1afd1c30c060d7a843c64f241207fc2dd9086900f441c3a146818a92052438c87170bd617a43408806a7431c0c80a91b8a73f3e5c80a91b2a73b0b1c1b252bf8c2616f495f938aa2bf457c81142ff8d6e07a417f938aa36348ec84491b0a717)) (q (ReplayFast.packedGroup 6 0x1c525c1c69b05d520ee87089e48e8f56e42c5868d0b76575437492bb0bfa181434d857f0bea160c3398715027a20ec5fa95ad0e8e00f41f082ed08ba0384040822306462e0ca74929aa55715cc5f6529b970a15cc5a747478bfa17d42dd858b0ce6195c30285810b0a1d1c11195ae8e8f4a6c2dd8bad0e2a0bcc346869b06462e0c3a34bf58b02160c26f83fc9707038cae1483b8d1a16ecaea86e90bfa17d42c586730e2a04f4adc865705e616042c2807900fe0ffc20d84172bb620ecae195ad25361d1e10f8bf5255604ccaee80450e8e2e145c180d50b4a1faa3a3c58903662f745ed80d50e8d57765bb8589172d576e2fe85f50b76162c339868d0c0a1a6c2c08585064656be10195af26d1576630285f52baf115c8408ad6a1c30dc487055d58b7617d42c585fd0ce6162c56a85bb257a0cf41a095d30dbe0a5419695b9147a27941b881c92b52575453d8b4f27ae4252aeac1c9171215d45c255d38bfa17d433747158d1a1a6c2c08585064a20ec38a52aba5562d3a2d4c6b50b5155ae30285f52ad52bbe2938aeeaba3107c8c755cf8bea1c1aae6c0d90101162e2c5833d15a657242c555cb85720db416f55c9947a2d0cada857f159227940e48b8b0dba2e32ae2d5c51479571e2fa81530e1957160e48b8a975f07244f2458b8b16571257dcb8d175e093c57d55c58bea1c1c56a852721022b02ae1c18b035d56ae2bf858113e301e403b85e08b1756ac2bf858b0b0216ec56986050bea2b2456786130c6e27c4ae287e51072197423e95c2ab8b27942bf8ac90bea1c348dd837d147927c62bf95ab0db61a642c184bb2639162e2bf95ab0db616ec34d85852aba2b544f88ac913ca1a84ae283c50b161f9442d8f970f9a28f41b482e8ab8b181434c85f509722ab429a95c388ae2a7aae0c581159d56fe20d9344ab6b15fc2c095b5159156f6509829713c956de29c8ac0ab571a6cadc95b72b562e2c4f281c92b770bb451e55b98afe2b22adbcad30b0256d62de8aceab67196c5d755b18b122b22809c5bd202556ae2bf858503c21a6cad582eaab5f1a3434d827704ea0c8aad5c68d2b561b92ad6c57f0b0a4e4aad5c37d0e694ad65b792b516a956a615c86a90476072488f8eb505bd569e30286990afe17d42c1841b08ba12ec1f255a58dce107c81d55a3883e1782ad0c64d07f64e12410d47310414ef609681a8a0db41b49de559f848e4ec240ec0e327bd16ae841881d0b555676505829713b5566e061809aab333ba474e824f18bd4dae2f9936aa3c712448f1511d8ae615c47b4506d802e44741cb906d044a0b1c9d7901b040618342ad9168a77b0e5c36682c71b9e4ebc9de55978a021b8a7d3d4031f4d56562ee85df0101564e36284992b0d5646323804f0092563e21784728d87192c3619418ab1b191c2fc866ea09b418c826558b882e11baac4c5d1283921fe01d887ea77b045c2ad83972762556c12393bd2256529aac3c04b009e13e2ac2c6cd05921a7aac1c27b1ef55606360884c920324044818080aaff113497f5333809e4ccaabec42f077211ca863c21b218d55ee4318f8f10ca1edc43387a315fa187c11d82b906d61aa40e491bb2022095c16f954705c21644206821d1669439e31f90e6aaf31904605436387360d8aabbc163198917a624994da86ab151424685e90a2e0d5443185eb0e35508e2179422aaeb410440e8850aae71ac42a5871aa86719f4381542d8df6181421f942c8a331beca1985188bcf122435885e6aae31abc38d556f83fa4e128b0c48b22c155b621d80bb08f155ae050845e900b15e430d88050f9955a642e8d7d95fa46ea605cd7d2ad219f46055569a04619ec6be556786de4e32ab2c387250d558e1be82e8aac3185438150e7870643d40f490e704d1557e9238201044a0ba2aaec22d03b9556e1668245203555666d281691985555e3578678aaab1ac433c54078df6501aaa9c03b05d93c8684494c49a5b34b42598f20849718ac22b41cba1121f320dac215049606d40e555518c5641f2aa7c0dd04ea51a2aa6c38b071e2912aa5c38d06de457aaa4c64708dd551e12d80cf04ad55161fa846e942f18e43208a16aa8741d4a2a913901c20aba50fca1f2412299280ad0150e31178e1b785e2aa830e2c38c426b814e0a54135553f847654f61c68350a3bf529c1fd916923be045482141998e321c5c2f58198aa7718342328292a7d710bc32390ef08de4fac2d894e2a207440c7444fbb8de20aec7dd9010aa7318e438c5185891213f437a82bb020a1ae48c24ffd8abe3ff2a9bc0eb25eb04b497a55358d66178aa99c6491fa554c602380450b5554be315906aa7cb4f9484a552d8c8a42c23f5c7eb0b9154ae328846eaa5311bca93c41707f9549635f86e8a163189c858552381c60acaa90d1cf23f5547e1eb84c0aa3b10e4a65551b8c521ccc38355198d761cb47fe55178abe403aa8ac53f2a271ac483955118b7646ea9b2d3650d3d543e2ad8fb1817e3ec2a86c1410102105c238550b89221404279550988de11cc05f8560aa0f10dc98d55058d761caa90bc7730f32485a9b7c08501514d4e06e936f26a5540e08f81190d7e1fa2a80c41b007a012406e90a0a9ff135434f54fd89ba11c27c2cf851cd953ee0f48acea9f30ddc8bb50758c8e41d28b8c24122e153de2498beea9eb0f74260415182a2) (q (ReplayFast.packedGroup 6 0x2f74066c40317b5031e06380cd160a2bdc0ca82770116030c0604b158afe16041ff8af5101e2f9a57ac3ff2916101c467cbf517b5206e30285f508ae2c32407c2310cda17823a3c12d01ed162e10882f903d515de2c0858504be099c1048b9684ab2ae40e489da83bf24548dd888680c7077c2bb80630702162c50982550bfa181c2c08fc317c60a2a12ac2550aee2e0c2bf874716362df23a3c5770e8e09541bf474780c60e04303869b2035077e0ef80630702181c34d87468aef077c03183810c0e1a6c2bb87478706406c53d45779426018c1c0858b0bfa181c2c085771f8656b414545778e8e1a6c17642558e8e1a3434d857f0b0a15dc12a86e52aba0bb22bbc577171a0dec53d457784aa018c0ef838307021d1c2fe86070d3615fc50987332766558a12acaf503bf162c52f40638b16297c4078a13119e2ddc0ef893500c6160456786b70afe2b2456a86a10c361bbc499858b16f256b414a83690e8e1a6c2bb87cd10ba216c57e87a31022206c569866d180a279459685bf05da28f458d82b7162a2dec2c88b851632095485d832f01d612ac068874a965b1d1c34d857f17160bb458d481b8b022b3cada881a80c72e242fa8b2d0d1a1d1c372857f0b06018c88b931d2bb12e263a3868d0afe1604ad286e496f316042c282230409233e4678b7903be0ddc51e48cf8d361d1c5bc88cf17122e4451e48cfaaa6233a5c8c7470b161a6c5c882ec972703fc023840722e92e4630385fd22421a6434d85810b0a160c7e1828d05160eb405c819523dd2de65bb8ad517222de46044b919726077a5bccb8917222e9c16986570d1a1d1c37486a50dde0adc0ef8369101e1a6c2bf85810b0a2b3c564892f126629ec2e085bf0c361f3442e885b03c22c6c9d78afd0f6e46345bd8b790b220b8419784ab224a2ab406180d30a1206bc5a74ba783be16ec5c9c3690afe2b244f295690f992e461a482d316ee0dfc0ef4b89901e284a5bbc1df06fa2bd62c08acf0d6e28f42fa87070b0a15fc0f086990aee0adc56489e516361aa43998af515a656d45c591bb0db620345c484bb0e9e129c5564b378b02161458ec2270409077eae08b7703bd2c6e51e8baf1591077e3a3869b05d628f43a3858b0b02077c5c88fc31635077e3a38bb305f22cdc169874717661a342bf8585163a4a940ef8bcd00fe16945e38bf50dd12e3e3ac878303512dde5bb8a3d13ca0dac5c6d19b14f52e0eaea8ad496ef1d1c5c1481b8c6e197a407c58b0b02161412f8209101e0eac8fa8b92901f162c12f86070d36203c1b295ad0b021614104857f159243b45bb837729d1203e12f858b0b0247d48cd8369101e1604567858b0afe2b2412f858504122e3c2fe85f514321ccc56a87cd10ba423c73685bb0ce5203e2c08acf0afe2b242c287470d1a1a6c37285bb1cda206c40789e52aba46ecadd4b338dbe12ea577c07d00fe0d1a50cd5bd15a51d1e3a3858b143201f403f83470d3615fc2c2837d173d28663a38b8d25462864399929e94332e343a3857f0b064ffc1f04987ab622d823a3cad50e8e17f42fa898717e62e344c3841b2b7e162c9a087470d1a1a6c34985810e6a14048979081174e2bba4c3c74722462e342bf8987143216c24c3d5c10e6a261c2c593410e8e2ccc5f695c50b164d043a394fb171a17f4302869b0afe17d42c18673045e572403e834714320f9422e85751f8e56c2ae4c03d106615d4ad855c597fa16945cd55b196a216945b74bed8ade2fb24c3cb8d0b164d043a3857f0b02160c035804f130e0f845d395910e692e9e5d38c14ab5712ec9a254fb845616142bf81dca91710342098be0a68316042c29298971b2e3434c86df097a4d04aec54898c0a17d422b4b8d8e8e17d45c685fd0cdd2fce36f866e974f2e9c2d28bf2a6831ccc5c6c5850afe2dc45c64c09ab6a2b4a5c6cb8d26822b4c3a386df2b6a2f9c60484ad15594d0634c86df09712e363a3857f182a2fa4ad88b8ca53f572456951f5a1da284a8cdc607233543b6a7d8a5e965b17f42fa82a70ce91d1e3a386dd0dc216042c58585046608142fe8607165a0a2c14980dd21da3f1494f50ed8c0e4e3a870c13b002a4d02606c18f1f892cb659687470dba1b84302929f181a04fc84a8b5f20c52cb63a386dd0dc216042c58585046608142fe86050c0e56ac94f8fc523ea418a531ca7b0706297a3a3c7470dc2286634c84ba8e8f160c2bf931d0dba1b842c0858b0b0a08cc1028ba714c61d1c5968a1894c71b8436e85830afe4c742c58b2d14c51d1e2c094fa8e2b1e9412d458b8e8e162c39995d30e8e162c39985fd0bea1c5433a483ba376522c92747158b1617742dd857f15921d1c4f2861f126224d439985f50e120da4346883b147a43b4aca900b0e292d0e57b844d17b920ee2fa94888e8f20ec1b48ad50afe2b2430d8931126a2d0c87087470b1617f42fa833d0682565436e8a3d0cea43b614a82a713ca284c0e491bb047243b241dcad50afe2b2487092bd067a20ec51e4b43a1c21d1c2bf8ac913ca57745a195c4abbb0cf48704c0d8bfa17d433986dd0ce92cb66068b2ca1c3438434d82ed147a2b542bf8ac90e8e2794aedd1bb0fca216c7cb55d5947a0dc44f255b981c20552ad7c4030e954aee03b807b035d4a6e0a086e6a1c3162c2fe85f521c256b433950e18afe1614aae4715a1fa) (ReplayFast.packedGroup 6 0x181434c857f0b6211d42b584ba8f930494a7947ab8a1e1324855479b8272570a3a3c5fd0c0a11ca395c6990afe160c1f283e1083612ea2bbcc152b6630022b4cfa910790a8617b930084eb433c04c420d8c0a17f423a41eb882e2fd202dc05b163d03362d28a74818f04a417c858b066a1e6c3e4405b818e016c5da821b042e2e22063c05b176a04bc0638b3901d2083407b80cd03d5083602d8bb50afe161416982db03c22e020f5c0e900862f7402d8bb5025e00cc2c085830ec61da43b7900307fe2eb42018bdb07fa130c08582f305f22cdc5cb40c7818e1da402d8bb5025e15fc2c281eb17022d1c07580f705a607820f5c0c70ed2016c5da825d168d031e06680c6832b088c13a9036818f00cc5ee80c700b62ed40979003008a2e5c002805b176a15fc0ca8fff17020b6c45d41958d36160416982ed244a0bcc7e140c787fe103c20188cf17c102a6127809d810e033c04c405b80b62d745ee857517c21b7c5f44063889a027202dc0631752016c06687530c0a1a642fa80a915ee571c25f95d68153025c0548b43013902a62bf8585049e2dc2031c19503d62c141178063172e033402280c7006615fc2c2939301c22e0410682a105522d1c12f808902a62d7409681630e921d7405442a18b0a15fc9c98b8103d608bc031805b0eca17f4303869b178a0bbc16e8b4701d603dc096812516ba2ce440e8831052507c6075874683d7206c0cacaf700b603343a98b4716864c2a066cbdd01960344582881b15ed018e0638bdd044a40dc03180d701962ea413a8b0480c7018c9a0830f16720494112903706122f445bd82f3006617f430390030eea2e0c9588b8d051e057c0b5930316b9018e112903704be4d041848bd1061e2ce403187750ebe03345d48275160a060405740cda68208540f84063a6820c245e8830f1672089481b82f30bfa181c5c192b117520a3c0c2816b042a08745f28b5d17022f9c06d846900762f6c7f0920717c1016e01985fd0c0e1dc402d9341044a0c3c1848b8305e62dec81b8b39018e2f445d492b1051e04940c28be508d22f745ed80d7240e1d145f0821d1721016e0198b97008a016c0318b39024a2e2c063874517ba034457b869b0afe161406b80d517522d74117939302a604fc7e440c78aee2f72031c05b0eb604ec0668bd10ad20a845d4872b00c62bdc0f58b05032a09dc06080230231018e3ad80cd17a215a41508ba9018e0ffc039872b045e04ec02d834700962e5c0228797006615fc2c29393170206cc106939103da56545f385a517b6105c03141eb8eb603345e8856905422ea406383ff0276016c5cb8045006603149b7815f023e140c5f0813103d5031e395822f0276012c870808102be062c0ca803916ba2c1457b80c726dd1cae06e80e1160a02b457b42a18bfa181c14a872b051a02dc57a8b97041e15a402287ab00662bec5ae812d05421d1257dc13b019a2f4430385fd052a1cac1468195035d2bd606b8bdc8e5703345e8872b0186033c06980c915ee2d74582808b03160302150c2950276012c2bf858107fe2bd45f3823322861b740408657007600e457d82a08e572e5c0668bd10276016c01985fd16f22f9c57a8b7d025a04c45ae8be103161b7c08f83b109b640c22b4c0cd17a204ec02d8b97008a00cc12f85691752083c1318b05032a046401180c10186036c5ae8bdd025a1d142bbc40f175a1b845f0456984be03345e8805b0eb615a42bb872317d115de1178b9700661a342fe872520e21b7458a86df05622f9c5f080c302622df22b4c25f0762057c5bb819516ba2c145a380c710c1033602d8b97019a15dc1308b051752037412f93de819b2e5c3d580cd1752083c5ee80d717d20a8c32d86dd17cd07be0c481ae819b03345f441eb97161d12066c22f0276016c5cb804500661b7458a8be7068e1b7c109806397c204c43a28bdd0d3615fc2c280d501a22d7457b93931f8d016e5cb879705e60334185805b16f22f9c10981ef0b4a2f6c03181eb036607c695e8b8080c72f4434685fd0e56018c09d86070d36099c130839307162c145d4822f01ba406c4ce88e703124ccc2b441ef97a207c40f7826103662e2202dc30b17a20bcc3cb86990d361a4c2c18b1900b604b40988b5d17c24c940c6879d17b6008c5968b918dc22f9a596d3290b4a2c140f880db24352c661858bd105e61e5c019857f0b0a2e2c58c8be7165a06cc5b8cb7117012cb691881ef160a16942348bda96332c641858bd102760bcc022879704664af45c081b3246207ac582825f032e030404592f115ee0ffc59687449717084c5bc8be696332c64106820f17132e04ad68ba89633030c022874515ea2f9c3708be1081e2f72066c2f3172e01143b880330d1a1a6c59c832b024a03a4958810b09862e245d4820f17162f945c68b1902be03340d78b0502d22d725c6c12501d2042c261868d0d361a4c2c0807d028644bc5f0920717b52c66346869b0d26160403c80c3225e2c643a240cd82be06bc5ae80d30e8a2f7423480cc9717130c2c08583098a13245f0952717b52e261178b8917922c125c4c15f02d22d6c5ae4b83845e16042c2820523ca40dc187827505e62f4459c8b0503024ac25bec04504261d125bdc04500862e5c1878b3896f31b745f44b77831606245e8857716092cb60688bdc963702bc90b875c9633))))) (q (q (q (ReplayFast.packedGroup 6 0x21de2bc803d0d421f342938369097e121c34e8493108651cc15b88c6803325ac01e92c310ee236c00c48778a7e150c59894f710ed236e4b586b3212e41cc35e8039007a01c447389210ba2538c47c8533125218a4399927f21e121ee13a896b11b61acc01e92c310aa3e0400c88e3124218e438990ad166100664b5806f00da006403880731f7e0ff443d85371662547429f854310ed21ee4b586b3212e46e438b908310f60e044798241271d238e46d888700de00f442a8fb312d600e401d80710d7a1744a7188e309f61ba425e869d09260d1c7e4836906ee4e34475852511e1238e01c803d29c6238c01e92c316c242b44b14b618a4a24e2471c6492b120fa44b586b310b61fe459c853f0996123448648db807a4b0c42a8f8112d600e446d8b6111c6538c46c8525215a23725b0c63922022d7659c88dc96b33e5c45c4b578d663eea5aac631007200f47ca4b5184e60c9a5a7d0831231116e01c803d0c62116a5a6c57921791e36246878d20ed2d26293890c968f05f40ba8d76968b327c0bc8c7696871a7425f4b3b8d1e12fa59cc03d215925e66e691d51ad925ae498896b12db01bc036910c92d71aeca26496188fa3a3a4a7c3791f5d2406a67891490f3237ca6788e484eb01cc037807100da2402042c085018a09d49b7401d8a6e4fb400e8081007a21e44a7896d12c24b0c9bd853727da25ac29c897892db0074040887912da4dec598c9070a8a2432596c57910561e7c88f494f929e25b643c85371f61253e00e808110f225b45968b390742006429b93ed1662253c4a08545127a547405f83fd241207fc2dd938f0512439411b8241052a22f44458b3711d52cc6598887896732cc449c4b37a3760dac8754b318a6e4f4a596c01d01022cb443c496d90f20074040896d165b14dc83185f9287925b643c83a1003a020400c853727da2cb41fe8b31166e195405f805d051e0a5459c854512da25c4889863d202625ca59cc52912c52cde29b801d010221e4596801907fa5472598c01907fa14dc294951d12f12cb61d085370c9e3de40ff953b20c521e600e808110f221ba58fc6cd057e501a43cc01d10f202024bdc039007a118243cc5430a6e4fb4498401d8a6e4fb4024804f10f23ed421c8b1f12f60e8429e801c96430134025869d0d1e0caa58fc04d00921834300829290f3013c02680490a6e19547da843900ba0a4c1d085430a7621e258cc41520692c1e03f83f104052bfe16793ae930f284c423c38d13fd206e0528154901f188caa5472b82c2049c5a246b7859603d2303c6b723fd06cea2284f2832b1acc15d835480b7203c0d9872b025a065402d89872b7e129420d8aff17ea4aac40d8047108e4b943e287690ae62eac6008607176e086c583833695ff2bfc0d9872b025a15cc59d81a902c2206a303c1b30e5604b401986dd17fa181c58b4b0785a615fc2c282db03c22e1257fc785108f016c4c395bf094a1cac0d9876525ca206e0d985731691181e0ca898700b617f430385810b0a082c5b58b19040a4ff4101480f832a06cc06a80d317551cae40781b2832b016c39586050bea11740d98195101f15cc5904195836615cc0d9805b032a211c09685850afe4e4c4c395bf094a106c5c28b071692159c0208bf9180215ac40792ab17fa08642038b10832b06cc09680e100b6261cadf84a5083600f434c869b0092022c0ca902b01ce03d409e8bf501022bfc955820b0462206c3a58403080e2ff240dc1b3025a016c4c395bf094a012401e808b2056039c07c876b0f9654042c2857f2726035440d8b8505b62eda58bc4072005206e07089870366015c06a8847176e022c0ca83310ace2e6c17a8bf917a615ac13b881a962b3ea49584b1181d61d2a582c23316992bfe02380451731261e95381b2908f035495b481b8bfa1814060819b833611ba0d9c05b0366206c4c380db007a1a6442384bb268a569c58881ae930f036c0a08987035d2bd6045815a930f012401e86070b0a160c5888b15221e00ba467c2090469206e40d805a908f1a6403e81412b55203e2bf8581101d06ce02d8b05119e2bfc2bf858303664c7434c87eb8db612ea0d9c155162e06cc097813116ae1b7c5b341b38092160c2c2803d011600bc0738b1716c62dbc3f58b4f0d321a6c2bf8af501ae2d540ca8b5103662c7c12f8b2d108e2cc407b87630f2a48744c38b6096632c5c5a782d305ba33345ac93910e660dfa596c6990d3603d258fc0490b06161401e808b005e036434c869b018203d42fe86050b02065c089941495eb2dbc3f58b4f04322d8c2088af50092160c2c2803d011600bc0738b17163e56fc252874a963f15bc5b34af58d3215fc023804316c22cc44c3c41515ea16c23f5cb6f009218142fa94fb16ae087c58b95ad0e5600cc097845d01b22c7c5b395bf08362d8c5aa80d7256a2dbc208803d0b0214042848fe501022d841108047130e1faa58fc68d09f61ba258cc049007a18142bf85f50b06106c0a183e12b9a1172582c8cf160a2dca588c5850b0601240458b18960b016c5888b04963300bc58ac6990d36062407a4b118e560504adf85fd0c0a17d42c0845d0a02037c7f28473262a11ba582c05b22462c1423b8b10960b1a343734afb85f2437a57bc12521712bd65fa84ba919f016c053881b8bfa181440d847290631d5c04c481b8bfa) (ReplayFast.packedGroup 6 0x410c895811309f1043610882f9066a1ddc08645e38d7e565a223c61904720a5c12b437986d608ec15c81c90d52187c42e885b10aa2bf43d187b71f663e2c12b95472b960b841a9840d0617086c0978b1085ff0c2ca8142ad825604220e5c243017a0252038c0130102428411886e480c3193c9a793c925be4f0a01ec6270bae167201cc0130096434a00cc01305d6490c34e907e802f00dc225840900c1004e01e82ad00260de400c801700e2439410084470bc624c445388d30d760aec1c18039065a0bfc48c93f50c961b7401dc8c10e4d00e62238019114e004c87288d3007200f401d82f106d2072c87a45e38026439401c82ad06f2006449889210f7e41c42f183a90aae2232223c2ad11cd00f615688e7007600f422385a11229111e443803906de004c87282ad007600f448a859f0c4e173c45e8920855b4444009406f852e441a009c379002624c2036c6bb20a1004e0378921007222e415688190d7618541c08651003201b400991b111ce49d40608527121a154c27642ad8d7600e4a388b4883bf05bc0c08d6680df01bc45c4039807224a2037c0391252178c1bc806f103224c40388019002e08043a186ef007a166c39886bb21e216ec48a8919110e077c2bc81c90c7e08e42234073a49e07247d9885e80df00e4037806d10de1cc4a2e884b06fe06bc87f403980e60064036807129da0ab4453888712420a5c4628073007200ec129ced11892094c73f48c58e5a21ba039c37d00e522f600c88a7110e0a5c45e48c19ffa0ea245ec019114e246447388d3047a439a1d2c24f1d0d01ce1bd886f0d761cb4039896d074a226639385f30e0d224e35491a480e721bc35d872d299e0064038807321e2224c1d487bf2691224e437872d2a2d21be1bc8930900f0c1434f82e321e50de637888190c820de4449892110de0e3c46990e5110e08e414b880690df20641bc88931242006403680710562190438786f1007200ec4438239052e201c4a790e511ce234c1d5949d210a39d2403d4cf122a248400c806d00e20ac401d88b9039239fc4038fa111f211f473c480786d21c1444c4715889a3b5a1bcc71512520de41b494ec86f31ccc44388190c82201c45c94ed06f2239ca4e886e900f533c48a888700760724745880706f6239a403c6291032221c11c86410716493c44e87d30d5e1ea44038918913b0ae46844899a99e006401c803b007a436445c89150c3e07245968c351cee108422290fa912f15c468d489586f653b2449c715125121ee16d8d208f9f0db443d471592f623e438a87ce90f70e2c43d486fa1ca234a38ac533007a25ec25f84930a4e24f22f8c6b110dd110e221844f0e2a17c2223c3710c42203440b882b0f4a111c12d48918d6214fc33c488d8a5a2432445c6432b1121ee11e957890f30dbc605486f8a7e1c4a40cc019114d178e40c88f888b70adc5a6401d9f663e042a1838d0331006600e90e5003225ac44388d310f2116c49488930d66178a22dc887003a00640368039007a01c4a67891510de4ffc47c845b0792094c1268c5718861ccc159486f803a4394469894f11ce0aec4b58387003221e4443949d0bce18e4483886f211a248243cc6a70d462454a67892890df25ac31e8639003a53744c142758c72197a00ec019007600f445c801d122a533c2d0862f125214d447c401d910e072400e892904ea116e00c803b007a23e41e48e910e662584490401d910e07242c38579003225ac037806d00e201cc1b887cd10ba216c42a8afd0f6e3e040ef8f8b0b76116c469801d24122d3a22dc6ab0de21acc15b874f09560b8213ac01916aa148c4864019803209d422d8929007a2234856803d258621bc43d861510f2439444587030d4a149c463488d90de00f496190e510f21f34445c369226a433243cc07100de01b4039801d12d621547c09083112e21e4a89889090f3442c490486f807a4b0c038806f00da01cc00e896b007221bc445908312ce1ac4a8987131306538c4a1852d167221e2445d0e510c61cfc5ac486f8c464394038806f00da01cc00e896b22164d3c90485bb10de219c431873f1f2e232c46486390d424eac3e6486f90de576c4659513118921be4bf951312c9116e13a801921ca01c4037806d00e600744b588c112ba22347cb885d10aa2bf47c0908312ae4d3c904951112a509d600c886f04ea15e4872807100de01b4039801d12d600f49618b3908b6222c49c88bd127a1aa444a90832a2a250c8858946912b12344b586b121ca22f4378886521760ae4a2388ea91172ce401e92c3111614944b1488b92d61ac430e8b3900e201bc0368073003a149443c871310ce2044a8d897308fa19742dd85bd241225c243cc96b0c7218f44b9910b12e121bea67806f00da01c403989531672116c4b785251281006600c827510f2240443748798076237c43c8f9911b214b45ae486f84ea00644378915007a166c490486f90de2274445891490df195c4b586b300da01c41598929112a4094ab2839111ce4064437489592d6218c7c7873f2ace3e5c45c8893a222239a445c03b1f32222c2968b39112521ee01e88950b3622623e4c0430f9121de35e85d10dc5006643d803d04ea006425f849311ba149446c845b0a4e239200cc96b0d661bc400c886310ee236c22d8b39121a149447c48db807a25d4292897b1295)) (q (ReplayFast.packedGroup 6 0x3e043f989270a4e14c4485907911fd1fce318951b0e0e247c3969515125d1fb629985250a5e249c48588ff2a36124c48f8b6b101a3e04a8a94db125d185e5b989270c5a185c497872d0e0d185e3168031006a18f43f988ff2a364d348a7891f06d2545443387ed0f4620445bc88f708fa185c8db85ef04b622125bcd0b507ba2dde36d84c08fe714fc27e84890fe600dc01984b50d564d341be88b696e7149c485843916e614cc83088f696e714c447f4b63806a00dc30d8b6296e31aec37347f3a4d21fca5b5c61316d52dbe2a58105208a2dba404d4b126d11ece40487b296df152c7de4b6b806a00dc2de858e8b2300d401b86a90b212d9e1708eb504b52d8e3508590801300b40dd845307c1000600480010196461a3bbc17702520bdc47a87771fa92d8631687070dba45125aec0ef02ee052a5acc2f923b90bfe09d818b05fd2d56865809c8027004caca4b4f802650b25a4c01327112ce60099332966f004c7d34b318026477a596c0132a192c8600994e09623004c8cc49858026528a4c1c013295126060098b7e92ff004ca01497d80264e8a4bdc013292d1a26009868892eb004ca434973802650324b8c01328b125be009943092db004ca08496b80264efa4b4c0131f39259e00993a692cb004c9ac496380264d824b0c013268d2576009916a8a43004c290495b80262e824acc0132391255e009912a92ab004c83f4953802644b24a8c0132251253e009900a9297004c85b4833802620ca4a4c0132135251e0098f7c928b004c81949438026410a4a0c013205d24f600990529277004c81549398026413a498c0131fb124a60098fcc805f004c01740818026020238ac929089e1c52494cc450892310a490c52d15212476629824f1d15246634c94af00b5245637c947a908715e435482b71085243634c868f0d2a526a483d0152ac12406832818102de35ea47ac129020d23be2a09184911f1afca7f48218de64582395c0ef0e55031e10880c6900b0b0441046ef8dde20121aac6b106a9182e305888e8c7f156c31f48ed8dfa45c2423c393108d23a611d8b3691bf0dacad448d78d4a572a466c0db1819230e2c29584917f10bc95445478a8e41da45ad25915b10036092800c916703ac959440188024c7a0e5c43b039522b62aa951c9147126ca5048a1818a4dba44fc54f2b250d3e37a834e913708fc9db488f8bf64532441c64726ad21d6261920c90274d147ee40f78d52204a00bc013083e08c485b400d81d203da003c44b000e1d5404d8003001a005a427c84f135d20be4178e4d1cd2061c650484f933a0dbc4c5482f905e3d0c0b78cd4905f05cc0b88cc68bcb1cfc7c782b9247617941a6467d80264f5cacf926d2ab6414a33dc01324ed13d66be886684b318c47ef40218092013c238853711ca24d427a8561087211cc9b486030c8e1934439802111662b2c1c9884f10c63e3c12c898929924e5447a88cd249e226a12cc5330a62252483c895a8043013c024847109ea15840109079009e012423884f50ac210e4010893526d211cc301863510e6096433d85372106219c431873f0cfa21943fc88110f521abc46b8969116a257c44f83931f6e186414b8875105d0086024804f11ca24d423884f50ac210e423986030c6a21cc12c867b0a6e420c43388630e7e19f440886af0af60084035888307be223c23e86170cba14bc2dd85bd12be45144aa488f9276253449b94c9272a1224476914b117d220e024804f08e213d4407c5610e0310e4983467d8a621854299870306d223f43579079111e203c42c88ee8cf7013c024847109ea158421c84730c9a247212cc93509ea013c02484710ac210e4239864d0c064da4472867b0cfa09644588701130a1c341b48d09299229d2380c5310d4214cc4ac897d11be251212cc04f009211c429b893509ea1584439843908e6180c9b488e504b21c042988533260e24da380c67b20e6218c7c78701116a53249ca88a31142523c44147018cf619f4380870d29920da468488e88e032534297930712bd096633d804f009211c429b893520e6219c40887a309ea1584439843908e618d4301936911ca117404b88d70e0222d444f861904720a5c12c865f038e16ec2de859d13011c0629886150d4a4c1c45688c3111e0e4c8a0823911de1c0460548d7809e012423884f50ac210e449a84730c6a4da47d0836928ca0ebc28f8b2111d22224a4e88d691f30da434048f386f64d3243ac5a50cbd13d67cd887511e2124427a48f191e2149c291895e91e32544298897690eb012402788e50e1a0da47cd893506f623ac43a8523122121d64a888750d0223ba475c4910a0212ea473c06500360292472c5f30bf211ca471c16f030235ca46fc43320c113d6027804b0a021afc27a48dda29e1b6c8a248db809e012c24c936291b315bc72d48d380b60f14a4448cb84f64d4a464d075227208c4315842f28aa115c07083c500b641ac15448c788da119c30748c581b63f12275c13b259247dc08c811f09d61fa2460c013200241a23f3c2bf0fcd22f631592829173094404e47e78d9a49f21f5c75f0fce02ac00683ea914f03a496643cd876610041e6488d831a3fda186c3b309660c32443c33f16d121bea42856090bf1b04374484b89221afc5f54819817e19541cd91468c7f004c32a86c907f616e4a65956d03f6) (ReplayFast.packedGroup 6 0x3b2a627c2d905ba3a02486c4e712191db607f876d079930be09e8b38984f087ca124373a81e0d2c3b587d906e5306e7638f070cb63c3a5b7c6b116dd2d7e6ac8dcd02d232325a3cb4702f605940bb8c76968f25e40b1816118f9245e1318916968b2d7c5a38b4496bf32246a981831ba5272e093812519f526367e2929b035d2476a908098815305d465a8ca50152306a392cdb31b3633846d78c2b1aba04bc22792ce88972634226844918ad0e9639686bb0dee0e9409f872f0e0e453c38585f30bea17e42fd863102a61c94393891d16be13ac46681af012a534c03c807700ca030c97681e3068e1a7c1798849061222d40e28957127a2fd422589d52b32256c6248cbb1bce4b746cc444b889626367a6844f18bd112e1e484490895247639281930e4d112e6648df91a7636c409882908793318c2258f50874b0e9439686bb0dce0504383914f0be618c458c87250e4e064c0d780db11c90e9639686bb11321cb435d86e702821c1c8a7870b0be618c4392819310d206bc0a9837d00ee078c1d28f4d18be3a746a395991e160b6c22789ca874b1cb48a787070d761b9c0a085f30e4a064c0d780770e160df40f180db01861bdc37285f5246e054c4348631123a0f241d28c3b185e093c6878d87131a309a617c72d074a30ec6908edb189e04bc6174c4f8e5a0e943838631131a093c16d8715145926362598e90874b0e9476543c993ba26341e48ecb1d0e3c0c6cf82150966309a1e4c3c91877085c10d8e7e931b31cc67c8ce9089a05d44c643c9863204bc61d8c4f0792332496e8df8879310241e48f8c989f12cc6d84c3b984e36c4617c409000d309e3e491fb08121da46648757267524766178c271892313c62b821b081212cc3e4425384a630ec48e4e158ca21564aa24e0d8d4e4ed26edc3d1005d167e1ea859e9a531a4437285d90bb60202684c941078600ba66ac36f0476188ca19834c900305244008fb322fa3e0a421c84310c53336398952c905329e44148a5c832b05240ca4879847621e2653c23b06de499a621d091209130360dd81da9817008c08880c087db4cbc3b083ec840b04f4112830f16720814804937d0b652e960198ba49813165c9af92e2980b165c7f64bfd8fd249e25fcc4c701d213fa5fac1410a152d1e0b18b4697e7322c6e481691aa91ad62bc82b90dea1ad49ea8b7297db1954a844beb8caa53c25e8c02517a12fa60e0820495173e449c64a87950e14e45454be781ba02025f2cbe51846033c68c4be581a2035c60f4be19b0e329c70a8ddb1d2a2d4c74f4bdd8b2e49723ebc6af0fad2f6e025804d06412f4e0e1824917a3008c1684bcd83920f247474bc98c9a2e6a5e3c543178b0e349278f912a712ede026822701012ed615b8606976740a48124baf837a0782039c2b906d601ca5d6c19111c92eae35f950a95cb379c701865b1c1926eeabd9514937326e42a185410a7a2b924dcc9b9137e14e44dd49b98a7e14ec4dc4ba9830a358a5d3ccd31142317a5d0c5bd10752e6e35e85cf29d52e6603f807b0a152e5e43289128b97162420685ca91a7234ca304b918d4a0db4a9a4b8d8a8654e25c5ce891dea0b6c6944b89a4163fb48714b85887a10fc0174b83a3c236b25c0c33d0dc92dfe1bd922696fb155c90a4b4f887a2d3a5bdc69f09720f1402d4b7980ea0d1a5b9c5bd23752dae35582b90bcd2d8e116823305d92cc615380b711ca19d233ec3970cf92c6e15c8b4c90a707fc4294a85a96e12ea524c2e703b5289620e8a1f877a0f8a50ec0e92565285e01880cf20052856068930a810b05ec04245e586da17924fdc72d2149264eaa689f7070e27fa4c1c0ef02ea05324adca9b052e281248fc57f0d3d245e1078b1a90d3064c84a48538c9a4e141fb80bf07420a4c121823f12fe00bc088940a8fab0e2c8eb42e984520ba22f1c6b30d7e140488a84910bc60cb42dd830102022e52341c53b10d21c5c29d88690e3214ec43495390a4e260c3598a5b0a761a0c43489132a72149c4c18acb0d62417455946838a7621a448995390a4e260c56586bd0c6a506432085eb0d621acc34185810faa289450e89fb0dee20541fd855b2ade264c429891f23c6245c9358a17093a14a44ad86311429260e50f951b10d214ec4c14a1faa3614ec43489131599260e38b8719104a1ac44c14a038d7a222c2e883e90dc613ec26549838c8217448468a1e923f247c501492f83ea43c248fca4920ba2a1248bc245048e1bf450e89fb12ae46fa489c63d2ae113be58c8ad9288213ba482d0ef255e515247fc2212825221604780a4902b1b2c32694192b4207f440a8957087645a240ac6cb0c9a506459845ad8b5a3f0a3f9c42f252203747f284728fdf0a5c9e547ed8de653ba32ec5710ade394a31bc0a11305185e17c872a88a3245c30b8451120917be39890a488a3245c22889270a4e17ba228d51b123e1144489914f0e5a24bc31b908310ce204432e85bb0fda186444247eda84211f447b8f9b16f2242c29188fe8cbb3e6c48585230a4a23fc85a88f68c6f14ec2f7cf9b12151146a8d891f006200d401b861316d6205440b87ef0f4a18dc383870b0c620da444288f704b611f42f784508c6f546c48f8b6b0fca20e44068f810b7a184c31b872d0cba24bc2b290828c2f185c48987ed16c62dac493951b123d1fb63f688f7101a))) (q (q (ReplayFast.packedGroup 6 0x3392144c15f05120a7c67c81651a6d0a7e48c87350d761ba428488eb0df24be2144ccd702ca337a08cc1a702ad02162b38d42801f003c08c80851c7109468cb87868233086c16984a51402003c68185731a8902162b98f0881071ba428485010239003e16984a5001e0214693808302a631346f580cf01d603f43b487572616113478440839a4e013425282eb05e23bdc348869d057e401c1108fc3023209942d98d9d189a0944067891d01060fdc4b1408585a61294042828905e60afc17581530252086c39e8331184a33dc3e280cf010e1d4c04d844d1a890a26252808529f2003c18e837d02a60b4c144831f0252086c612829f19ed162e391873487e703bc7f1429f81de021c06780310086013414f8297049e34341109247050631c40ba88a10eba1d6c3a487530ef60ffc04d8983169214b44d7429f810e033c14f825f0752057c0c987db1a990a26144831fa3f61dac3e5812904360cda18ec00f009a0bac178869d0442056c132ca8504c90a2669a8cf704c303bc3bb40858436003c16984a5010a0bcc15f82eb02a61cf448c8b2b19ce30943f3831f17fa057c0c48c712afe3512042c21b29f209840424263985a02746b04261894a09841314265a3b212ea131cb291656339c09c818b1385021610d800f14360212130c12f05a627f2042c04d052a2cac6738d35027207bc63882650232054c6128cf7010a093c68682211f86491c1728fed16264a047d683db1692047a08cc139009a490c1788119023a08847e19247035a49841f98080801f098c18e8263001e3abc2528d2723f61d8c3ac82d305123bf42c58f1329f20eb43918f0f1bd64854130458b831e37ac9198cbe801f1294131800f23f61dac3e58129052a318c169833684c305e428789a6801f162c68a8263052a318c1698261001e34d22c5c263063b040415f810b8d820c9a007c2f902520b4c19887c30f2a1dbca7c800f063a3544391810b1a990c760778cf6821704a4085854111e9003e17c8129075a0eac0af825f020e003c2c5426185f204a4130833085130bf48ee81771bd509863e1879504c2162c007877719ed098ea7c88e11a4e339c13188e119ce2cac59482bf063a2da2131c1391a2a2cac594829503de31c413182891a6a062c08f81190d8a0eb2144c38105ea0a244fb48e191c253e414a82d3094a291c6ce8eaf13f209841c081ef197e0a2406489ff070a37ac07592c1149747f407e41ef8272036c0f74a139326284a523c29518c6286e16984a5140304bc4fed1f901fd1b1636282c524f9238614a8c6329f20b4c25288e10e7a27e65de8bbf1dfa367409c818b063a270e1d6811f02321b143f4431d83161f9c18e8bfc91c30a5463182d3094a0e0439e8d9d1d5e098447089c30d8e0afc19149c382722efc5de89f705120624a8149bf8eaa1d9c07e48e18cae04e41c088e106fa490c475920b0239238639a8f128e7b04bc91180fe8bff340c3e48d788b57010c01987c90e7a12943b7850b098620f2195c83d23b647ea0d9c1b30656159c2b28b6487df011c3c4432b83662db42b98bfa83671a5430485ff0b5606cc19584b9082a11ba195c32b07de06cc47085ab0df21a5430485ff0bee1bdc39a86730ba211bc7f284bc91c31be434586090bfe1bdc39a866d0dd220cc0248474836716ac1f781410a0e06cc84a84f2836706cc1f786970d1617fc36d86df18222eec4df89c300960134027941916822e8c1938bf10b4a0be447049c3929613ca4dfc15f0c1217fc4df818908e926fe1f786df03662d044e18bd7137e03a459349c38df21a5c34586fd0dee1cd42798223054a0c9c1d549bf8dbe2eec36d82a1182106ce2b281b28b5706cc2b2832b036616ac2c4856f180d16ae37d86090bee1bdc990458982824c4a27bc095005d13ce37c85ff0bee1bdc39a86db0ce50fbe27b81b2865706cc30485ff08ea13cc69d818f065615945eb432b836618248b485ff08de0fa41f7847509e634ec8318189031e1a5c19585890df216ac5438a5e8b571be437e8a7a8b131bec37b856517ae2d042c4838b070e27e429389fc8b131bec37e86f714ea16ac17e8a470a4e292a279c6950d1604e40a084f289ef159460941b38c1217fc5fd8a01036614fc29d858909ee04e408b8d9e8b132fec37d86f90c1217fc37e89b91506418c23a8a1b031e303a27bca010d2a1a2c30485ff09f213cc23a841702821a5c06d81af0657063c06d9017126213da0d9c32b17aa2fec37d86f90c1217fc23a818f01b626e43cd86950d1606ca195ca010df21a5c34586090bfe17dc1c0846f08ea036c4df906303120c94195813f044a24c459c8929160e10541f78bf717fe06e45ef8fad23da2e1c2c48ae8937f2fec52686fb0df21bdc4e18527137d29360bf8b4a9403361c6878189031e2f545fd86fb0df2182437b9063140229345438a690a4e299a543c6f90706284a526cbfb14022cf437d86f90d2a1bf45268a8705fa0bdca538b9d22fe2ee2500c6fb0dfa14ec4fc8a47071e28024fcc387071627e26c3cbfb0df61be434a868b0c1217fc4dc8d8709e605046cfd30308e9361e09c8d3ba606343e30485ff08e9332620493108ec31be437d856088034e6c3b08400994b1d6497d4c778ade3dba631cc6318ee08741078eae98ef318c75182131d91318e108821f04363aa262bceb1041e) (ReplayFast.packedGroup 6 0x1e4c3f1800b00723db406b8dc7040a08ac59c8f6308060c343e48f55041e106c04e42059e6a35441778ea103a31a741268bcb150a02764988ec08073002c16984a50006354414a8ae501d603f43b487e30f2607c406f8153001e04fc025809d0072074411591d9185e106c7b1830d1ea9074679a8d5105de4e1c75081b5858609345e582051d8100e61ff8403081200e44988f631eaa08ac19c84df25d24e1c9be409d80063db2005c0031eda15bc7b8400384c602740f8800f05a612940ad837d05ce2ccc24985c70dbe056c32c821d0cb6000c1ba81b50826170c62c800b1d2d06d68fd87690f26049402183690f92285c14e8c33186e278c4ed81d1036a144437743758086087414a8be519e6308c6a08d0b0062104c095824f16a9000e10e8ce118563604067824f0005098e00786df03e2246432b800f0fce037c0a9809d043a196c09f82d3094a12ec26086950d3a0bbc11589fd06ea11ec2028033024a47ec3b484ff1e4e37f47ab83cf01920a741b98ccf04c63cda27fc0e9043a104c3e480c91f8a2fe427f8ccb098a06447ac440582a6037c25d869d05de08ac23d813f098227f42488d411a7a131c202447ba7fe4d34052802503b9101669e8735067a510c7e18ab10b4a34421bac00f03e204fc06f84c102a612ec34e82ef045627f434a8919043a196c169865719c235746d18db51b6600cc09884131612011c3b587650e8a1f64064829d06ea0dcc64186ff1b4e098e024818f25aa4ab41ed83d70c66221204ec8a7080a07c400782d3094a056c1738b330b8e1b7c06b89c30fb61da43ab826308f61f2410a829b1bb2027461c447b881e11ec6308a151c0d098e1318c2d049e36124e1c0d7184a339c6868d49089a010c10a824f0256103c7c645c7827e171a453c00f0dbe003c0f8840513f21f9c06f815301ae04fc16984a50976484c26087db0d3a1d8c177876f045627f450d8a47041e229c4e18ebe914f3f140af92b1114e0bcc75c90070b663f0a523c0e900861f2496b84031ebd286e2b78dbe93fb013c20a808093f315bc36f8d48880b003c16984a51c02351407580fd0ed21d5c2028c5d019e22e49508f2b049e0b9c74d440585a6351470081f1001e054c79587e71b72049420280c9053a0dcc66888cd1e75101600781f10fce36e40a980df027e1b7c6a284a50976484c2608f670d3a124417784050f92083c75d89c3926206e41ed8b9e880b0ffc202893125d23d6a3f3c6df027e12ec2e3c49709221f9a001cdb5000630aa0f8c5c7052a2b9473580d3001e0b4c4e1865b1a8e03ac0f887650f0a27e46dd816125e927e60698c0318024ef42b3815f09d63daa4e1cd511cd60a5457282d303e21d943c28c1501a64ef40af816102ce305c6e384eb1ee524762b98f6c91c32d1c648883182d23572362cce119e634e4021812702c21b12405c6f913d61c7c3f445c78b8e1b7c007465d84560bba2e3c1551062087432d800f094a12ec2608495092e124419e8345023a24742e38d731fde396407487c917f213fc0648e53098a32742348e5a8b8f196c0ab82e7068a24741a1821d05a604b447080ff0ed2202c3c9865d009e10547f280810b46028c04f8b19005e161c0d885c7039e104c74b491d99fe15c46a04831906239742b78e6291c300cc10e80d3025a2e4a32ec65d1ead20c62b985711ecd0c3e09d830e8fcf0cf408e430f861e04723eec0ff001a04c46e047db81fe00340988dbe8f8b0d0c0404787808232021dfc3bf097d1dde4ee829714191d6e20685aa8d8b00dc995458b826204946ba40ab971e02aa09ac127026a338a1f9ccf919d2352c69f8b5318e50c7e90986e28233007c04040998df24954993811c8033093c4ee400f8232003c32d82d3094a195c48c8f0b1772349414483f300320df40a98735189637a435d80cf01d6021c07e87690eae0264977824f1e020c7c7414019801e196c08c858b018603240678cbd1896012457a80190149162e08c800f0cb608741f9815b05d61a7425f82bf0d220bc492182890282349401982d3094a037c6f480eb11d6020c07e8d9b0ed204941e78f051672088497443f3801e196c08c8d251e160a5416984a50cae38dc89b812d01fe1d943c2815706fa1cd40d4815f053e366c2b3816b1df61c8c60d43cf808e2c5a1d3c5271415000e098841301fe2e943b4800310610cc632d829518be3cb445c8ae4863f12dca3a431d881a1f22144d2130dd10466252811905a6003c10e8a0084a319444424119801e196c14a86570232094414e831d1a8e0a245f2431d86fa278c293853313b641e44ea425182322464007865b094a195c18e837d02a6351c6118cf30e6a021c35d86e90a0e23ac128869d092a12dc1768d39081a113c97787550fba0f2c1e783b30b0e34f47f6933c84a31aec6798b2305a64954a3a869f1a160b14127808319c209441f987231a850c7608c800f0cb6195c6a3815b05130bac34e84bb02822a1425f82bf0d220bc492182d301be33cc0d7815f05121cd40418ce101de4c0412882f9074e491c6884289a7fe4d349c141198232003c32d8cfe84c30a0c923425199e609846984119801e087416984a5026627f4007821d01a604641be865b02660b4c32b828904a206a40b0816d02d633e4678858b19e90a26099865704a206a40af82891a8e1cd4391829f0ace)) (q (ReplayFast.packedGroup 6 0x2be89885272b39002601c833d00061b8425d834511d600242608477083a125434e92410dae08cc00594d3052a195c00788b525c6173c1778fc706ee02bc9ad8295018e278c55a89af14ba56642b78874818f14cc2938a94815f3f94057856108e102be7f281ad1f7e02763a08330801f130420e84bb092e0f742f0864f04c64b5490c828d03f6250404a893c801300e400180af0dae0cf4005800906ee00ec0aa800b015e000c01c828509221b841a286950d321304004865305ce0cf424b811d29a60b4c2528657013a22d40078b0d0b0e173c442808f1fca019449e81b117c208540e787930ed21f741f98d04801300e400186e109820a1434c869d0d2a0d1411986570012031c1878b04815f002ca69803900061b8414284c1083a0f1434e9241068a08cc2dd8657015e44c418786150102031c1b483370eee53d40da40c782ba0bbc0518c08815f002c01c80030dc20a14260834509221a6434e869524821b5c11982950cae002417380af01ca3f9432a84052a12031c58240e5883a1a7413193ef010224f405980e4815f1a5434e86990dc2130400482e704be0cf424b83450922047492094d305a6129404e88b5001e2c342c385cf1fca11c432a8be10ac22214047821502be0194061893d0362073c3c787930eb21da405787dd18e5027620e83dd08aa02748a14009883a0574177859722862e7c3278008850b00e400186e1097507b62018bf8836b14cc2c5409d8d3a4fbc14240398016534c00184a50cae06d420f809d0d2a1a743478699092a125c2488493096e0bb41758b630072054c0f6844b08c20dca0f6c29505a60a6c4c6806501b60c3432981ed051a093c8f5429b89fe2d2201cc1b50a12027434e800316c60bb420f800b29a616ec14d830f010200e40eb893d0b2b027c0aa429b813a1a7417681b50926002ca698003052a195c0aa859500ca027c06c829a8b2b14245b1841f010213fe496852712210a6e49e81bb03ae06e4146864f13e10a1634c868f0d2a193c131893d011e055204ec00b29a6000c2dd865705360da425f83c5013a44c430a83370eee491427f409d836a000c36a800b0536027425f81530cae0a144c6807700ca036c1e781cb12ca52944b143cf85da0f3c60485938bee182422e4285836a000c005809d0282107c0d68284866f1f343508b00850b2edc88a8285031e064c32a8b2108e211d42ea9506850b0a54a35409d836a53e4005800305a6129432b809d0daa0cdc1e782bf050a00ee328803a850b28641d589931dfe0a1469b458b92b6279a27fc53306e7256c4ea409d801602743298657000606d425282d329a60cdc1e7869b0daa107c25f8339001e05541b98b0d07720eec9b4409d894a0b4c005809d222a1c041864405816e039219cc33902a90f3e36a841f16c6481448f85e0813b02740aa4331a8d62c3c9b4409d897e246400181b5083e002ca6982d3094a195c28491150daa0cdc04e82c5057e04741988339001e1954442837300ee0ee41ea83bb06eb4cb48c74373910a023c032896286734914066806904c6178219bcb2f050a2f02198d49f033a0c7e0668b0c861f22ac14b8888861b15844dc8f11050a353a14dc1b50cae000c178822d083e0a6c175800305e208b416185cf03b90a6e3ff85e0850b086c50042638c9e5062126ce031cbe05846dd41b580164d4425d400b80061b7400186db0015031e3069120801f164c319400b801e0df400185bb049a0b9400580390b2e1302005c00f049a0b940da86f900061b3c5bd924106fa0da4a7c800b018d093e2ca81d703a200ba0f6c6530df201340dc8fed005e173c2ca8243050a3f0c1d1828e818f194c12f8491092a1a64243822d038e1be42dd829505a6129432b84c1078a10742cb8c091fda07742f0918f088206c40dd85a3051a0a2c917944d016e0e041d18611121a21fc09180c713ba3dfc2c789d313de27b44c7880d0a822002063c29b053a031c12780ff0ec61da43b587950eae1f2c0f683371bba285461e424f84c607b412742638f2e1e543a987c3066e30849858cee849f15bc68940c7818e03fc3b1876b0f2a1f2c0f683371d59031e6928ce1018e3442126d05f05d90816096858a83e331a4675816919ad07461219133051906d6007837d0cae1cd201cc6570071002e00186dd001503ce0648c9c819b0b1434e80a112a9002e001800f06fa246400587eb0d2a2ddc04ecb6305da16ec32b8597083a07742f080090c9e00e68988f7f0eed002e0058002801f000c175800b8d3a1faa001c29505a61294007800315ca002c01c865b1a8e317c07580cf01fa1da43ab833125420b9cacc403985a631946a880cf01d603f43b48757254222e41278ea105ce3cd2005c29500062b9400781f1027e0b4c252815301be002c32d821d1a8e3cb401980eb01fa1da43c980391b76049404e80cd04562ce47ae83cf01920a741b98cd3119a3cf2066cf2d1a8e0bbc0e88e9c813b000c18f403985a61294005865b0006351c14a8ae501d603f43b4879303e2054c7968c031232037c007804b0072027411582ff185e09948c58f3d1eba1a3c079834b1d8216dc066409d9e5a351c1779387036a3a7201ccc03123204fc25d921309821a7424b8491111a49e4187818925d211c2005c1f101be054c14a800315ca003c09f82d3094a354407580fd0ed2) (q (ReplayFast.packedGroup 6 0x3c00182d3094a01fc03480e50d3a033425f93830b0e07641788225045e2ccc5728d2101d603f43b48793049d08261be828500d2246439a86df09e60c7c34e82c5057e0b0c172895512c612fc11a859f07760ee431994430412194c8ab428580d22464155822903be1a5c34e82c512aa258c25f859f077618cc13d41d383be1a44038403b87e6327201cc15503a600e401d829b03be0a1400186570016077c04c815683a700e401d829b161a022c034847703a60d0c1764477927a12fc07a8dda863f077c03486df09e61b44176869f03a624f201dc03902ae0a1423b803b0006195c005809986fa01ec48c873509e623ac9938099023a202c34e90e30442221a01dc00308ee002c00184770072055c1be820b001e195c39a830d02a20b4c252841d063e1c8c01d458ba1be3b1417b8ed288ef00e403f828500f601dc03481df0d2211dc03844ff9bae32840ba8d7a88ef00e4111807700d2077c06680a5011a195c155800f045201fc34e84bf270616742f9829302ae0df439a8723296900e601c815488ab473c99d444b8d822e0220ece291c5e359c202c4110f910fce4718e44879f309c3ae43cd8266049c66e4375825a4b3a01cc6570006003c14280391046002a01cc82302ae0df436f873500720c7e18f809f8ae6159c77240398a12141c1a7891911d60dd4a2786f90da21c8c3908039079a0194051809f079e1a741728963097e167c1dd8b1908e50f3e18681510a0e142448c82d3094a0bb434f9203127a06e463183cf1ace3f9c4e585aa879f054401d43cd90e602021bac6f90a0e1424025932710160264040811d092a027c90590e3037200ba1a7c04901b2020219ccd190aca3472199c6f9023e046c40586c72001054658187f1196900ee0a8803b0ae632d218fce290aca38b20a8c12d02a206a2186cd190ae633ea14dc049063d0a16007800305a6195c25d9213092e1244374942706860d1408e815705ce05542609391050a0a6c019830d0086272c006876906623fbc64b8e2f1fb62c0c80143318ae25142186cd950ade364a14dc89719f50a1602480d9161a0f5c040424f849e39fa0efc229045e0bb2072c65d05d500ee0ef81691b1d00e65a38bf2801f000c32b80390dba08cc19e83450dae1b8426080e508ee548c47584bb092e0474260841d24820b4c2528cbb1dda34846cc87dd01d21d8c3ac876f0ef2003c6f3808902ea260c966814b0a1e3b841a48ef1009e2d2401d8560801f548c65d84bb092a1a74260825f001e4b8c7e38c491bce05d4450427d8d720d3a072c03900061b7437080e51dda073e2b88e3081cb195c01c939102a900e6475800305a6129401c80e50db6142436a81cf04fa0b1415f82e5023a0a1403b8227046226347558ecb1a4236640af8b58850b195ca918ecb1a4230ec500427d8072073c0a980e50daa142436d891900060b4c32b8b632a4612945d88ecb1a4231246f39203025e021c76d80ff089e4b3c3b48ee10eae566c59c41cf81ca142436d88eb00060b4c25281cf0416089c5b18231058a0afc7658e311a423aac08e813301fe36643b582f90665073e0e780e50db6000c16984a50cae09f425f869d05da3fb414282ab1d963484755821114010a160728509083e073c13e84bf0d3a0bb4aae801f010206ec7f686570bc2193c05b828d2702055213ec0e5083e073c32b85e10b46142436d803911d6246400182d3094a12dc14282c5057e0b0c172811d04fa08041558eab1d9638c46908e7f1b3208448ca813301fe1d943cb427d91d6195c001891901ca142425b8285058a0afc08e803905861a5c20f81cf0bc21b5436d837d29f20b4c3278263010209f414d9099067218cc0e68b1906e90a6e1d695b9214e3b5213ec5e10c9e057c14d83d107720eec319918f0c1e09b413e8ecb1a42366476a82f723b90a1636d923505da2ec49c083ce839f039436a86db11d6000c32b85cf0bb6073c1558587083e246416984a517623b2c690812f01fe1da43c987e3050a12fc76d869d079a44bc77042859762161c16984b70b2e480c9cb8e7f17d2093e9628eaa839f176c2e7858701ca1b5428486db083e23ac48c800305a6129432b81cf097e1a5434e8495092e124c89782ed03ae0c3486a884926b6194c3c88fc302aa4e041278de71c6236640b08284861b195c14d89b90ac23c446a78f611ea604bc3b6429b82be0a14017859501010a16025804d00ca0acc7658d211d562d646cc41cf81ca142436d800307aa165c17685db0cae073c03282b30015073e4b185951a51039601c837d06d253e447585bb1232000c32b92410976130490986e70d2a1a7424a83c5083a2d8c17681c70b2e4b8caae8fed0bc2007c0dd80e516922ff419387350c9616e49178611039e0a14563858f102e1f943d288390cbe17ac31d8257138d0a1619b89dd14e608ec12b87a5107e1fbc50641cf8cae071c9d98381039e29e4142865f0bd62b1c2c7880d102e3ecc3d2834d04ae0aec4e7428590721f942c78ac6839f0cdc4ee81cf0476095c3cf87a31f66217466a41cf8a4e2a22072c4bb0d3a0bb426085972aba06ec20e8b630cae178424a92e30d2a484c373803906fa246439a864b01c906d6051815481cb114c0aa403985e20bac34e82c3097e165caae400b9c6200262b98ee8800700e400186e12482002ca6986570012) (ReplayFast.packedGroup 6 0x34c7808d9b1e12103410e87c8810b021425f84930d3a1294001865702660dfc110d1cb015d02162528d9301ca054404282f1069e39e486f822105f23a9220ec2090dbe38dc1048127063a1cb436f86db19fe38a47f884a50b2a12fc34e8ff10006129414c829d14020b6471f89c523960dfa104c127063a1b4436f85070a021b6c2db85730412094667d865b1a05082625f84951fce3fc425281310b8e08240dc933d0352035c23f8d671c4a389c074921e835317fc32d841c824f0c7436886df0db61be425283c500b6480c12885b71d8a38dc6cd8d25226e049c8fd85670eca306c3c28723035205ac77d45b78ae61016710865b1c71094600182510b6d04ce09984050436280416c8da323f6159c3b58f290f961c8c19a82f71e2d10167738ecf043e1782128c1bd078a016c37c81e103b642d42cc807704a108260018ff1094a4b7c0f08405216a2c3410445b7894a171c2f580851cf2360474d8d0b0436034c8fd87c90ace1d942038e990f0a3a4c39193bd08d200ea042c5b71a3233cc67080d30e560bdc6988723010916de10b84a50b6d17ae7f88cff0b6e38422f0c2d91401171e2b98ff10b8e383c32d8e128b8f12942e3865b0b6e340a2e3ccfb09061072104c7f10412196c2ff45b785b628022d5c4070b5516567f387c91ae511ee02380451b1111de022804118f111563aa933a863f01341118080863b1cb418e80030cae055c18f8154880b3f9c208840325d2395218fc9190df20aac586837f0ca609c48e5845316850c76001865702aa1cb40ab82ab10460dfc329822304820e7414942f19c5237840b08d9285370a6c6ef81811aa90b9e65d8de702ea366214dc17b02ea363a144cc19185205d46184265a5f62184618405780ae02a413242859c6205846cc42139202331c72681691b5907c62fd823f26e100e601c81f0841333ec70b8e2f042610720f6cd3102d6338201dc8e10075074e6b78e3516b23872098c12f025a04946b440e59a323b9c76b8ec501ca364a07ec0fd1a3103fe0248be681cb087c18e40398072058c0b08c66807333640ba8c6a80372d1c5af816f02d631d2007c7350d76512a001c00f0006484c37180032426130401c801b01b601240078657051204fc7e288cd068602041eb8b0d02b60df4a258734800700e400d80db009205040018507010103363b48757019901667eb8059075103369878ee88007033410580390282039400d80db001e000c2528657035e06240ad80ff1a4231247748ef31b32034420240ff8176082207ecec51b262d6475240e58072006c06d800f0cae0aac15982f106fa02f414240ad815a3db42038f5c815b10442018f62813305e43d5401b803602640ad40a9818a034465a40998072195c04c95230036000c16984a5015a1304054815f035606b44fe80e501fa063423840fd800604c400182d3094a03f465b8cb518f607b465940fd81fa03fa054c0390036026432b9523015a12ec24886952426003c48c800305a612945fe81d305120b9c7e280c3015204c668d856f1a3102a607f876901521d5c645930d196903fe8fd80ff02623652054c7690eae03f422a8de10152364a0e9c00f000612946238265051208641738c34815b003c00182d3094a0504056815f035a039414d81d30a0e012c040429b80060b4c2528ae51a4203ac525829a83a7003c00182d3094a1b7c2838081009a0c7c68c8c6d17ca11340e940e59862306460f8c4501d602245259398815b05041be800f00060b4c2528657035e019406183f3015a0394194c6df053d02b61be800f00060b4c25280ad01c9093e0ba8d92815b0b4c25286570dbe1cd427980ad096e1c540e98cb518da32e463d8cad19621044092821f000d074e018804126721d543b381d319b6346468f8d170252309a056c6d112320b4c252895128ea02b465a8c6d197231ec6568ca303a610441948768815b02b46768cdb25ba3462056c2c31232495425f86d111d60b4c25281d30ec61d640568c6325d2093c390896508e502b6100825f0159093e252824f01fa05f40ba8d9687e705040d784a50cae311c62486df053e3f0410f82648133006c04c815a85e308a411782f0863f074c07e8ca918f62d6465641d3a3f603fc0978d8c81fb32943b140998132074a072cae51a4203ac07e87690eae0392172c3430dd109961328c1e83a7003c1a1828881cb32ec99d8ee88133006c007800305a6129404c80e515ca34847748cbb189203ac4df933a81cb01ec03b806900fe074a04cc07b00ee00e40d7815f06fa082c00d800f0006195c39a86df0da2039404c82e519b6346468f8c1f18da2f9468b804308224cec018812921950b9610582d3094a093c07580fd0ec61da43ac875704ca0b9497d844d19690b9699c8a151969099660c8c47188a30a40658404849f322c6f28d551bc230c4062840481cb01ec03b8039035e195ca2682aa803700e406f8153019a03949ff847b014a0bbc00d869d04c9039632b8039019a548c06f8153001e000c16984a501ca2b9469080eb01fa1d8c3ac829b09761a74175824f1f890a6e0a081af049f057c0eecee9273632ea072c0df02a61cd435d80e509761304374869d027e07741ed83d726ee2e7a0eec08125e2007c05290b5173d039606f81410dbe141c96a82f125e2007c05290b503b9033601c80df02a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa446e442db800e545a07ec2db01f9031e06387e287e71754040431b9cd638c214ec91907e507ae9578154813f51140aa4007800e3ee40f5809f0ca20a7409e83fd230200ac9f686c71eee0c6c60584710f1e105c61785d526790a7632881eb0cae001c396950507023ee45cc82b30da2027ca2286df0db61be43199429080e10bc40090a925a2562c957828327ea4ba489782b50dde19740d493e1053a27a2377c9a3135e262ca4c899c880f055458684068c67001c0f5809f0ca21be4833863310024abc854463383d6419c0038fb9013e51143288155255e101ea5980a483db30fc97f8cac83d7001c7dc865717320acc04f94450e5a1b7c36d871d0e46154c37c815503d611a458681ed0fba1e420f6c3cd03a60a643e480d30652087432d87c30c6607b420380330e8a1bbc36ac5310b3f148c55f43298b3e37d40b08daa85330a647228d7302ee374214cc6d704a2196c3b681771ba9094671181771b9107ae04f80071f72511439687230aa615ac25b801b03a7268c08ec9af0a56269a04fc55f0ffe001c37c8cab0ca21e24586842f08de027c09e81eb0239027e3ff80070e5a0ca40ab855f03420e7c1bf82d30e3e19443c48b0d085e562c23780bf251602ec0248cab02be2e6436d86df10160b0c4b182010772195c15581d3015e027a0e9c657055609440d481d3053212cc36a47898652157c37c819f0f1211c40f5c1eb264d202e37c82ed29aa44ba3ffc7ff02a920062309219085e106c40983b908dd1ffe00383298abe2fd47dc86d106511f76adf94888f9703cc0d4443588c2009c21a91728443195c11047ab886a02523c4c19f0f12068a07ac69b0d3203d23c9c96305d51e2609e89ea8f0f1e1ca688a908f0f14bc2998aaa80d701ac033850a883b010c3c341a984a206a42598e51083a38923bbc41b278919f602380431ae119763c9865d08fd0ef620d83bd266d17ae2a98ad68b6f11443c4447f8bd605b40b08de2824f049c23f8e7304323b2225bc13d096d14662db869b0a3116de2db93bb2a0908c611880fe8b3f05940b58d608ad715ac3a344f784462fa225bc6f90236460436387e887fb046ca29811c879b0f343e543f3a406118219bc38d213d001e36f8006853f0c944bf83d11685088632d9131066e1dda041c37113a9001e0418141000e0ff402bc1af01be056a003c5e90ca2020c0a083fd035e036c032807700f2246484a8153053e1be400186570db61b441d2800706fe015c901859f059e0b341ad842f07a213da02bc4a50cae2d0c110805686730ce454a852715390ce629982098a4a2afa003c08302820ff40d783a50da2194406d891902a60a7c37c800306fe001c217921908c211cc04a84b724060b3c4b04007828206bc36883a506fe1ffc36d865101b6019403b807912321be432b859f168612fc8e5895d20361c8c104865709021fac3ee8141035e036c0619095094a0fcc33e8339024e0cbc003459fa4060b3c166835b22b6250c04a87ab0b3e00ba3ffc39923a1093e6f0824f19691fae23e8a4e87fb157c1fe46c385e24bcc48f43fd81061b6c28085070da250e49698cab031e0ff436193f51692491c0f994430d86194423a90a90876408458c893d097d03962938a3280af015c07247e794ea16f453947dd88fa0dca194c07f00d62cb40c792d2853f0ca404186570db60e9414f467d8aca3b1a194c083031a062c36892d281071b7c0414085881a101c7a240838db6000c04287dd0e3a136c04186570e5a0ca426d813d0cfa047424b84be8cfb012c33e800306670dfc0ab4083827a012c37c83c500b6055c19987e90db61cb4041867d06fd0b6e68c8ec505b639e23eec6d10fba4b4a3f1c47d15391f763ee8501010a04f44058699097d1f7639685010db6021409e8657078a016c194880b001d1f6e35295608fb32f8c114915b0d3d1e1e02387868f9704c466c812919f91f263e4816502c2363a3e4cddf02d635523e1c047008636ca3d5c3c500b607348ac412788fe049a018c033006a00c460e47a593220a5c4c547978a4a0dca3cad3f51f9607060e0831505a11e4e3c9816102ce370a3c9cd6102da382232ec65b0cb91e3e238841707f91e160e289428edb392c32d8e448ed705ac6cd42f585ea3bec6d382f91d6d0bd63b58d9b05ea362a3b5c2f705fa3ab23aac2f705fa3862308c55f255d006e00d86108ea7149429989bc8157022405540f581ea24ea3a0c58321ed1bbe3b286ee8dff05dc6e54299853a0a644e246efa5ca47ec6ae465d8cba05840b38db68daf359c32d8d788dab38846b38e1715f633ea0d4c1a904a111de02184768d8b323c0b48d5a8b2b070401741a99fce3fc40d4859487fb194423a8471086e0ff232ecdff02da357223dc04308f518ce6d981611bf5162e2c58d9282a3034c0a8461192f22d1c64481811aa509461288cfe8bff0bd46b240f381e605422f5cd5502ce365a2f0c16102d605b46f945c7809e11c22dbc6f90e3e0d5c34f40f381ae03ca1e6c12d079911fe10e8215043604cc7424405880a38da20ec65b1c9d0c766148d9120f631ea093c133024d001e3e480071b210216042815485e32ebc0f085850d3d082623e8a2c8267082c94a8c62824f085c10f8e7c810b0c7439685090dbe141c36d8127041210740428d251a32034c10d86c51a89021625280851d8a) (ReplayFast.packedGroup 6 0x137c0cf400f863a02d405f80490ab62004007947702be140c28286bf0102062c2778155031e062438f81ed1de10c762ad8801001e51dc4708ad68317176c372400fa8ee195c0aa855b100213cc0c5800f251a1c1428186d1034a062405f80bb11c603d4813871f0e2a0c74269936508d50c76a3b871f02be221c0f6c565080d06962ad847109be06920c5c1550ab6200436d91bd28ee063c23884d309ba4c6456b818f08e2013c279818b12a20d5c20b820d02be0e040a0872d11ba2434427857f0c221c540f6831d025215943ad46118cb61842427c84f10e52436a72896520c60eaa2c5c96306fd101e68c84070b1524066208d8f1bbe4b7465748e7a79a16c424d84f891c7459498c84f88347067426d81a291c34dac38348cf9daa366417b8eca9173366457b8d20826711c410690f8824f04cc09348898ab611c23c1c76f0f064ef23adcec71b2e3bbc68e8ed9043e1d6a150ce5d1ae60a8472243cf8112260a020c889192e33ec7108041006604bc1e74801a40248442fb88009157148c4eb467d879a341471d8e5f1af6393433e8e570066086c06b82f708064012185ce571a0a38ec72f8dd708060c2a453c42f27a211ba1e7c0f3192e38a471783cf10c120de7b5920f1de11e1630687848247453c20d81232881163632a948d26d1160e02f83b91675114e41b858c84ff09fc7f44287878a016c143828108a516062c185810c0a17f4a94458b8b163462450c8a118aa112462d48a1889a113c7a448978be617ec1454323a5be456c191488d9cce38b432d8e5a911337246ea865b1ba1221e4438ede862f068c0cf83170755221e7638de31a3a3b6409792ce90ff10bc472845690eb2e14983487398ba334483d8f4a909f20fc2928ab90b7a2aea41fca970b7a2a6204ec327013a0eaa418ce23054238ba411c0331669165602792e707ee1652330d2390cc11fc6309861913b9046619092f305a208d408c4015802a375c6bd81791cd1005600a816102ce3712064c7f10191204e06580d71975032640980c883c307844674817819e0344774416d99a236e40ba8e008153033c05440159ac605b47054007802a001c807447f88fe4f82409cdbb1d7a0be4785480baab2390a403cc0d0c1d1b0e20d8617963207342394599981a1664307461188fa1bba2bfc0d101ae032c60c4431900e1b92203c4b31dad0f8e35d947c86eb1b0c99b412388c218c48a7845d08620f8a04fcaab0a4e2a8a02ccbf502a900562af84071f722e6400a8441000e195ca2282b300b21b840a1831b15ca142c59c841b0ae6351c7ae83751e9901662a98007080e2e647dc8657002a0acc2bf86bb013e194c393855f109246041b39445024611a414180590c5e57443724123a11605a40e940ab885e4da204fc4071f722e642af8015000e027c30894450cae0ac40798651085e11cc6178b3902d2048c3d28e311bce02ac65d409f8abe101c7dc809e896f2b7c0a880af8cae02ba0a8c1511de5101e35d855f002a101c0518007131a51f41c080030ca2422c86e84b708d2184413b828306ce21242dc837f2302202c3f186e106fe093414280d70c2e43345668ac714f228ec5d089e28c2f390c6d28df11df2185c759480b909e3cb4319c5731c8512de00a855f0d76101c0518007131a14242838003085e1944845856b08e612dc027807102d2055c1bf800b06ce1e92203c003002a001c84586f90d7651f40ad8407053917ae34d869912a1169605692eb1b8e366432d8dba82a33aac2d28ee081e7054407940c99dd23af47858dbb19a603240948916818f18cc06381631061031e64881611905005600a80070e16031c2f542db98de33840ba8cf2818f154c00a8157002a001c16d86bb28fa142443480c6838725342928976818f001c3858753260a511403b857f096e031c3f841c183820b440e1828c8fff01a403847f199a6380c0ba8dba8fc70c6c5728161049a0a1432d8dc68f8708ac8ad47979892319432d8c5e8f2b1e546fb816b1ac51e560b291528f231e44690446788ce560a3c8cd510cb6351a3b6c2f513351bbe5168a9714d620ec4ea46c599361b140b1816118fd16be07088e700e113fe69084b31db505a627f876d192a05a46b140158dde195c5cc8fb90566005202cc6510df2119c7bd884900b10a4697f8cba802b001c3778b991f7215fc35d82db27b651f432886f90f220e94383837d06f6055400a85f90bf6206c5868473004e008c59c95270946048c3ca85af246a0a345e882f305221c7c77442918ae61fc438f8291192d1e46377800727b62b5a2bfc6570b0215fcad18576802b001c3ce813d096e005420f85768f1f3ee4a2246ef8d76001c32b850928fa000c37788690556212489f86e5277205523c4c22d22b51db60b18161190d1d165f9874502c6058463d47538ea626d429389b28e8b325c0ba8d668ddf0b6c3778b0d0e3b4c140aa46ef85b615ac25b86bb000e4f6ca3e86ef0a0e000c35d800727b6194437c800b0e3a0dfc383914f0bf6239458c8b43225e1c7c424828d0b5e24ba38fc6570f2e567238ec657207a0dec05746ef80061aec37c83a502a60dfc81e83572406195c06380af188a093c38a92ff19691b1e06e80708c6735cc64e81751ba1101e1ab837e850b0a146f3431587861a7c182831512fe1b94034918e87fb11f44d042919ace)) (q (ReplayFast.packedGroup 6 0x3440314195870e06520f6c647255106a631492828317192459841898c321fba0b6c09104fd03ee09280fa826b15ac106412d825a04d20b4c64721b505461158a48824f10dc451412397b6230208ec63b23110366312844281a71a744aa40c98df61a22056c6fb12e10276364898480831dac77d4031995e31ec0bb8c8a801f14142808503001e00c436f86e1008215dc7cd8ad711e202740a980a3129e02b4a8187e303a5027628080411f362b5c2178503001e480422c809c815b1bf4478808106860cca020c0310dbe422c38386e10082054c58680c909ae2392020c0310dbe1c1c2fc85f3001e055498288e509ae11d2018c0410a023e8c0698ad701a601040568031161a2382069c041001e00c435f80d30d2a1a74269842f02664ab423740d3815a422c00785030a02141435f803102a601047d19587085e1f7405080a325a2020426f83f50316239c9e8845708ea17dc95780c9176e054491a8357112d03260f6831a815b14040208fa3015a2b5c32b80ad0e6a13cc28285010db60104007803102a61afc28187dd261242a4328842f255e0d3c23791a30506134c1999475046902b60208031001e02b426980c8815b0104018800f015a137c064c47101b24b4458640ad801e140436d803102a6010427986bf0a0602b458688e301e623740d4837d05e20ff415040ad801e00c40a986bf008213e4382872d0a021b6c27985030fba10bc1fa8457266e51d4056865d168a0a64957828108d502b699b92df00420dec0508b37075a1db42b98565111901067cd804109ae00c4280812715ae003c28086bf0062134426b84db0082141428184c3214a1f7409381530cae0da401080ad0142028c0408bb704161754116818b08f6032495692af01a60474142816902461e5433e41698dfa1a5c5b18332824710bc91a8287062a0d5c587411d879a048c06b84810b6e047418540d3849a074a064c7f102d221fc05580c902da048a056c3cd0f220c6c05687e30066034a0b6c3c50441049e8458707161a2392020c0410cae156439a40419f36141428086db09b6135c26880310d7e140c00784c3237a1cb438286db02a60104586812706fa13742b987ca824f054c58680c70233268c086c523134d010636d81530e0a13cc3ee869f024e0dec217845700420df405080a30102082c02092af118e0a1c13f811901ce043414c83290cb61f22086c47b079a043406a816c80830f34055841d01e60ebc00d87a5008205b624085b6824f1b6c0a9870509e60dec21784570fba00841e680a1014602041058127255e231c143827f06420bd420341278156031c07987a5063900c67cd81890a022b5c018800f024e1c744704127801e00c438384d7013b1c7447240318312140456b837b0a02062456b8189001e0df4018872d0042141428086db237a13cc35f871d02aa11c4099809d035e137c269931907ea01dc8ad8305010a049c38f80a90e2a0a246c78caf0f82377a093c655039625fc89e4085875e0eb40e58b3680630df40c4800f09b6135c268872d0042141428086db237a13cc35f84c30e3a05544a881af00ee030c8ad8031203a5104093830502da163405480850e3e24020b6c747075e0eb40e59369086e2cda042c41d05b6093c0b68725024a03a438f80852232163417983ac860b40741fe884e8543265c4d0898b13522f344d141a991c619740d44189a4221404281800f02aa4c14217845908e505461bf88f10102258c5b141239cfe22e443d8eca8153261c423838914f5027630285fd077a17aa007c5010152003c04e80db28ee06440c488cd02a6050c0af84c30a061b7c370893115ca1e443cb883701d6021c287814d0efa1dfc3b98757107a048c56b8dbb08822852091d08b0e0e159444b81228153140405440d38ae6002448e8f5d01a608741f740a98152027400781430a061b84a3b8791063600cc0aa808b01b20d3c57280a51262082c845815103db159c41b415189ae136c9ba8adf02a2034c2d241238e3e364a054c6df001d0276280800f013a054c0a185030dbe1b64370879128ee06b4572893101522b5c478846124324844040828d0b6a08ac25b83b9266d02a600786df0dc21e5c04380eb28ee02a40af812321161c1c2f985fb051a1c7c38a930b0ea21de40a6850f0ab620da04ec155001e050c28186df0dc215dca3b81a303da2b5c47880a301020d0c1bf86fd06ae02720f6c1a30dbe1bdc845870706fa0dec2f981ed0542067c08b8113062e223a150c4d11fe60c149768bd1103502764478ff3033d003e280800f02a60a8404e80b528ee0dd471880bf015d0dd6a3b8ad70ab610bc83180af00110a860078153013a003c8458b0d01690276280809d28ee2b5c35f800f09de022c02482a1013a1f741ba842f1c2a54ac93a84d30b1624521dec4df08f10dd632b809d0e690a8604e86570aba1cd2086c40505421b5c08688310cb6387a04ec5010e5a156c00781530e0a1b6c2778b0d06fa02740078b0d0fba1afc37b84df09a6068434f835720fa022c02483b9050e2cdc1d5409d914e1afc28186f706f6027408b84d502261d041ba409d834213e434e83bd25be0272277c00f02a602d226ec6f71fd60f9c34f859d25b6456a203ca510a46295218ecd931a323b742d58ee6862f0d5c0e0831683db1574818400f8a02003a05ac55b08e2) (ReplayFast.packedGroup 6 0x11ee52d8a8d138111e652d838708f111ae235856f0ae2391223cc391133d11ae79b85731c8d07ee0fd828c88b315e437a82b927aa3e2a22bc53f2b6d113e37a8b1a8887149421dc52f154510c64ed841d8a4a2752203c525153d0ff64d3852513410fd653883ef8a4a29aa1f6c2bf067a46a4360949287d714bc54f43cd94da14bc53543c393ae0dbc53643bd9f1e1cfc66a4389868a1f12171c0130dc50b6e17182da86eb08642e5434f8926203c28d4333843a400a185d11d1cca15bc72f42db85b6236473042e38ac6159c2b28e5885b715c42b98f64853728cc1b889da853317e43008674834b191c0d29138842b087410a820f1cdd04cea7e81328513016c227844915f109fe13f87d2850f219c13fcafd04f352bc7c540d38c5652ac0694231883e19ca07ac6cd0bd9027e35f809f0d3203d4ac3854d0462546c14c40f5813e4204118809f001e0da41bd95cf2a361cb4144809f0a0614049a280f50462003ca8d8aa90a4614bc56d40f58b0a55ac14d80f48463027c3028231013e09fc2818501268a554456b42318a9a40b207ad56b01e906969aa8472833f424c9a540b38092171a04fc0b306f6027a059cf9b050e17bc059819f013e09e414386fd034a1994335802105b61afc11894b502a90b6e7f982cd05430b3c1ad8b1084631bf49ae959106b6254a0d2c09f050e14040d284d115ae1bf49ae907506b648d20d2c287013e02cc0cf86fd0a02220c56b419f813e1afc28080b3050e0ddc37e819f02a608c4aad937f007a156ca2a928d2882049c0d280bb12ae412c01742318a0a02cc0cf86bf013e1bf41ab818f10d204ca0d1c94308e9067e04f86bf01660a1c37e82310cca19ac0cf955b0346527c2ad80bb295a255c588835b0d3d067e37e85050d7e140c1ab83590d3e3fcc30784d5093a067c02480ff2a9e08a43c24231850e02cc28285030542068c118907527f10a8604f8359050e1bf405981550c8e156c9ae94b48537012c26a84df02263422143c09f06f609fa142c72d06cd02d61cd82aa813f027c2f7809f050a1cb405986bf0a060aac32990d50e4e134426b914f01690a1604f86bf050a153c44f829a850b140400782e2813f0a14a8d809e802b0e3400a409f850e0a847cd8501013e140429883690b3e26dc570868115010a1e16d8286854f0a941538080850f0a1c1e642db8daa0a1e35f855111b60a6a142cf9b050a003c5698369050e2af2142c501001e2aa4a3b828485371264185837e816702cc1bd829b0bde02cc14d8501001e0b6c171c6d515510b6e35f84990a9e14649a140b3853627ec14d8501001e0b6c7cd86d515521914398867520e2135c44584d10c8a1cc433886bf21ae1be428285010bf217ec315944106fe0f0c92a8ff307520b8c16282c322421b9458e802f002602cc14642db85361404007855d20e20b6c554430b969e40b216dc29b001e1574838853115a10a6e7cd829b05b60c2c1bd850115461404555831b12410c2e16d837b069e0ccc14d42db86160a6c28082db06ea0f341c486290e6644141b489a314da0ef455343cd8a022a8c280852715550ef631e87d6871318a43999105134e29c455d8543071a244c4318f8f06fa28cc1bcd24f13b50dd614d951b06660d3e2988abe86670c6c295852915390ca61c68a788643191c9f3846e863b1bc4357914921050c6e89c86db062f18aca2b431587ea05a2185c29b2a361404a3b83058daa027a178c63d2aad0b6e14d951b05431404556853115a90a6e7cd82998a02003c1428aa885132af4569828794ee1a044d64285801e148c55e427f8a02003c13dcad10a622aa2139ca770716283a109cf910fa901ce30f807283a721741bc8d7c80e32bf47c54015aaf6244a007c015001e195c15586050bea016c1e28457026a02fc13c93f8802b140400a800f0cae0aac37b80710e0a074c05f827b04f20a620e9c00f0cae0aac32a81d309ae156c23980ab04f210ec9f1815483a7003c00a865700e21b6c8de8f9b0556195439686f70d7e0df41bd8471026611d4a11804f09a60fd498c860d087652d459b88dd09ee0a4c1c083ad02be213c2b288a1107e1bba042c99925722652038c657001e005437b86bf0a060aac12f8f7506fa0dec261908b0b5e074c109865513f609cc03884d109b6135c3ec88e508e61ddc2d080b500360ff413f40718caa140c35f821308e204cc23a804f09a60fec1fa81cb0c1a01c4042897f00ee2fa414942738ab6418c2fc87068427012436341d39eea038c3ff9522816b0aac37b827320761b941178430802b140400780b5050e195c9848735002a136406e8049001e195c7ba850300e102d600a854d09b60a1c98486570e6a003c05a82790426074a00ac501050e4c2432b8735001e02d413c8f9b050a00540e94285850a003c05a827909be0a2432a846f053310bc9fc428984f207aa142c2872612195c39a800f016a09e47cd8284850f003c32b828709ae153415582770156140456b42878a02003c32b82ab0caa09dc276942315ad02d60078657016a02fc15540b5816a054c280855b1f36200456b427982824252139c27904e616e2137c26f04f2183a142c82f03a50a060be8c9884ff351c5d385691b75093e20183ec80630a6c018424d9326298c5094235907a0fac3ba4221a8fe25f2106c4b31521082e31c890680c7))) (q (q (ReplayFast.packedGroup 6 0x22b241fc6b10a7e54e443288630ff23e3c82b810111c627541be883e91c74d344ea83ed107f493c51641898d822a4c358870f06f62384a23905529da28144dc89a1072646d4433881115362814386934d13aa1fc42f9818912b608e408e883e91c353242fd9026893b127496f822928d5230609080f111811c961c786b328dd00762a1838d06da00742f2885510c63e4a087c2bf2356112c087872491b71afc248869291b3188c38148cb825603a441e84af23cd0dbe538836f13b51b5e31186d6918f16dc14644ef883e5634ac544b7a2ca247a140c4b7050213ba33ac26f0ce9230693882ea8ba7174c52846898d1229c245cc38b1415229e1c98a0a914716f45da489f8726281244bca8b1225223e0828a5c8f0b15ec11e8f8480b7016c3c247a580b61e922f6c05b0bd908b602d822c8d17016c34545af80b616ba440c05b1101146602d85188acf016c2b3488d80b654ca0d2c05b0349221e02d9252910b016c94742a180b60a82137c05b04dd220e02d92f888cf016c233459980b6166243fc05b2459074602d81d090f7016c5fe42ff80b60bfa43cc05b110913ae02d84ea90e7016c465485380b623b2091c05b0245213e02d952e909b016c8fb484780b62c7a420c05b2b0120de02d8b369063016c8f1482f80b6501a40dc05b2a05202602d8b10900f016ca00480180b63f4a3ffc05b26b91fbe02d88828fd3016c8b7408f80b6023a273c05b09cd1f8e02d87e88fbb016c92a478d80b649b23a0c05b24051ad602d8f7a8d43016c426469f80b6400234cc05b1fe5183e02d860e8d27016c34f412787a6049a337c5fb0c0619ba0d1c65103451a36505838f14a917d621c93fa8bd70e4494345e18c4e19ca2eac6a50d4228d22e3c6a50d4228fa144c2891d11167e02d82c1251e45da27cc39114b913be25b84ef0b8e17846ac428182e6171a0b8c171050205fc0b9818719110a060b884f91ba605ec64f41718b3e05c41408dcc82e3059c0b88c8c8b3f13e4724459580b622041d645818c8217522a0c6410e811166354845884431a7411044ef82ce13ba24ac49522f103d608b80f4897315048c141fb8c9e07ea0fac64f03e912b635c878c870b2eb42b0437580663322144c03506e9001635486b480030014000427d870a09f2136c6910b29070e3118878826b070c2938533127d016e09a869900b60f1425c84ad0bea522413682890e1912b6840805b078a522425685f50e1a0ce2256c4ad013e1f740a0815312323ee40d785810d1a1a4c0c8818d0bd512b602d83c529120a26349859f0fc60a2454884ad00b51f8e0a987dda53a04d602d83c52912246409a8289152242042918a94826b016c1e29489161a04d23eccfa1167d12b625684b316491f5e32a88088fab08fc1544299853252fa2bacf3d0aea3d023e5d1db01f51e963b087a48f9324f425d45b58b6a315a3d5c62725251e96823856084a31f241288d668bdb1bf42f6866b0c1d1bfe3d287ab0dfe35aa3e2ce3305f2386a224c6c50892031a3e0cf310ade3cb23d5c16b02ca355a3d2ce3d1b4205846f643dfa03a45140ed802d07bd1e5e6608da102ea37b23c8c00f000d1e16606901f03c5174e1c78a0688033ba47708cbb1db610046f345b78bf643a222ec64726d619d2209c6bf0a021ba2207d21908ba252480d42058aea38f2096c12d040a16dc0958cd8881310242098f67081a3d1a204c40f081210447a744138816104c7a543f38ba60fca2ffc5ff1ad10b5e6278d0705ae348a3b6c22520111dae1cf87be8eb701dc5bc422da4ba08b431788068ea3050c28544a38982128a3a3c1c90c3e096a0d4c73303511ade08886b68e830e2c0cf94c48ddf1bbc56a4727ab3a2af22fec3970bf90f662ec83d888a7184c2294725883e142a38ac71514091c7e14b8a068e3b0abc3374715953e0e3c52747058d72116a377ca11071e297236bc62113a91b1e8d5923d09f6512218ec57b0639175611e838b0d0907ee11f81fa87e319341f885d3283907de35e85d503ed07d60fa85d5278d1a6e1c486e68d1704ec91642638d96098c4294689870e295233ec5bb089519c635186a5145d184631786108cbb19349e3461187ba4a4a302c397058e4f5c2d786c11b9d180629b83810bfb4a344c0435585720d522cfc68d0b3d133e08084ce8bdf1af492b45ed84820aa22e5c6b9057642ea109c38b042621022d5c69d0b5507de0fb92e689db0bac34886e48033006476643bfaa4e3f941df44b7896e13b472445c789de37340c28d528b6f04b41028d008b6b084410d8eaa8b5f49b416385ab92ba406a2d2c2470129168633d851e8b3f1a6c34c8b7a8b3b08ac0ed458b94fa14cc54043c387862aaa2c2c5850ae205dc6424019a2063a2400c8c508b0b05ec2b8457f8bf21804339457784861eaa25bc4ed096d15c66628df302ea36a22b5cf3f1b7a05dc702426d84da257c136852f129915a693d86c116a1159e360925284db14c42998936837f06fc13682488abb1c1433587348aa30e34535451984de0eba27cc4f902ca55da27ccdf302de324a276c4ed0bc2357c0b98d5889e717ec301867289df05e40bf8d6c89db05940b08da885ef0bdc47a44dd927a45e401744d99a5a12b42578d2a896f374c0bb8d76893b4b7c606938e88f71a2c374433186621274714447988f211ea24ec56f1c55) (ReplayFast.packedGroup 6 0x3bc40058d21006e31240a98469255e3b447708283143a3aac3b182f90ede4de49828eec806f34840048e3100aa00346f382e701b6002ca228eed019a2c22006cde7001238c402a8d99001a3bb409581111a4212bc07c87630eb2018c2638ee1006e3bc423481dc80c734840048e31001a3bb402a88cb1b3100de690800d1dda0024718805511f5003601b80091c62002c0068ee9001238c401b800b1f8a11340048e3101b60a4201bcecb006e3b440048e3100aa36640058d2105b228748ee8b590ed20bcc4678eab0eae3ba40318c4900ef037ca224063812e018c99d825304c232ea01bc0091c6201546cc8ecb02520024718800b02a64c146908c4902223ba465d88171bce148c04d400d801a312201ac15b001b037c7e2400b8016057c02a8d99014e3bc40c98ed5001a3aac17e80350eba1dcc9588d20806b057c0538ef10322379c0c98ed5001a3aac65d8267011202c2006c0a71de2064c0c8800d006a00dc0fd81f917d500de026800d169200d412f807700aa36640538ef11bce03bc0c88cbb0326010c006815f07fe01ec776812b098e3b8420c84151dd23bcc76d8813006e4b043ae877326624dcc0838ecb04320bcc3b68e7f03e20a3a03dc0a71de2064c0c88035082e163201ac04d014e3bc40c98ed5032232ec6f3800d010e3bb401a82030b4601ec20d8417018900d60438eed009a01dc26180551b32029c7788de701de064465d8193008600340af802d0362556c0dc8e7f006a02640fe95271dc22d24044841b1dd23b6c9cd83b30e7102660538ef103263b540068099040d03167708ee91db60ecc1274087814e3bc46f380551b3203bc0c98ed5001a057c09580870eea0bdc0838ecb05e608048bf955b013342641264087814e3bc46f3819102be1d7c0ee4077814e3bc46f3815f00aa366407780771dda0ab4774819119761dd43af88f480f700345a4407782be029c778819100ee003403d804f169101ee0538ef103223ba440980551b3232ec0af8ee1080608d469040778836105c200405d85a61f2a006cde70132021c006815f018a3664196807b00ee01a403f8d21026e2e64261809f00ba2bda09bc5010b060efc1f986e4818b0264043807b00fe2ec426f8b990b060efc0fb887e81333bb404c8d9900aa073a04cc00d1dda073c077813702be03143b8810905ee131404c40c58eca2c24690409983de3b52043c00d1dc2379c0048e3100aa3664077822b0ee21dec0438c49013206440c98cbb1daa02240a988ed1da102660af8ee11bce0024718800d00aa3664077822b010e31243b8877b1de2143c0a5818f1daa054c0a7834b1da1021e0068ee1001238c46f380551b3204a40628ef1010e0262062c00d1dc200247188de700aa3664077822b0eea1d7c0c88cbb018a4b62115c0551b3204a40af82f702123b5426481ef83263bc20a5ccbb011200346cc81290295029e2b28ee8801b3b2c005811100aa366403b807f00f624c4755815f1bce00340a98d211892049404381ef1de2029c2878cbb029a063c3be8ed50ee6239a0f7c0551b3206440c98cbb1daa0314471400d9bce01546cc822b1cfe01dc03f807b12623aac0af8ed11a420b748ee800d05fa1d8c76a87790326063c7788cbb0a1e0f3a0a5c0991de1044602a8d9901d2348202ec2d91da101566f381ef00aa1e6c7748cbb01be312422a8d211762015417f8ecb025e1e6c77480c303de0c640198767184e09748f4940f1de639fc25282d309fe165c965405583de32ec69081391daa0174088815f031a379c77880eb0112029c768834b02961df43bf87670ebe22cc765808910c202c402a8267281e3aac16992fc822307bc65d8ed5027206bc6f380df1dd231240bd957e814f379c04480eb02be054c62480c50a1e05343bf875f04c901760538ed50096379c0bd89070e520b1c1b0955b203617ec3068247081e06340888939005e01741dc81531f56117c19c440f8bf6012c0a98fab081e251c3a949079daa379c0bd834b1da2054c774957f18911ca64ce818d022e3bc43948a6f0a7e29ea480c68d1581205e8f9933a8137205c043844d1f9e026a47dcd99098a232a47bc8790c4e4e0a47ac81310c108ce119892891e308e414b811c81c303849324709813e5492269cb1d25321ba2268c4d30932134404f850108de17e4217870915ad23b61a58b5c91cf03bc17e810691c7060417e8b1525c122b63f190c8907f43f444147cb8f9620f2401c7e3024107660ec803c8b9b1afc41745b987ba455217dc5cd21664b7c99f418995260624527951b153618e417d8a9113aa16e454b88f3269a29ac1b4949c8b73546c54d8003145a275447b88fb0d621bc429f907310ca55ec3828a6b091a238454a42fb8912293ca8d8a9b0c721ac4378853f20e613f4433886516de423c3fc89a120ae3edc1f4883f145a0df44568a970af21a9c85d82b505760bec5358803283e450454c92270c061af4aaf85b8915b1bc435884890a7e546c54d907310ca1fe47db83e9107e539c516483f949e1aac22d91d3152e40e454c41899526062441f951b153520fe535883f1522000c51682b913aa0dac11d863911ee23ec358853f20e6084c43388632af628147c78a9706a64d3c54c857b297210849838511152920fe53586b1107e0e2c2a88a05134214fc83988650ff2148c7db8a9507d2)) (q (ReplayFast.packedGroup 6 0x1c342fc85f304d2055c38685f31f421bdc0c981b084d305640c9818f08e90086010837b29da2aa2010c02111e62a9201fc47d007d047632b82ab00121c7c4eb4021823a008210cc6130af21bcc21293ad2975008655689d70cae1cb414282ab0042281a08ecaa30a7608644eb8269023a219c82c951514a241b4550411d954608644eb82690b7a2a9c35e86390c261bdc4088443152218c42008a0704720a5c32683d5023910061208aff0736193c92580690c1d09a62de8aa7154614ec4d1840110ce1ea4134840f88862a42200c9a320b246cc52891cd140d09a62dd86f704d20a5c503824104b109a631886390dee10bc12c865d10a608dc0f28a07072609a21eac37b20aa507c2e942198a76184c2008839106a1f947c090732a725454356838107aa086455044018c72494432f8a910c62275c14b842f10a6281a1f9c42f10a50f564eb91bb145d067ea47838d033d0b8e2eb85e0834f069c396853314f1062e25d88b5098102de00980b703163f44463429f85c601f414f41a78ca643442a9852514e1029e0af81a70f2a05948c080a6879f12444408baa876712342a2831c87133e6c55b41278a6e20544dc40fd81fa049c1164361803605c4964884c86970e345c6434781522b744d84313857e220c18982ea86631b34443431983122a7a059c2c101664502187c11728150c36396870a85ff2ecca5d42fd855600220f7c3fb03dd0b9e3209540810f0dac10940018002021a03dc00100f501160008044834700040d142e380021a6a16ec0010f910ac600085aa855b00042d742a780021682150c00109b90a7e00082e2852300041c4428f80020a8213dc001054d034e00080d2844300041104267800221d2132c0010f250986000829e84bb000431b4253800219ea127c0010c7d005e000801680270004009423d80022d3a11ac001169108b60008836845700044044227800225fa10cc00112f5032600080c8841300044ba40ad800202b2103c00112dd0806000896c83fb00044b441fb8002259a0fcc00112c5076e0008944830300044ae413580021482098c00112b103f60008956816700044a940ab8002252a040c001106501b6000894680d700044a1406980022502033c001127900be000802e80cb0004040404f80020ddc402404d809a1d543e2404d8bfe35b2025c8eb0ac101260c08d5e807f18e4330403ba32607e200fc8eb101d0006000801f124a0194027804d009201a415980090fae0c3a010c2970011007eac8804f00020124a5f8439264604d2000c0010a4e14cc298891111fa41e4481400183f600ec492872d000202cc032804f009a007c024804b00d224d401f93ff0156019c01081db0562064c0af830f06621b7c07e403f816614dc032804f009a0124034863905661f5c1878cb51d4a23f4a5d88351f025454841953904ce22c481f88ae80031cb423e88fd0092013c47280b300da120c2408065009a00fc02580690156008481382b1061e057c444819307560cc418682f300d61b6c36f8131094a318c3a590df000231ea036c47d11fa019e024804f11ca3e84010920102a6527a01dc1fb0166262439a87230e4207f401d806d10f900ee03380650092012c0af81af007507f6027804908fa563c4a641fb809e01243999591129a14944bb8439297d07e681f856082170cf408541f389321bec35f891e83e31fbc18d41ef8d921934a0c91bd083e40fc11381ef294e04f4040881508de4ea4304881a83df46f432686db09a107a61558a19001107760b48fe52aa1073ea3b8a6e826f157c32b813683632c340d6936b10f1058e77285631dc5053e2af814f026f546409b414f8abe41c2036c06d15a104de09b806d04f5052e2f48abc826f01b456885e90a4e2af2094c3fb10950456217814a810f258c349406d810e01b456381291956157c328950507021aeca1c86f9022a10bca2d862f0c1e2afc09b8007156a14e489882ab1dd613f4555814b800642d41168f98826f284411e8a5d0dea04dc56694d903d20aac4f191310c32505c4168ea70f4e144ca664115810e2a7408a8208826f0fec81c411596fa0452036c0870abe1944a8283810d7650e4094806d195604dc5be945b022904de0a586130af2284452e82bb0dea2afc09b8ab50d7212343c5908f27162b3447889e282971a9c3548aab000628ea09bcabf0c26284411e863b14ba0aec49686f5026e1f4c41494c502962b342de87850cfe1454080860717561a9c555414b86d20fc48a8903f03e62d240ab41378c2615e431d908f0fda4e2c54e91911599021e0948cab010e0ae415d814b144d021e094814b026e021c35280e4810f157c35d94390ca254141c081370c2a01b41d38b3f010d04de5be81368297000c09bc78728b60c12094c06d14f2149c29881290bd229c2094c58b28b629fa036c55f0ca201b208acaab0a5e2a72088c6ab2855041e09f834681df155494540cd8a6229b2062c55b017b045c5d540b18aa22a7a053c5751c99023e04781ca80af015c0ab40a181be06ba04ece23195e058c6ef409b915a13848c040998a02001a043cf210e0501ee366908703fe3de4327924b04860fe404e897f022a471a031c0bd00ab02842bb4045805e0f543d54037a2620022006c09f1f71002e022913a801300247188055001a0b9c6cc8de702ee3b544668ecb02f2) (q (ReplayFast.packedGroup 6 0x224c170840d0436208a1fdc387271a3e4441243e78af618f43f643898a7a150c56043838b76127480e437984c62b0a034c6f705be0cb459d92c3030a1a7c18c80690c62117a13cc7e504f10a1e2bc8865108a0a1a1bac8b914e10d561bc8a70866723cc538433187a212fa195cacf02220e22189c6490ce90ba65608ab9146629c44ed8abd152a523c17487d286230aac393800880ab02e402a430fa8f22af217cc1850d3e048c121802e85ef0e340a4835485eb069c4ff4183957a05ae0018a32809316140c180491925024683380db01821944048946c8083101417a80410cb63bf40b58d9c85eb36340b58ec282df05bc0b28c8a85df135419842e98f462bf42bc823b06d63e2c8dd911f0e8e196422294b885af211c18942939f1611143a3428f887e00ba13bc6630cce183a070c0e10b6e0b041b240e185820bbc1b2824101c20572134c88f1569033e06782a2848f1bf41158247005d099622b8aaf0a762ada116c22f05d10426084830f1ef208fc12182cb12d5043608689ad030e546c23a410d845a061c4d3810d10e221b41328269134a001c4d88639220214944d08fa107f226a4001837b132e262cabd899c84d308b4280810c845b08b4132c18708e908b64c5810d0006265c0c389a710e221b4132908b1f42519424a872d06d226744d882b90a761504a33899113361b0411688632af63e3c4d4924f07ba3e6485a85db16c20e04191422d821a18c437b9515210626944d58491118608b4226864f00d2090c3074265830e0ff212cc01f2429061e380810c82331cb48a7410d821a268429789a2821b043408c88e1135e14c44d1410d9346061c086951b135904364ce89a304b226c431c810d134a1ac429f85312a2a26bc43286310ff23edc1f4870d06d21ac424486f5272a262c4cb949d010e1aac15c899b13224fdc7bc89aa821b268c8ce810c84b3268c93981878a6226ba0c2c2c9290105f60be8185030e05fc63a4233896e0f9a026c04d0ae60bd2114c283258d088e1c3889683df0fec0f7936c806f0aac01b421786fe2cfc00b4211934e29540828aae841f0e0403941b98c8e1ad20bac6f50b95058637e859e82730d2486141338d2e0a3a069c2c501a5032e23680ca824b17ec241410987420a4a07dc06d10b103c637e826881d31bdc12c40e783de49ba06ac6f30959034634c81328197037423340898b32078a03bc5070a12019202ec0f10dd5015e16b8b8a808f1afc04f86e6802f1f0400b8da51a5e03a4092804701f23cb402b8f33002e36946f8817900ee15b4721805d1a5e1d8c3b4876f107a132429f8f25082e04e4073900f133101de00b8da500ae3ccc6f88179008e3cb469780e9024a15b472180f90656437c3b1876909921d643b78f25082e04e477c82f705f23c7c759818f044623d4661405d802e369402b8f331be205e40238f2d1a5e0b4c07d87cb0ec61da426184c90ede3c94958841705e604e477c84ed05f2017202bcf2d0c6637c402b80471e5a05040658df1002e369469780e9024a03e486f87630eb21de406881910326330c78f808900ee0e0c5ae40d1802e369469780e9024a03e43b187591be2056c957939b1985032e00b8da51a5e03a4092804302be05d40bb8cc31e3e4abc43488cd18a611a40048ef901a23c9410d95ae80af011c79680171b4a34bc07481250086015c0a080cb1be205d40bb8cc31e3e21a4466828300123be475985b501ae0be43a580f90e7a0ffc07387688197005c6d28d2f01d2049402380f90ec61d6402b825f1e5a37c403b9317198501de06592c080af011c79680171b4a34bc07481251c86035402b880b25ed015e00b8da51a5e390c06a825f01d2049402180f925ee1da40b587af1e3e09dc14180091d66083ca6f84810545011e0238057002e369472181611be1015e023814102be015a023cd2f00ee106c0234077894a3cb400b8da51a5e03a4092807717ea130c08487750272039c57b4139802e369469781250066010c04086e100123cd406b84110665039e16980171b4a34bc092803300863be440f80ab0012035c10d9003266a10447918bdd1e6901de2528df11c8634bc79680d5002e3694074812500ee130c3c1810880ef390c79680d5002e36943a8872b002e36947218d2f1e5a035477c82f91d6654dc16992df103d01767e88eb2808f12cc7914017802e3ccc2b28f2c802f2f3c0ab818d02724b240dc8ef91be21f0426d879d1a5e00ac07380f1025e4c9479280471e5a100c00b822900ee314a00bcef90422086c10f821700ba3acc7688f351d16005c791422981a20dd43a58f23094a16220dcc157031a2f3c275405d9df2085c7458ef90422087c7598c051e69005e07381b9078a08a45e780e3002e3cc42058d2f0962099477c813f1ff608cc78f8f2506221f8c6f88da5098e05dc02e87fc86230c442d64265865a008c015826525bd02ae11480aa8907180c43c4223844602aa23ac9a70a4e26ba0c1c57102fb060c0be817918f9060e64681831ab111560018a90889b1b2c165869287f30f7446e43a58fd2221c1d6430d8e5a0e94186879106150a4e32781ff1ef20c3c14983f90172089a215d0230c021c4a214c4a1005d107e1c681c28833191c315871d227110562918aac83d31cd40f44401885210ac39b43d5878a3e2a134c497059e1a4a0d8c37b1f56) (ReplayFast.packedGroup 6 0xa8c3d985c88023187c2bc836b04761bc4008924f0fa62bf43d18293104d004630f857906d608ec15c86f102be0e1c1c580d91f6620ac1a98427084a108c03880eb029a1df43e3801111d203dc10d803280230ae41b5823b1f660d4c0af80eb029a1df43e381c90022237c10f8033825e0cd2008c15f01d605343be87990efe00cc10e848502ea15f4028801080e3072430f86a905c22d9c3dc844500e105d67c0815f006603ac0a6877d0f021dfc3cc87b1090a0a8c2be951500222424a3b890e81b307242bc86f1101a03647c540c382ea003ca3c80c304920c64a3290dd14e2096e2918a6c8493149419940c385a6030c0ba8bc92a3614dc01d82b9001e095c2bd86af03962acc839852510ca0c6441090dd1541072e124848d03961abc043836b057218b416986f72116501486e83fb063a1aac5288a070d820e8432a849d05f21b7480e42578a4a0c6429190dd154d092645590dd039714940c441758ab6003a061c00f0ab605d415c803b0de214dc169831921163e8439983690a82030c55e8aaf1416545486e806110ca2a8c0888aba82eb003ca8d8175037b51e44ed417585a6003c01d82b906d60c3c29b80fc82a354548418ab081fb0fec2a0947914aa282c13183a11576420c43388110706494201dc00f015a00ec07e81318a4a437454f40fd955a030c2918ac0818751e4007403b801e00ec20a80ada8f22b0201dc00f0362546c56989e51592072430f86a90af224cc1698a7b05720dac01d848709222adc0028acf00961f943db817523763e2c17082df14be170c2e283c5104607dc26080c300ed012e347869d04761e8412b825b1432025c44d81cb00cd00ee00789e52a362b4c53d947915820dac11d81c90c3e0b4c37b82790f421f4412b924f052a28641c0855b28d62adc2468005159e1af41f881f504c61a4c11a805d2979003e056880f015a00ec55b800f009629ec56486a90af22794197810d155a1224477800514be2b3c36083f107d61bdc3188fdf295603f43498a1f20f903f6164822704920fdc7bc40ad8076003c0258a7b021a02a42a68ac0815327941b5823b05722b2420a91a7092209fa025c8e1009500ee007832f021a14dc01d88e10ac223ac010807b0a46276a03dd46511c201ec55c8525152d01ee35f946506f6238435481c900f6219c57e91bb16e616ec8de8abb0a4a2a6203dc6391f7a54e4841838102620b1c3f58a592876114a01dc32f0c72003c3f8810d0a6e00ec05689d114e61aa40e480fd10ce3ef4a9c9083148a0e0405483f900f6482441c85bb24bd03f6197810d001e00ec0568a7313a22bf48dd85bb237a1f9a056c0fd0a9a02b207ed09310d60d2a056c38d05a6523c1aa868706d21f6420e403b801e0cbc08685370082219c432886315fa1fe47c780fd00761ac424480ad291e02c622789dc815b274453984b91f6e46ec52283e90b7650bc3f3404186965454537403b821a203c020401f84da16ca007c32f05a6043429b88f30162003c01d8bc907f2244c4318f8f003e0106536948f13ad00ee00788f3065e043429b82d300762f241fc403b8076010404f934c808314dc058800f1226218c7c788650ff21fd4357803b09f61aac25286f111e618b419782d3021a546c2b0878f06563ee45cc80fd1f5a40741598c0d091204442668707078a201c25a81010dbe0ebc16a80408077003c05888f30c5a0cbc086853705a60f7c0e392df00761584195865d07f21c34489836910ce218c3d18f8f01fa2dac4e8852f088e0c6405689fe80770b4c1ef800f0de202c4479862d065e043429b86bf00760fe42bd86af122621940a882b5057217342918a7082a31aac16986f72176121c34981bd0f121c340a8941a80774b7c2f787c300750fe631c840487bf1294197800f0c7202c4479810d0a6e4074a1f85bb0b9e0cac1ef83f9080b29d40cf89de87f31afc35586f10dee15ec357891310ca42ec2438b950b2a12a42538d3287bf1afc2ec85cf0b761bdc15a82b9056e247c1198a75148a139484595750dba428a195c5cf0b761aac197800f0c721bc405888f30c5a043429b87070e1a1b7436783690e32219c4328863211e1fe47c780fd0d622dac2448a750b524fdc8e9905703ca0ad49f98a4481fb29bca4789d8801f02c4479832f2a36279453d86190dea0ae41b5823b249e1f4c3e887a301fa0964556800f07be40742e7832a87bf2ab435587b713ca0b4c0e3825705be28641968061159e044455b85cd0f125492007c2d311e603f412c8aad0c5a1c3438380b113ca29ec92787d105721bd419786f7001e2e6446e86db156e106c80e811107be30347ef8ace81fb158456085230a4a2ab454f83f90b7102c647980b101fa012e560852300962ab207ec62d11e6043406480a881630434054862d0162032621c8655019102b632a80ac816304341c68337015218b437b856114e219540478525016203f4217823f0c1d0cbe19788f3065e0b4c086951b13c22b4c29b8a772382523c849886b0807244c5658b9b0c6a1c62197c10d2a3627844918ad3158a15e4354861f0392100c53b91c105720dac11d948f10761f4c3e883fd15fa1e8c3db8b571f16447caa3889305c203b4255840d043a0cbc3a5440391c2519455e83ff8a4a2a6a1fec1c90c3e1aa411d836b05721f4c3e88afd0f461edc7c5911f2a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x186002810d0076150c169951b071a523c849886b0696100a02ed51b0076001408688f304b2012e5388389178a2af201fc03b000a0434479934d06d21a041f7403b80222b0420a8011158204c40088ac1080e2b24354857900222b044f28933000a0434a328fa114f60da415c823b0152469c55b87d304fa2bf41fe91ba8023002ca144005800a02b400281bd0016004490a800b007600141b58011007e546c15c82d3121e242c5578265157a1ac4a339515113a2954abd8a0b0d822ae41d080fd03123e641ee861103aa2d84191403faa3651dc05e8abd28ce2952008c005002251dc01d836b0016546c55e946714aa045ca8781ef14163a3455d4011800a0044a3c8aae80231ac401d800b000a14fc04382d32a3600fc02580110c720c3a025c4870912146c551403f8af215ec01f852f03124a2c5058ab900c22aea01fc57b0af2281c5528061154d0046005803b000a14fc35882b90dea004418c9479087500469458aa30e261aac8a440058096546c002803b001614ec00889e1007e277c03888650252276406786b1091a02c201fc0050096004429d803b0d5e420c43288eb13b21234292844f13aa43744ee4011800a14ec025951b0076002c1b5803f00222b2c02e951b0a762acc24680692a362acc29d81cb158901a615c86a90639004601f803b06d608ec002853b0096546c15c86f500160b4c2d180c315661ac42468213141e193c5cd8ac50af21aa40e48011169a11645ab874f0f420f1452d87b50e8e0e8404b80688187546c02ec0bd07f6296a01fc03b06d6546c002800b28ce017401f80c2819f14948b381888187017401d836b000a519c29d804b0016114448d8a59017a0544abd825715850176002803b057214ec1b58639047615ec841886710c652e47c7851106a5012e002850d00760ae4a8d852313ae2aa4a61836b28ce15045288a0704c6543c5538aa100a2072c552403f857214ec1b5854105a62f24074803f01d6093c4fb403f902a098c0764005aa36279401d834900160b4c37b8ad3082a00fc56480c314be033c14a8a190caa02fc0028ab71756236c089805d038251aa002c9e515a62b240e4861906d61bd4169848d0d7200143828459159e012ca5740cf86d608ec37a88e9223e16ec2de87a1159e09e48de84870e0a2ada061c9e515920724569850d05a602f455b8265091a0014567826303ee286415581e31cf500fe0988414807700ec0d88a7a807700ec06788f30076002c01f80cf0a4a29ac037d0dd04b500fe01f8a71251629ac90a852f14d900fe470837b20aa507ca328895157a29543468727152a18e435982fe807700ec03780c311c241544ed803f14a9030ea3c8a7080df00ec29f806f039e29c2037c6a90b0e23841bd905516fe507c44a8255157a099452a915114164afc55d403b801614ec16981b100760da43ec83ee807706c4037852314da546c53b805114ea1aa4378803b01ee0adc35981088077003c4339515017a29ba007c1c915fa1e8c8dd84470b7648244ff400b801e002c01d806f8362274201dc00f0076030c00580d920aa01bca8d8a7680df003c01d80c30016036482a8537019e51e4538863900a229d413189ff04720a5c10c8a6b1f420da4037879f1f0254540a640d98a6e033c06c803f148a238452a403f807e03e44709465152903e635986f114d629c484594771f4a1ccc537848714ee210ca8a403f8d660adc30f86a90de200fc53894772a3629bc53b852f2a2a0a1c536403f91c20deca0f8895157a1c9c01f40d98a6e033c07b80d90a4604bc29280f8829b156c537412f8d660adc35486f1211651943998a6d14ee0426143905881f329ac1b18a0481ef06c452240d98c8208e40e4861f0af21bc415b86b3071e1c6c291886710ca21ac57e87ed104e1ef422d859123763e2c1db8303091e10341e587df0802079c0db40cf836229ca019c529152d002e007803b0186002c067803301b214dc7d0836921160fec15c85410e66156c07480eb01da098c2288acb123655ec0a840ed9412229450788a92af65252075c8d114b623544dd8a5281d328341bc8a5681b314dc7d08369211608ec15c87330b4615ec31e908308a2219c431908f1f1e54c41a9957b158a1444a5c40338a6e00ec06780c3001e03642d1908308a2219c84795312af600ca06cc5370076002c7d08369019e0fec15c8541001e51e455d8a5504c6282a067c00f037a030c4ee86a90572003c01d80cf0766156c4ec40cf8076002c845873313c20ae47d083690a6e15044e2800f13be01c44318f8f04c62734808823701d1002e007800b13aa14940de4071aa2a425c17389d9139a04244e2400b8572003c01d80c30a6e08ec1b5800b152e546c56294670a82295c50683790c4a420c43383e7006751e455c400b86d608ec15c803b0a6e1aa430f81c90066168c3578451010e0144934880d0f3e1ed48dd8747223e551c44982e10b7e1704067812f0f5a01c43a4800b070e010c85740518d5e2dcc73890728067003c01d80110ab60c62008c1c90d5215e41b5823b05721bc400886390c8201441c3871100661ee43c5889305c203b409780710f421f948dd91a1043e03e4910833480e3072430f911f2a8e431a019c1c90c3e2bf43d18033237501460e4861f06d608ec41d924f0fa62bf43d180339f16447caa383c7043a) (ReplayFast.packedGroup 6 0x145204019a8f201c403480050da61bec21c801900e250a42a98735260e195c36f84eb0066043436e835706b2014c44287a5093e1574313928507ca00e447288cd27f100e62348073267a0c2497e813f00721b14224820c80e710243f0807900fa2bbc0d78309025a1d1406380f3089211dc10a8b7480e300141bf801880df1a8407882cd04cd01a6036955b054e406c21e843f006b0b3c0174019803250a40218557006a055a021c0050e69006600c843d093e147a00cc0430cd6199437d80190872183a00cc019008601bc37d8227110a1284017823f00d101be33586650df610fc307824300d320740ab4043800a006439886dd09e64e7459f804300de01a418483af0c920a34466815680d31cc49ce86fb0da601c446286ff09d601a2038c3410df60d8484e83470f2e21ec18385cc80df0434021c6dd0aaa010a033cf170ade3c62021c57f0a39006636e8019008615fc07d40438eb6199411784390bd9006636e801915de010c0408156808712842bf851e803301c400c804300de019c335880680cf1924171922b05164a141128be900cd01c6021873100e1019e0e292fd027e055a00cc00500de010c4468649167e2bbc39886fb0da61b7416888850d4208cc24f80670b3600bc30792970cd60064038d37b0759006684e80b90116429c00c4043800a01bc59f8aef0e62195c37d86d30dbe1b741d5824d1e2e3c7478c80711d9a035c03982d1110a20bc24f868b1b42010c095864710020b8c1f0859d05123c52039caef0eb600b4012864710020b8c05283e1250a0062038c75b27bd01be3ad86dd09e608bc03887d500dd01c600286dd09e644fc09d8aef01022cfc39886fb0dbe12844428bd30c1a17ec1378271033a429c78b82051e3101be117875b0df60b44442849f005e090c154406980d201bc0b9817f1b9501be71e81671bd901a678d8def02ca3902033c3c109420a3a030c005157d017600283c280a3001410b404b800a2ad201fc0050f0d00de63b8f6a8023001439a8036801f18ac32391390fe61062002c03f001e0044002804b145e5374554404baa3623ac5594011807e003c008804b27fe000c207404b800a28c44758a2e807f00fc9ff852300220014519403f8a4600442978a94801f0014008800f007e28cc2918a2e807f003c9ff84c30022534c39684430631003e0028011001e060ca6e8a32801f003c025803f000a1cbc1868a388097000ca6994dd0e5a2b4a007c6b10a720014261800f0a4a06247d093ff21ba0da41bd89c9146a28ac38b861f04760fec3408863144e04347c783510a2216047c389f304c628da007c005001e012c4f9838b07260e3c515810d20aa289a025c381000653747fc8272801f1c3c261800f0a4a0c62007c6550e1e001437b863127fe10bc1f9808f1456003c3078387047e289c03383310d6e00ba020c1630ade1594775400f810a003c01fc005147900ee34886d905d500ce2a68b0a804304f443f401180420014a148555002200cc12c8a2e806700140088a3d285215544708a2b25723e6c0c385370a1a28c427e84a5139208ec51e86b1117622dca8d8a39006618e4a8a8619063221944318fa10ff23e3c1b4900d20ae54f41a686850206051c15e83b5290500467cd93ff272a0c64314801115a6000c2978aac80233e6ca14855511c24e543148011075a0df446093ff0632061c19b852f04b22a845548a5108fa04146d340338a5e28ba008c37d2359003e1c68a2a8017210416582c904cd0016002872d2116453c0058a970a4a00ca005c0050e5a002c84585e90862001439686bb001617a444c83810e160dec845807307e9002e002872d0d76002c007801100664f6ca3e820f13b500ce39693db1571004600580110a462a9200ac14f0219004600780050e5a422c35d947d070201cc00a400f801e004200ac9d50a52275a008c00500421cb400880150011008639693da802b29c414288950e4d00460088a71050a225415540118e5a422c470951b14d6069c155400f80160014396908b001e00cc552400f800a1cb48458011002a42648b185370c9615e4354800f152229ac8e1839f149e043415b89fb152613f406a40158a462a9a008c6f300160014396908b001e2a4454b8a6b0d56122c1bd8285112a0d7c5028a9b1146293a007c50d04b614a4010400b823200160059429002200ec002810d002a422ca328733001e2af45e38a70801f3e841b4908b0e665194008803f0076001408685490d0229dc539852300a229b409783f9148a003c43388eb00810056002810d0076012c2a480150c7200440cf83ef00961494002810d007600fc00880150096152403d81888097005432b803f0076001408682d3152a0ba42a1804b10ce41645c68a55288e229a025c005021a00ec2a18011007e2ae40288abb0d7a095431c800b05a61bdc57e8811234252ec551959d11d6511c0fa88030422078c6c14015802200fc01d8005021a012c487890b157a2ae42a18895035229c400a8aba8097546c1ff40118076001408680110096276a01fc03b000a0434005803f0096276c4708259269a27444eb836905720e3435585e71f462762025c52513aa51947d088f913a100fe01d8005021a00fca328fa106d2012c340806e809700fca32951b00760014086804b007e002c945403f807e017403088f30799)) (q (ReplayFast.packedGroup 6 0x92c00e4025804a0072070c0e10039028632b80a0801f003c00e42938cae0c4213bc2770039091e123801c837306e400e41d983b20072147c29f003902de05b801c82c7195c0b141f183e200720eec1dd00390a3647b801c8517241400e428985f60072143c29900390116022801c850b0c4c00e4281a0de00720c3c187003909fea1b801c84fb0b8c00e427b8f4a007213cc5ed003909ce22e801c84e316dc00e426fab1a0072136c877003909a6931801c84b752fc00e40e781ce007212cc315003904ce099801c84af09ec00e40b58cae02d2118c2310039034e069801c84a30c6c00e424f86420072126c31700390926aa8801c848742c400e41ed83da00720b4c16900390906501801c847f22f400e42399192007201ec03d003908be99f801c8027004c00e422b91160072114d5430039089e83a801c844b333400e421fa7d60072104c20900390876469801c8437515400e4219a0e2007210bc7ff003908563f7801c8423492400e420fa5060072029c05300390836885801c840b423400e41fd8b3600720fdc7bf003907de884801c83eb3e2400e41eb8e8600720f4d0ef0039079e89c801c83ab1bb400e41c58bae0072021c657008506de2e8801c834b1cc400e41a38cda00720c4c66b0039060e333801c82df198c00e41218c92007208fc64700390426322801c820b190c00e40d18c560072060c627003902be2ef801c813b177400e40638ce60072020c6770039008e01180c6806b450407081ad0305008e29385310a66282c5039079140900561668034800f005401180c7000e14cc5024023820a04ac003c0070aa64a2a003c02323460074003839d0d7604b4078955b00c60a82011c015074e031a00ac01504be0aaa00ac01d002a05bc12f80230e46010494580ae808301041b940918a62275a020c533021100c60c086928047005435d9471003a097c0574015803a05bc00a802300621c8c020815f0e46001c9828091059a0b3c0d140918dfa0342018c16f00461c8c00a847f002a057c12f81eb002a057c0c4816f00461c8c35d86fd02ae0d5c40184e708e1008e00a8031013a00c40c4801502be097c1289309023e048403a8022806300540af825f0d761bf400e8031255e036c048855928e2194435a80c1000e17ec0d7901b00fa417c0db4031831200540af8031261247820b7d00f04be154c0b7401f8d22007a0c3c64709dd039e21780e682670b34099414ba39a0712073c62b034901be2ad80e6803b07d40fb8abd003a01bc0a5815f157a079c1a7414b861e0432082c55320cd01be35d806e803b07a4554814b003a0bcc1878479157a0eb40c3804303ce007455980a785e6041472680a71bed022e2809240803b07a40fd8abd28ee296c55486cd003a153c9f681890a9e1bec0ea92d2803b0434423808b106228e4569801d14ed07ee55e8ab303ee53dc0fb8a5b03f6061c569854b09261bec0fe82c7108107f60458a77238205ec2b38a3883f7124c04587dd030e28e442082c714ee41e454d862128be518c50741f783d22aa20fac527011507be0c4804302dd07a6298808a83cf3e6c55e41e3865a13ec5b841d5879e0ea20e7c2bf0d82159c19e8487099e0c9a06ac6b101a9072e360923d23560bbc41f4023804603020cdc19b297d03760c180dd0b6d072603980eb039203ca0e2d41f27d24ebc1cd955b0d22090457f86fd289608ac80c86690aba0a9487941779c1605dc6e241c189ae11ca0dec52f007104ee09d80a8836f10d408c419981c6036c22e41118de214fc0888b96824b3ee40cc400d8dfa18149d8800d024905ce0b986e70bae010a0d8c6f90e621efc315842f062506a60018050834f2d8c17241a18df60cec16b419f84520c9a0cccb99055104162618105170505ee2f2886306da06648448f9282df02842938310817314ec29f80b8813b02740b7817b1b9106260c484a5073201a4096417b813a05bc0bd8c9683130e6415680691546149c01c41838b6e0abc33741758a4e14c455140e186ee03820b9c6e900321b8a0b3c3772359024e0b380932a91059e060906f0c1a55220b2c1db025d028608482fc812b0a040d0810c804b0eb442783b08033025436e80a1003207ec012851d251605549f1857e80330064100801901421cc419e81650aaa0eb20b2c5550dbe006404a80a10e620cf4853846a81431b7c02180950aa60b6a000c6fb0852000204ac4390df600641a2947906861b4c36e8095005a009491480010d420d140d78079004a00a4050803f08c207f450f40958a3e51e400c8345118a4254050833d0da61b74250849f005e02542d284f30486010c1d49470800b00141344163800a07a20a8c00509f105360028328827700148624139800a1bba098c005027104be0028b3e825b0014182412b800a0ce2057c005015d04a600286d48233001456b4113800a446a084c0052261040e0028af281fb001457540fb800a288a07cc005218103de00290be81e7001456340ed800a249a075c00513c503a60028a9c81b3001449540d7800a297206ac00514c9033e0028a20818f001450840c3800a27d205cc00515c502c60028aec815b001456640a9800a29e204bc005151d023e0028ad4811700145684087800a2bc2042c00506fd02060028a2880f700145214073800a28ea038c00515cd00e60028aaa8067) (ReplayFast.packedGroup 6 0x3a45198297041a2aec09a90832a1e099209ac06110c61cfc07acf9713b503a60308a7102560dbc4ed80e910c61cfc8f887cd1546084455c40e994e22b04074868914aa410484b8abb0a6e464413240e99582083419e8abb01ea099484140d9a39a0834056863d015203a406c9041210617c41c6853700960434110940881b30364106845105a6218cabd8f8f01e6523c927803d021a0e0424e40e981520b4c097820d01b2114408e80612af61a04079810d007a0e8424e406985a608341968019067e0d042288135023a0364056806110ca218c2bd86af1f1e01a407482b9249e55ec410838101e600e40fe803d07b6095c1404069853201a209ac20d026a473407441359f2e21547c0885b0f6e0dc415c88d71126071c01e8ac3249a095208ec0ad249a0182074ca710a4e02a2041c08f010617a401f40b5809613f401c408380c201a62928008807714940304009825600fc00485e9153d0026074803b00120434034808313aa28142a1939f02ce28b2041c0090e1e01a4086803b01d227545028543273e45b451640698012043401d80e901062754527874d10c61cfc7cb94351459002608e88630e7e03a4004814701690026004803b029601a41cb811f06ee0b048a08207244e1834aaf819b03d63f940fe8b9e823b00ec0348397070200240a58023023a4124820853f14c208145494069807600240a5870f026a01a438a853720da215c0a24135826a059401d800902963fd4011416580761acc3588177149d04d6074803b2316218c39f81470076462c05a411d807600240a591af004502d6074811d11b22752034c0e90076462c08e80090296008c320870f0e2a28b436b906d0d4a5554549400980d20434095817901d2002405a86150a8604d45278165274104d60748009016a020c44f813482f300ec100812a816b1a8c22a85c68107473401d40098076020c004810d0722227c8e68a4e801300ec041838101d218e48c5811d02f22a44351956110aa3e04004906d15261ac4295842b15290026004803b01060e0405a93af0d2203a48c5811d02f22a44351956110ba2044aad8615052a4dfc13a85bb2782457427b881882f3020c1c0803b2ab60ac43c680b515fe099c09540b581061c3c38a408381060434034c03b0e1e010c034812a80131c3c021803b00124064a63406980d20e6c05a94c70011051e3528a2c826b03a408e820a8107150ca9c88630e7e04d4548800301d228b404187da826b03a401d81470a6e05e4086852b0a962a4c54a813503e505e629b80e90d4600ec0bc8a950bfa4f741b49367149d05e629580e882ef41b4549414781d21a8c01d852b04160da40ed8a94828b2a4c2a28a94807700fc01d800b025500ee5278a6b01d200ec5c88a2c8077051401f812b2482124c01d823d260d05164ea8a6b028a293c1c380e9057614dca4c8a91242a04aa0a2ca4f06d20fea08eca2d010603a2065c1d7045d026e43783990ac1006e068810d0136032c012801a8227154ca14410b8c1a17eca48860a810f04340898086801f0344107800e816f06dc0204095843215640d2823f0362003a02fc09500be027629380d6812b053c85283e306920ea40d885251525024e05b809d04ad017e246814f021a0524807853707c60e0415d85170f761fdc8e281e30a8d01262a9821880530434024809501b60474a2281af1f8a010c03e805f03461b3c0e281b702de060c08586950d3a06e493d809300c600a2049c4f108ca25ca014c69d0d2a036c897809308de17d426984370052128a085c51b27b2018c25e82490231018e7f2846f02d2073202fc0db035e01f408e80431f8a5114a0d927b00c6017c0a2810b214d018e06d8fc5288a48fc28d847b257612f408c80d1085e4f444398062828b48fc9ec851b13723ce4086856f0ad50476086811d1bee36b40bc8f42823b05dc0bf8ba91bed042e80d86030c1a11ba024c17d009103f6008805081db006409540878a7a021a050c0a101da473402840ed814203b48e680fc81db0284424808f0c7203b405691cd03520472076c0a11092023c0af80ed0216467c0a6410b97b2072a076c0a11092023c1c080ed0cfa169a076c0eb0142212404780d901da0e041ca80a9035200e429180612082218c7c7857b0c72219ca5c823b02be0ed4085953f069a051c0a282bd0e7606f4216410b81421954075857b072a02a4424808f0c720e0482088672972108415f83690cfa06847cf8283021504764248f7903fe047437d812c823b0fa404780a9071a04b4423804b2ae6152c35888650ff2073a07ec011021a06a401c80a11092023c31c950f04c6012c07e84890a7e1c4c43287f90d8d0086010819c80230a8400881c3008614c4001811c838700440e182a1021a0e6c02181a9019900460e1810d00220e6c0544011854200420e1c3490542010c08681c3002206a4152937b055300e4030852901d10a961a482a1008604340d480ef0259070e15081c300060a8e2988aac838718e41c081c300060242150c137021901b637d806d042d0a7e34c8560853303441f94281981a4b7c140405f8772017c3744297958229c45c88a5482cb0da40b2401d8ed6007201ac0350039001e32b800683df195c0f740118cae00420cdc19b0039037606e801c8297052c00e4199833200720d8c1b10039024e049801c8497))) (q (q (ReplayFast.packedGroup 6 0x130406983bb001209dc30e82370fd9025e00180e900c22ae455d8a0b1886295415f8f7e812b000c0db81c50b76025c2938094812f000c0748061157228cc55d85d51416186c31e86af0f9e310c5388a550dfa0b1c14d80a10cf2236c29894c2812b03cc075807309ea0472049c003049101ae293806a80db000ca7b842f049208a411383d104c64c6c0234057800601b2024c6b301a9001e0ae805701460c7c003403f81ee012401f406586820cfc049806507ae0922049c0a30435023e0058537017a018a00ac37500d5003e00780148037003c00d4087801e021a046c00f053d022600782968103003c0b94075801e04ea035c00f1581018e007826480bf003c1d2405b801e049a02ac00f1201013600781388093003c0984047801e2fb2022c00f0759010e0078560807f003c04b4035801e023a014c00f155900962b3923d24160cf436080d102be04840c282f90246126c0b6887b02e1008e08b833d0896011c0e283ec803b047c13481dd117e07ac0db94690499003e00182190ab2003a000c0030492000c000825117323ee408f842f04f2003c00e841b0a1604f401280288003000c1288b99001e15840008022804b000c06880250a320ebc34b85688063007ca3c801f02323ee45cc8003023e0944018803f03fa00f40e283d9048602ac3688043006a11a497494d70339010e001842f008341340f4403f800610bc01a85b1049500d6001842f04a2003c5f68124806310bc6178169032e096a00fcb990006003c00f800904a2000401185610041008e217800301a2047c37d8873049255f49e64001885e09440688b99023e07f401e83d304861b4401085610ec209ec13f805b011a06ec00040218366085200fc441007d007636f80030dc209bc00e824b007d003e00781fa803b050c9894011825a000c21980110282055a008c50b0836092a007c14f003e003c008801d0751007e00780030d7606940088109003e0a3c37180750125007e0018049034a0d9c12f809500120bd402f8109003e2a8c29a80030092018200fc5090a0e095c0498040801f000c0d2800f06ce0142007c011000606940a780490752003c95d81070d760034373401d80060694024839d001e0b041bb93e504e20d92008c00300920e8c0d28010801f04b4006800f0ac20b6a007c003034a089404a818a801b1bf4001800f03f6018c0218003001e556c00e86d101e2008400f800c804301ac0689289048d007e00e85070dfa1b4400782b10d26181407886df0db6556c001918b046a06b40a5811f0dfa2d0c146815b02660d6c0c4910f003e011200ec6db001e000c0a581fb023e2e647dc8125049a00340d58bf5167208c41c2824e801b1b4437e815702aa2c340068020801f000c08f86fd00aa052c040800f0da21b7ca7c80230012007406081fd007a00c45cc8777011100c637e87410266055a011c6fd0006094410b812506ba00c200ec00f0dbe53e4220805500060e5c00e8022801f01541cb8003003a052c01a800f009a0024011c0230a4a024614d80608047002404c809b013a1aa430e80910006052c011872500750276079852d1571026e039852d1465026604e8a5481231494560408180aa064c001818f03d204aa022c04503c1015637e800300aa0694031c56103e204aa02ac003023e1bf41218055043208740c380091372018c450811f161a52d41394063823e2c64115806280ab000c02a8561012a020408f8243161a1b0c004809b23021124086408182aa015600181410f1e425498280b7077e0a1a026c003023e090a021c00302960046008800f001100565608527011d0046220812a800f013404040038006020c04880070086004400a843320f2076c94582a70ce20da429b83810736082c0b140158122010c0088007026e020c00186151582276c31c809914aa1acc14d8a330d4a3e5c8af885d12022bf402a93af15fe0054a028ab916e646ec55d85bb0c9e007a008c15f0022462a04cc091239a07ba021c091000e010c04c8091000e020c00180fd086641e40ed928b054e19c41b485370702082c15140fd813204340488007026e000c56089db14660a4c7cb88551f0217ac8e68a5481330244003916d02ce02460018115035202440898003013204540288145108e06a431c8147083e043407e810e828b000c04c8115035218e40a3814513ae329c52841458a62000a04cc099022a000c0d482a2822b02640214113828a026609b8113121e1be40a380830006185404c84a502d648ec32881151572074c4ed4147828e03340014147826e1c045384145808606a409641378a4e000a050c891155d020e0958701007d001629980088007000c00481bd0e0200ea001c1370096020c047951510ca1ac4378800500c21234096800321ba01cc079845b0142035a002c1370096020c047951510ca1fe429f86b120f200e482b80ef021a0014050c0830086028209bcf9b01ea018209ac523007104a6294800881eb03d4475803881eb1434094408381060266089812c8107001c05480eb0476000c09780730572026438780830226018409b90dd021a03cc8d387d315fa0f5426040e9834a2b0403080e9021a04d443180f514e20e341de89da81eb069456080e9021a04d4431873f01ea50d451940f581ea018209ac5432372420c52a820d157503a60308ac10296) (ReplayFast.packedGroup 6 0x360028061000f3e6c00040058a4e02a4009812f0d0100060098005001a001c08680170002011402580a905ee1a040398369235900060018005001a004c003810d029a005c0088001008602e45eb804b015200ec17b8195001201cc01280d68023000c0008007008600a41458008800f007c0068085000e055c00f800d0002004c00280b9025e00440c98f2f0ade3ca2008c003001a007c0978007000a002c0088001001e019c026885f00ca03b2003c0030002001c00e812a800f000c00381eb04560414015801f001a021401384630046064c0ab4023800600340028075025e02140058023178606240df860e800f000c0068005005601d400f8085004e004400585070a121b7c3688001001e00a40048211023e0934217824903ba416c7f2825b033606440cb8261000d00ae001800b0002003c00885090a0e095c126800900530014000803a804f000c005800100460624a55812a8047000c000800b001e0934095401f8006000400880050076002406980030022002c000800f000a00ec004801f0da2008c0ef82508047000c03b80d30146164c14e401f8976417c909951f247e069c14882350369005e000800500c1003600180050002003437e80110076002406882172956091416e40058006004400580010026149c0028063155e03a450589db0d62190438988630e7e3e5c519837702c206048a04005800a149c000836f0006004400582110a4e0004009800301d2282c5388d7f1571005600180e90029004609680018006002c008800920f210cc00c86fb01de000410b821b0146147c104868f0102042a008c533012a00a4008809900ae0212008c01101260262008c003001600443608029094a006400b80231f4a082434e849f005e0a2401e808111fe449c00f4023894a002c00c802700462b62013c00b094a006400886c1004e00ac01b80808057510492d941a804f000c98c822b0016006400b86fb0466247c03c807d00fe4f3c1f28027005600b401a912704060e8493d80a5031a056201ac0030236047c239819f0649005e37d8221274a4a2c1f28023123d00460148035025e002c00c84a52982127c00b802f010a0264252801109b100d60058019094a530424f8017005e00a41298381008e0024a3c80350219011e00184330495005e00194c10d1e129400580190df607f401e802301020f645fa80170376085a01bcbef003d00d629980130a86012438b886710ca2bf43fc80350392468201aca57097201c2014c4a5005202647d280030016006424f8249005f28949e6923e8053000c252800b00320714065852f00120f647d284a1247e097402c4023800607140fe849f27e248fa00bc4a122ca09740aa4013806a004c004801720f201aa00bc0350a6200a2009c5330069002e0058013000614cc00480d1019208a2009c003001604ac0ba88eb0452089c2178249036e3f94023400b805e000c005801309f6034411381f5015e08d4185400b800607540058017044e087407381c5008623ac2d88092802f005c475800b0551005e0058043010e004c27d80368027000c009800b0046021c609821d0255004e00580610046010c00984d70006075428080e7025200e2009c01300a20c2a009c0230016010c1858023002601cc005801680a3000c08f807901c6036c06f8f6904fa079c30b83c90011005e0018fc51e1a352c16c801702a6086c8bd81188047004c005805d00da008c40a950f20da00d403080730152031c056853b0d5e04bc109402380da008c0288013001600d4030807301ae14ec29182b70072124403780ad1226017c432406d8046012a02ec0230ab6012a028c04d0062012a026c003007e052c0264031a0da543c03a40238006130c01180090062014401c806d047200fa028c00b0a460182018c0030016130c0118009085e00d429f86b100c21a0c24687fb09960fa402382288047002c01d40138046000c00980e1070200fc22581c51711008e00180350016018429d801301c202a4018811f00a2081401180ad0486035c2bd86af122603ac07982bb044621944318e0d00ba017e3de85e280a3000c08f8061006a1a0c3fd853b03aa012c01d86b1091a090400480ad044e10bc10b85bb1f3e02fc06e40318006075400980e1006a04340a6800b010e00c47348e4d008a0afc04691aa8063000c01a814d001604ac2b9822901a210bc1428f3c8027000c0098227005f002c0954013800600bc0d681ab002500be0058031021a002c030802f006a05341c9919f018d00be8c5802f1bed00c60188003035e42540cc80db03ee0a1c02185f709d2138c02f4031827e0504a7c91ab0089002e001800b006a01cc028803908723e6c02580b50062122413691ab015a035c31e8b6f021a2fbc2aa868f03da0a3a028c00b00e6080437d84930ace035c01f808b00962fbc0868045014d002e1698051012e035c0058057007202662978008812f025c00182b705e600d48ce820920f208fc025804d00720444056409780121c040de40958e0200e2017c1490151003e00780030dba06dc0e286db0b76025404b852701e602b408e863d0d5e219c4318afd211e21440f2802f025a130417683c501d6071c30f858e805f000c84781b7015a071407981030db6068c0b781830b761a5c15a82bf05860b1406b8e6d018e07440178e0d0072)) (q (ReplayFast.packedGroup 4 0x4002800720da052c29380548013149c00180e9114d00160008f9b000200144758174800b0014000800b0012211c19e82bf001e1c24175400980060014000800b007e020c7cd800f049a003404f80110ab6002412c81e9045a02ec0fc40118006002c0008005007e020c00685051f36003c126850304ae027c475842f212a00440ec822d043e1a5c00d4011800610bc08f80ff03820082006c003001600047cd800f049a1afca9282e500a600245ad846a8013000c217855b008100160008005021a00340048031009900260018017002a002c008800f001a00140868001002608142ad80c52a1e002403d812f01623a34067400980060004102801301f614ec38c88670f52006401980c30a520024126826b03d10066009853b057200e424586ab063a02b200bc01500160044007800d000a043403080d70002005c19684130269005e009853b104a21943de86b30002156c07c830102022eac09a4015801a02a2008c00528f20432006c005021a0004a3b800d000a0434009800b01ca149c00a808902f6023c0ba400d800a0434000852728ee29c2002c12f0022003400985430002002c002801914561a9400b84130199005e00181c5036e29cc53a861b05e10016008800514e1004600680050026150c000838d02f614cc004919d1465) (q (ReplayFast.packedGroup 2 0x3a45058641001a000400289db0c46002451980910d4a3e5c8af872510aa1abc52a8f81157641b402d91ae801f149c006c00700c203d40004009800a0004004800d021a41b4026400d8006004c0028001001203ac00586bf0702013c039839302a2031c03480d88013002c0098007001a0024086400d8006) (ReplayFast.packedGroup 0 0x2001435f80b30006004c003800f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31380 : (runProg 6 (evenMask 217) (s31380,get4 s31380 0) p31380).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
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
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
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
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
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
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h48 h64 h74 h77 h78 h86 h96 h103 h104 h110 h122 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31380 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z964,Z5227,Z964,Z964⟩,⟨(R u4 Z1822 4),(R (R Z6670 u64 64) u104 104),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),(R (R Z7386 u77 77) u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4120,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1169,Z5549,Z1169,Z1169⟩,⟨(R u48 Z2047 48),Z6910,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2921 57),Z7513,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z493,(R (R Z4430 u32 32) u96 96),Z493,Z493⟩,⟨Z1364,Z6044,Z1364,Z1364⟩,⟨(R u124 Z2271 124),(R Z7077 u74 74),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u46 Z3177 46),(R Z7706 u104 104),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨Z722,Z4688,Z722,Z722⟩,⟨Z1553,Z6370,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7209 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3792,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),Z5290,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,(R Z6737 u74 74),Z1871,Z1871⟩,⟨(R u53 Z2761 53),Z7423,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4192,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1205,(R (R Z5608 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u121 Z2128 121),(R Z6945 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2951 57),(R Z7566 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z545,(R (R Z4454 u32 32) u96 96),Z545,Z545⟩,⟨Z1388,(R (R Z6146 u74 74) u104 104),Z1388,Z1388⟩,⟨(R Z2347 u77 77),(R (R Z7117 u64 64) u74 74),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3245,Z7743,Z3245,Z3245⟩⟩,⟨⟨(R Z754 u77 77),(R (R Z4979 u32 32) u96 96),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1596,Z6432,Z1596,Z1596⟩,⟨(R Z2611 u122 122),Z7248,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3833,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),Z5380,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,Z6820,Z1924,Z1924⟩,⟨(R u53 Z2821 53),Z7450,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z328,Z4274,Z328,Z328⟩,⟨(R u121 Z1268 121),(R (R Z5631 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),Z6992,(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7632 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4490,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u124 Z1430 124),Z6224,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u48 Z2408 48),(R (R Z7158 u74 74) u104 104),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3337,(R Z7790 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z851 65),Z5053,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R Z6532 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2670,(R Z7286 u64 64),Z2670,Z2670⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3881,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1134,Z5449,Z1134,Z1134⟩,⟨(R (R Z1976 u104 104) u110 110),Z6876,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R Z2883 u64 64),Z7480,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4352,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1313,Z5766,Z1313,Z1313⟩,⟨Z2225,(R (R Z7047 u74 74) u104 104),Z2225,Z2225⟩,⟨(R u124 Z3098 124),(R Z7672 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z706,Z4586,Z706,Z706⟩,⟨(R Z1496 u77 77),Z6322,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R Z2450 u112 112),(R Z7186 u77 77),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3390,(R Z7831 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R Z915 u86 86),(R (R (R Z5123 u32 32) u86 86) u96 96),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1761,Z6610,Z1761,Z1761⟩,⟨Z2715,(R (R Z7337 u77 77) u104 104),Z2715,Z2715⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,(R (R Z5238 u32 32) u96 96),Z969,Z969⟩,⟨(R u4 Z1831 4),Z6682,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),(R Z7395 u77 77),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4140 u32 32) u86 86) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1176,Z5560,Z1176,Z1176⟩,⟨(R u57 Z2086 57),(R Z6917 u77 77),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2929 57),Z7522,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z515,(R (R Z4435 u32 32) u96 96),Z515,Z515⟩,⟨Z1372,(R Z6080 u104 104),Z1372,Z1372⟩,⟨(R u124 Z2284 124),(R Z7087 u74 74),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R Z3206 u122 122),(R Z7721 u104 104),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z736,Z4716,Z736,Z736⟩,⟨Z1567,Z6382,Z1567,Z1567⟩,⟨Z2576,Z7220,Z2576,Z2576⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),Z5325,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1888 53),Z6752,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2781 117),(R Z7428 u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z302,(R (R Z4203 u32 32) u96 96),Z302,Z302⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5613 u32 32) u96 96),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u46 Z2143 46),Z6959,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z2955 57),Z7576,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4462 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1392,(R Z6162 u74 74),Z1392,Z1392⟩,⟨(R u46 Z2353 46),(R Z7128 u74 74),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3260,(R Z7756 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4985 u32 32) u96 96),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R Z1600 u96 96),Z6462,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2635,Z7262,Z2635,Z2635⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3840,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1070 u86 86),Z5427,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u46 Z1935 46),(R Z6828 u64 64),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2836 117),Z7458,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4290,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1276 121),(R (R Z5642 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R Z7015 u64 64),Z2207,Z2207⟩,⟨(R u121 Z3039 121),Z7641,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z615,Z4500,Z615,Z615⟩,⟨Z1447,(R (R Z6270 u77 77) u104 104),Z1447,Z1447⟩,⟨Z2417,(R Z7165 u74 74),Z2417,Z2417⟩,⟨Z3353,(R Z7805 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z882,(R (R (R Z5075 u32 32) u86 86) u96 96),Z882,Z882⟩,⟨Z1729,(R Z6548 u104 104),Z1729,Z1729⟩,⟨(R Z2691 u60 60),(R Z7295 u77 77),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3885,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1151,Z5508,Z1151,Z1151⟩,⟨(R u103 Z2021 103),(R (R Z6885 u74 74) u77 77),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2898,(R Z7487 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4372 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1336 u122 122),Z5806,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2232,(R (R Z7052 u64 64) u74 74),Z2232,Z2232⟩,⟨(R u124 (R Z3102 u122 122) 124),(R (R Z7677 u64 64) u104 104),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨Z710,Z4616,Z710,Z710⟩,⟨Z1500,Z6332,Z1500,Z1500⟩,⟨(R u48 Z2459 48),Z7191,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3417,(R (R Z7836 u64 64) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z935,(R Z5149 u86 86),Z935,Z935⟩,⟨Z1765,(R Z6626 u64 64),Z1765,Z1765⟩,⟨(R u53 Z2728 53),(R (R Z7347 u77 77) u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R (R Z5245 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),Z6704,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,(R Z7405 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z213 65),(R Z4154 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1180,(R (R Z5588 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u121 Z2112 121),(R (R Z6926 u77 77) u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2938 121),(R Z7545 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z531,(R (R Z4440 u32 32) u96 96),Z531,Z531⟩,⟨Z1376,(R Z6098 u64 64),Z1376,Z1376⟩,⟨(R u46 Z2304 46),(R (R Z7101 u74 74) u104 104),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3229,(R Z7731 u64 64),Z3229,Z3229⟩⟩,⟨⟨Z740,(R (R Z4924 u32 32) u96 96),Z740,Z740⟩,⟨Z1572,Z6410,Z1572,Z1572⟩,⟨Z2585,Z7230,Z2585,Z2585⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3809,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5343 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),(R Z6767 u77 77),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2787 117),(R Z7433 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z307 u39 39),Z4236,(R Z307 u39 39),(R Z307 u39 39)⟩,⟨(R Z1233 u96 96),(R (R Z5620 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2151,Z6974,Z2151,Z2151⟩,⟨(R u57 Z3011 57),(R Z7587 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4466 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1415 u32 32),Z6174,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u48 (R u46 Z2360 46) 48),(R (R Z7139 u74 74) u104 104),(R u48 (R u46 Z2360 46) 48),(R u48 (R u46 Z2360 46) 48)⟩,⟨(R u124 Z3295 124),(R Z7762 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z811,(R (R Z4990 u32 32) u96 96),Z811,Z811⟩,⟨(R Z1604 u96 96),(R Z6492 u64 64),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2659,(R Z7271 u64 64),Z2659,Z2659⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3866,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1090,(R (R Z5433 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1947,Z6839,Z1947,Z1947⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7466,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4317 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1282,(R (R Z5648 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2216,(R Z7025 u104 104),Z2216,Z2216⟩,⟨(R u124 Z3084 124),(R Z7651 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z623 u14 14),Z4560,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1471,Z6298,Z1471,Z1471⟩,⟨Z2440,(R (R Z7172 u64 64) u74 74),Z2440,Z2440⟩,⟨Z3372,(R Z7811 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z890,(R (R (R Z5102 u32 32) u86 86) u96 96),Z890,Z890⟩,⟨Z1743,Z6570,Z1743,Z1743⟩,⟨(R u124 Z2697 124),(R (R Z7301 u77 77) u104 104),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4071 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1158,(R (R Z5513 u32 32) u96 96),Z1158,Z1158⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6899 u74 74),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2907,(R Z7500 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z427 65),Z4390,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1340 u74 74) u122 122),Z5837,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2237,(R (R Z7059 u74 74) u77 77),Z2237,Z2237⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7686 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z714,Z4630,Z714,Z714⟩,⟨Z1518,Z6344,Z1518,Z1518⟩,⟨(R u48 (R u46 Z2467 46) 48),Z7195,(R u48 (R u46 Z2467 46) 48),(R u48 (R u46 Z2467 46) 48)⟩,⟨Z3424,(R Z7848 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z942,(R Z5179 u86 86),Z942,Z942⟩,⟨(R u103 Z1797 103),Z6644,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2736 53),(R (R Z7361 u64 64) u77 77),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),Z5276,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),Z6719,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2757 53),Z7412,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4174 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1192,(R (R Z5593 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u121 Z2121 121),Z6937,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),(R Z7554 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z540,(R (R Z4450 u32 32) u96 96),Z540,Z540⟩,⟨Z1381,(R Z6114 u74 74),Z1381,Z1381⟩,⟨(R Z2342 u110 110),(R (R Z7112 u74 74) u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3235 u64 64),Z7736,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z750,Z4951,Z750,Z750⟩,⟨Z1592,Z6422,Z1592,Z1592⟩,⟨Z2605,(R Z7237 u64 64),Z2605,Z2605⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3828,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5348 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6804,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2808 53),Z7442,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z321,(R (R Z4262 u32 32) u96 96),Z321,Z321⟩,⟨(R u57 Z1242 57),(R (R Z5626 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6980,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z3015 57),Z7616,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4478,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1422,Z6202,Z1422,Z1422⟩,⟨(R u48 Z2402 48),(R (R Z7146 u74 74) u104 104),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3319,(R Z7784 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z840 65),Z5021,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R Z6512 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R Z7281 u104 104),Z2665,Z2665⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3875,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1099,(R (R Z5438 u32 32) u96 96),Z1099,Z1099⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6869 u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2866,(R Z7474 u104 104),Z2866,Z2866⟩⟩,⟨⟨(R u68 Z361 68),Z4322,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1300,Z5670,Z1300,Z1300⟩,⟨Z2221,(R Z7038 u74 74),Z2221,Z2221⟩,⟨(R u124 Z3088 124),Z7664,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R u78 (R Z702 u77 77) 78) u110 110),Z4572,(R (R u78 (R Z702 u77 77) 78) u110 110),(R (R u78 (R Z702 u77 77) 78) u110 110)⟩,⟨Z1475,Z6310,Z1475,Z1475⟩,⟨(R u103 Z2444 103),(R Z7179 u77 77),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3382,(R Z7820 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z905,(R (R (R Z5118 u32 32) u86 86) u96 96),Z905,Z905⟩,⟨Z1750,(R Z6600 u64 64),Z1750,Z1750⟩,⟨(R u124 Z2706 124),(R Z7318 u77 77),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3603⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4092,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1164,(R (R Z5519 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u103 Z2029 103),Z6904,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2911 u104 104),(R Z7506 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4422 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1349,(R Z6006 u104 104),Z1349,Z1349⟩,⟨Z2241,(R (R (R Z7067 u64 64) u74 74) u77 77),Z2241,Z2241⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7696 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z718,Z4646,Z718,Z718⟩,⟨Z1533,Z6354,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7200,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3441⟩,⟨⟨Z954,Z5214,Z954,Z954⟩,⟨Z1805,(R Z6662 u104 104),Z1805,Z1805⟩,⟨(R u117 Z2740 117),(R (R Z7376 u64 64) u77 77),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z966,Z5231,Z966,Z966⟩,⟨(R u4 Z1825 4),(R (R Z6672 u64 64) u104 104),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),(R (R (R Z7387 u64 64) u77 77) u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z175,(R Z4124 u86 86),Z175,Z175⟩,⟨Z1172,Z5551,Z1172,Z1172⟩,⟨(R u48 Z2050 48),(R Z6911 u104 104),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2922 57),(R Z7516 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z506,(R (R Z4432 u32 32) u96 96),Z506,Z506⟩,⟨Z1367,Z6050,Z1367,Z1367⟩,⟨(R u124 Z2276 124),(R Z7080 u74 74),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3180 u64 64),(R Z7711 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z723,Z4694,Z723,Z723⟩,⟨Z1564,Z6374,Z1564,Z1564⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7212,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3795,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),Z5305,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1877 53),(R (R Z6742 u74 74) u104 104),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2762 53),Z7425,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4200,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1207 u32 32),(R (R Z5609 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2131,Z6947,Z2131,Z2131⟩,⟨(R u57 Z2952 57),Z7567,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z546,(R (R Z4455 u32 32) u96 96),Z546,Z546⟩,⟨Z1389,(R (R Z6148 u74 74) u104 104),Z1389,Z1389⟩,⟨(R u48 (R u46 Z2349 46) 48),(R Z7119 u74 74),(R u48 (R u46 Z2349 46) 48),(R u48 (R u46 Z2349 46) 48)⟩,⟨Z3247,(R Z7747 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R Z755 u77 77),(R (R Z4981 u32 32) u96 96),(R Z755 u77 77),(R Z755 u77 77)⟩,⟨Z1597,Z6440,Z1597,Z1597⟩,⟨Z2613,(R Z7251 u104 104),Z2613,Z2613⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3835,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),Z5395,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u46 Z1929 46),Z6821,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2833 117),(R Z7452 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z334,Z4276,Z334,Z334⟩,⟨(R u121 Z1270 121),(R (R Z5638 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z7000 u64 64),Z2189,Z2189⟩,⟨(R u121 Z3036 121),Z7634,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4494,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u124 Z1435 124),(R Z6238 u77 77),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u48 Z2411 48),(R (R Z7160 u74 74) u104 104),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3341,(R Z7795 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z854 65),Z5056,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,Z6536,Z1706,Z1706⟩,⟨Z2678,Z7290,Z2678,Z2678⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3882,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1135,Z5472,Z1135,Z1135⟩,⟨(R u103 Z2014 103),(R Z6877 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2890,Z7481,Z2890,Z2890⟩⟩,⟨⟨(R u68 Z377 68),Z4354,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1315,Z5794,Z1315,Z1315⟩,⟨Z2226,(R Z7048 u74 74),Z2226,Z2226⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z7673 u104 104),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨Z707,Z4590,Z707,Z707⟩,⟨(R Z1497 u77 77),(R Z6326 u104 104),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u48 (R u46 Z2455 46) 48),(R (R Z7187 u64 64) u77 77),(R u48 (R u46 Z2455 46) 48),(R u48 (R u46 Z2455 46) 48)⟩,⟨Z3412,(R Z7832 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R Z916 u86 86),(R (R (R Z5125 u32 32) u86 86) u96 96),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1762,Z6612,Z1762,Z1762⟩,⟨(R u53 Z2721 53),(R Z7340 u77 77),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,(R (R Z5239 u32 32) u96 96),Z970,Z970⟩,⟨(R u4 Z1833 4),Z6684,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),(R (R Z7396 u64 64) u77 77),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4142 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1177,Z5565,Z1177,Z1177⟩,⟨(R u57 Z2089 57),(R Z6920 u77 77),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2935 121),(R Z7530 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z517,(R (R Z4437 u32 32) u96 96),Z517,Z517⟩,⟨Z1373,Z6082,Z1373,Z1373⟩,⟨(R Z2290 u112 112),(R (R Z7089 u74 74) u104 104),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R (R Z3207 u110 110) u122 122),(R (R Z7722 u64 64) u104 104),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨Z737,(R (R (R Z4908 u32 32) u86 86) u96 96),Z737,Z737⟩,⟨Z1568,Z6394,Z1568,Z1568⟩,⟨Z2581,(R Z7221 u104 104),Z2581,Z2581⟩,Z3477⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R (R Z5327 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1891 53),(R Z6758 u104 104),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2782 117),Z7429,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z303 u39 39),(R (R Z4204 u32 32) u96 96),(R Z303 u39 39),(R Z303 u39 39)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z5615 u32 32) u96 96),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2145,(R Z6970 u64 64),Z2145,Z2145⟩,⟨(R u57 Z2956 57),(R Z7577 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4463 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1393,(R Z6164 u74 74),Z1393,Z1393⟩,⟨(R u46 Z2354 46),(R Z7129 u74 74),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3263,(R Z7757 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z4986 u32 32) u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1601 u96 96),(R Z6470 u104 104),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2639,Z7263,Z2639,Z2639⟩,Z3546⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3841,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1077,Z5429,Z1077,Z1077⟩,⟨Z1937,(R Z6833 u104 104),Z1937,Z1937⟩,⟨(R u117 Z2843 117),Z7459,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4298,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1277 121),(R (R Z5643 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,(R Z7016 u104 104),Z2210,Z2210⟩,⟨(R u121 Z3040 121),(R Z7642 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4506,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1450,(R (R Z6272 u77 77) u104 104),Z1450,Z1450⟩,⟨Z2420,(R (R Z7166 u64 64) u74 74),Z2420,Z2420⟩,⟨Z3355,(R Z7806 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z885,(R Z5076 u86 86),Z885,Z885⟩,⟨Z1734,Z6552,Z1734,Z1734⟩,⟨(R Z2692 u60 60),(R Z7297 u77 77),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3886,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1153,(R (R Z5509 u32 32) u96 96),Z1153,Z1153⟩,⟨(R u103 Z2022 103),(R Z6886 u74 74),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2900,(R Z7488 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u1 Z392 1),Z4374,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1337 u74 74) u122 122),Z5809,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2234,(R (R Z7053 u74 74) u77 77),Z2234,Z2234⟩,⟨(R u124 (R Z3104 u122 122) 124),Z7679,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨Z711,Z4618,Z711,Z711⟩,⟨Z1505,Z6338,Z1505,Z1505⟩,⟨(R u48 Z2461 48),Z7192,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3418,(R (R Z7841 u64 64) u104 104),Z3418,Z3418⟩⟩,⟨⟨Z938,(R Z5155 u86 86),Z938,Z938⟩,⟨(R Z1787 u39 39),(R Z6628 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2729 53),(R Z7351 u77 77),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R (R Z5246 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),(R Z6708 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),Z7409,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4158 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1181,(R (R Z5589 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u121 Z2115 121),(R Z6929 u77 77),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2939 121),(R Z7546 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z532,(R (R Z4445 u32 32) u96 96),Z532,Z532⟩,⟨Z1377,(R Z6100 u64 64),Z1377,Z1377⟩,⟨Z2310,(R Z7102 u74 74),Z2310,Z2310⟩,⟨(R Z3232 u64 64),(R Z7732 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z741,Z4933,Z741,Z741⟩,⟨Z1573,Z6414,Z1573,Z1573⟩,⟨Z2598,(R Z7232 u104 104),Z2598,Z2598⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3823,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5344 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1905 117),(R (R Z6773 u77 77) u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2805 u86 86),Z7435,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z310,Z4240,Z310,Z310⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5621 u32 32) u96 96),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u46 Z2154 46),Z6975,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3012 57),(R Z7596 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4467 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1418 u60 60),Z6176,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u48 (R u46 Z2362 46) 48),(R Z7140 u74 74),(R u48 (R u46 Z2362 46) 48),(R u48 (R u46 Z2362 46) 48)⟩,⟨(R u124 Z3301 124),(R Z7767 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4994,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z6494,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R Z7272 u104 104),Z2660,Z2660⟩,Z3551⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3868,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1093,(R (R Z5434 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1957,(R Z6847 u64 64),Z1957,Z1957⟩,⟨(R u117 Z2847 117),(R Z7468 u104 104),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4318 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1288,(R (R Z5649 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2217,(R (R Z7026 u64 64) u104 104),Z2217,Z2217⟩,⟨(R u124 Z3085 124),(R Z7654 u104 104),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z692 78),Z4566,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1472,Z6300,Z1472,Z1472⟩,⟨(R u103 Z2441 103),(R Z7173 u77 77),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3373,(R Z7816 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z892,(R Z5113 u86 86),Z892,Z892⟩,⟨Z1744,(R Z6578 u104 104),Z1744,Z1744⟩,⟨(R u124 Z2700 124),(R Z7304 u77 77),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4072 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1160,(R (R Z5515 u32 32) u96 96),Z1160,Z1160⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z6900 u64 64) u74 74),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2908 u104 104),Z7501,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u65 Z428 65),Z4402,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,Z5855,Z1341,Z1341⟩,⟨Z2238,(R (R (R Z7062 u74 74) u77 77) u104 104),Z2238,Z2238⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7687 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z715,Z4634,Z715,Z715⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6346 u64 64),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u48 (R u46 Z2469 46) 48),(R Z7196 u104 104),(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩,⟨Z3425,(R Z7852 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z947,(R (R Z5195 u32 32) u96 96),Z947,Z947⟩,⟨Z1799,(R Z6650 u64 64),Z1799,Z1799⟩,⟨(R u117 Z2737 117),(R Z7367 u77 77),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3786,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z5277,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),(R Z6725 u104 104),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),Z7414,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4176 u86 86),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1195,(R (R Z5594 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u121 Z2123 121),Z6938,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),(R Z7555 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z541,(R (R Z4451 u32 32) u96 96),Z541,Z541⟩,⟨Z1384,(R Z6126 u74 74),Z1384,Z1384⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z7113 u74 74),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3237,Z7738,Z3237,Z3237⟩⟩,⟨⟨Z751,(R (R Z4953 u32 32) u96 96),Z751,Z751⟩,⟨Z1593,(R Z6426 u104 104),Z1593,Z1593⟩,⟨(R Z2607 u122 122),(R Z7242 u104 104),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3829,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5350 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6805 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2810 53),(R Z7443 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u103 Z322 103),(R (R Z4263 u32 32) u96 96),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨(R u57 Z1248 57),(R (R Z5627 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R Z6981 u64 64),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7621 u104 104),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4480,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1423,(R Z6210 u104 104),Z1423,Z1423⟩,⟨(R u48 Z2404 48),(R (R Z7151 u64 64) u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3321,(R Z7785 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z843 65),Z5028,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z6524,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,(R (R Z7282 u64 64) u104 104),Z2666,Z2666⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3876,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1101,(R (R Z5439 u32 32) u96 96),Z1101,Z1101⟩,⟨(R Z1973 u104 104),(R Z6871 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2878,(R Z7476 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z365 68),Z4334,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1302,Z5683,Z1302,Z1302⟩,⟨Z2222,(R Z7041 u74 74),Z2222,Z2222⟩,⟨(R u124 Z3095 124),(R Z7666 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R (R u78 (R (R Z703 u74 74) u77 77) 78) u110 110),Z4576,(R (R u78 (R (R Z703 u74 74) u77 77) 78) u110 110),(R (R u78 (R (R Z703 u74 74) u77 77) 78) u110 110)⟩,⟨Z1478,Z6312,Z1478,Z1478⟩,⟨(R u103 Z2445 103),(R Z7180 u77 77),(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3384,(R Z7821 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z911 u86 86),(R (R (R Z5119 u32 32) u86 86) u96 96),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1752,Z6602,Z1752,Z1752⟩,⟨(R u124 Z2707 124),(R (R Z7319 u64 64) u77 77),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4102,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1165,(R (R Z5520 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2042,Z6905,Z2042,Z2042⟩,⟨(R u57 Z2914 57),Z7509,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z464,(R (R Z4423 u32 32) u96 96),Z464,Z464⟩,⟨Z1355,(R Z6026 u64 64),Z1355,Z1355⟩,⟨Z2242,(R Z7070 u74 74),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7699 u104 104),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z719,Z4648,Z719,Z719⟩,⟨(R u78 Z1536 78),Z6358,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7201 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3443⟩,⟨⟨Z956,Z5218,Z956,Z956⟩,⟨(R u103 Z1808 103),(R Z6664 u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2741 117),(R (R Z7377 u77 77) u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3739,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z967,(R (R Z5235 u32 32) u96 96),Z967,Z967⟩,⟨(R u4 Z1827 4),Z6678,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),(R Z7389 u77 77),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4137 u32 32) u86 86) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1174,Z5555,Z1174,Z1174⟩,⟨(R Z2053 u39 39),Z6914,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2927 57),Z7520,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z512,(R (R Z4433 u32 32) u96 96),Z512,Z512⟩,⟨Z1368,Z6070,Z1368,Z1368⟩,⟨(R u124 Z2278 124),(R (R Z7081 u64 64) u74 74),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3199,(R Z7712 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z724,Z4704,Z724,Z724⟩,⟨Z1565,(R Z6378 u104 104),Z1565,Z1565⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7213,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3797,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),Z5308,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),(R Z6746 u74 74),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2763 53),Z7426,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4201 u32 32) u96 96),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1215,(R (R Z5611 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2136,(R Z6953 u104 104),Z2136,Z2136⟩,⟨(R u57 Z2953 57),(R Z7572 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4456 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1390,(R Z6150 u74 74),Z1390,Z1390⟩,⟨(R u48 (R u46 Z2350 46) 48),(R (R Z7122 u74 74) u104 104),(R u48 (R u46 Z2350 46) 48),(R u48 (R u46 Z2350 46) 48)⟩,⟨Z3258,(R Z7753 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z757 u77 77),(R (R Z4982 u32 32) u96 96),(R Z757 u77 77),(R Z757 u77 77)⟩,⟨Z1598,Z6442,Z1598,Z1598⟩,⟨Z2623,(R Z7256 u64 64),Z2623,Z2623⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3837,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5418 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,(R Z6823 u104 104),Z1931,Z1931⟩,⟨(R u117 Z2834 117),(R Z7455 u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4278,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R (R Z5639 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,Z7006,Z2196,Z2196⟩,⟨(R u121 Z3037 121),(R Z7637 u104 104),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z611,Z4496,Z611,Z611⟩,⟨(R u124 Z1436 124),(R Z6250 u77 77),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2413,(R (R Z7161 u74 74) u104 104),Z2413,Z2413⟩,⟨Z3351,(R Z7797 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z859,(R (R (R Z5060 u32 32) u86 86) u96 96),Z859,Z859⟩,⟨Z1712,Z6538,Z1712,Z1712⟩,⟨Z2679,(R Z7291 u64 64),Z2679,Z2679⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3883,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1137,Z5479,Z1137,Z1137⟩,⟨(R u103 Z2016 103),(R Z6883 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2894,(R Z7482 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R Z384 u104 104),Z4362,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1319,Z5795,Z1319,Z1319⟩,⟨Z2228,(R Z7050 u74 74),Z2228,Z2228⟩,⟨(R u124 (R Z3100 u122 122) 124),(R Z7675 u104 104),(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨Z708,Z4598,Z708,Z708⟩,⟨(R Z1498 u77 77),(R Z6328 u104 104),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u48 (R u46 Z2456 46) 48),Z7189,(R u48 (R u46 Z2456 46) 48),(R u48 (R u46 Z2456 46) 48)⟩,⟨Z3413,(R Z7834 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z917,(R (R (R Z5126 u32 32) u86 86) u96 96),Z917,Z917⟩,⟨Z1763,Z6618,Z1763,Z1763⟩,⟨(R u53 Z2725 53),(R Z7341 u77 77),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3775,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R (R Z5241 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),(R Z6686 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),(R (R Z7397 u64 64) u77 77),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4150 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1178,Z5583,Z1178,Z1178⟩,⟨(R u57 Z2095 57),(R Z6923 u77 77),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),(R Z7538 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z518,(R (R Z4438 u32 32) u96 96),Z518,Z518⟩,⟨Z1374,Z6084,Z1374,Z1374⟩,⟨Z2295,(R Z7093 u74 74),Z2295,Z2295⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z7726 u64 64),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨Z738,(R Z4909 u86 86),Z738,Z738⟩,⟨Z1569,(R Z6398 u64 64),Z1569,Z1569⟩,⟨Z2582,Z7227,Z2582,Z2582⟩,Z3486⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R (R Z5340 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1893 u39 39),Z6762,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u117 Z2784 117),Z7431,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z304 u39 39),Z4216,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R Z1231 u86 86),(R (R Z5616 u32 32) u96 96),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u46 Z2147 46),Z6971,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2999,(R Z7582 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4464 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,(R (R Z6166 u64 64) u74 74),Z1394,Z1394⟩,⟨(R u46 Z2356 46),(R Z7132 u74 74),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u124 Z3291 124),(R (R Z7758 u64 64) u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4987 u32 32) u96 96),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R Z1602 u96 96),Z6486,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2648,(R Z7264 u64 64),Z2648,Z2648⟩,Z3547⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3854,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1087,Z5430,Z1087,Z1087⟩,⟨(R u46 Z1939 46),Z6837,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7460 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4300,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),(R (R Z5645 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,(R Z7021 u64 64),Z2212,Z2212⟩,⟨(R u121 Z3041 121),Z7643,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4508,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1469,(R Z6276 u77 77),Z1469,Z1469⟩,⟨(R u103 Z2438 103),(R Z7170 u74 74),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3357,(R (R Z7807 u64 64) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z887,(R (R (R Z5089 u32 32) u86 86) u96 96),Z887,Z887⟩,⟨Z1736,Z6562,Z1736,Z1736⟩,⟨Z2693,(R Z7298 u77 77),Z2693,Z2693⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4069 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1156,(R (R Z5511 u32 32) u96 96),Z1156,Z1156⟩,⟨(R u103 Z2023 103),(R Z6889 u74 74),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2903,Z7492,Z2903,Z2903⟩⟩,⟨⟨(R u1 Z396 1),Z4376,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5830,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2235,(R (R Z7056 u74 74) u77 77),Z2235,Z2235⟩,⟨Z3105,(R Z7681 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z712,Z4626,Z712,Z712⟩,⟨Z1507,Z6340,Z1507,Z1507⟩,⟨(R u48 Z2463 48),Z7193,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3420,(R (R Z7842 u64 64) u104 104),Z3420,Z3420⟩⟩,⟨⟨Z940,(R Z5163 u86 86),Z940,Z940⟩,⟨(R Z1788 u39 39),(R Z6630 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2732 53),(R Z7353 u77 77),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),Z5254,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),(R Z6710 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),(R Z7410 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z225 u77 77),(R Z4166 u86 86),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1182,(R (R Z5590 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R (R Z6931 u64 64) u77 77),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2940 121),(R Z7551 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z535,(R (R Z4446 u32 32) u96 96),Z535,Z535⟩,⟨Z1378,(R (R Z6106 u74 74) u77 77),Z1378,Z1378⟩,⟨Z2313,(R Z7105 u74 74),Z2313,Z2313⟩,⟨(R Z3233 u64 64),Z7733,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z748,Z4938,Z748,Z748⟩,⟨Z1590,Z6416,Z1590,Z1590⟩,⟨Z2599,Z7233,Z2599,Z2599⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3826,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1018,(R (R Z5346 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u117 Z1907 117),Z6794,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2806,Z7436,Z2806,Z2806⟩⟩,⟨⟨(R u103 Z316 103),Z4248,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1235,(R (R Z5623 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2160,(R Z6976 u104 104),Z2160,Z2160⟩,⟨(R u57 Z3013 57),Z7597,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4468 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6178,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u46 Z2365 46),(R Z7143 u74 74),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7768 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u1 Z817 1),Z5000,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),Z6502,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2661,(R Z7278 u104 104),Z2661,Z2661⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3873,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1097,(R (R Z5435 u32 32) u96 96),Z1097,Z1097⟩,⟨Z1969,Z6860,Z1969,Z1969⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7472,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4319 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1291,(R (R Z5652 u32 32) u96 96),Z1291,Z1291⟩,⟨Z2219,(R Z7035 u64 64),Z2219,Z2219⟩,⟨(R u124 Z3086 124),(R Z7659 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R (R u78 (R (R Z700 u74 74) u77 77) 78) u110 110),Z4568,(R (R u78 (R (R Z700 u74 74) u77 77) 78) u110 110),(R (R u78 (R (R Z700 u74 74) u77 77) 78) u110 110)⟩,⟨Z1473,Z6302,Z1473,Z1473⟩,⟨(R u103 Z2442 103),(R Z7176 u77 77),(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3375,(R Z7817 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z894,(R (R (R Z5115 u32 32) u86 86) u96 96),Z894,Z894⟩,⟨Z1746,(R Z6580 u104 104),Z1746,Z1746⟩,⟨(R u124 Z2701 124),(R Z7305 u77 77),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4084,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1161,(R (R Z5516 u32 32) u96 96),Z1161,Z1161⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6901 u77 77),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2909 u104 104),Z7503,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R (R Z436 u74 74) u77 77),Z4408,(R (R Z436 u74 74) u77 77),(R (R Z436 u74 74) u77 77)⟩,⟨Z1346,Z5899,Z1346,Z1346⟩,⟨Z2239,(R (R Z7065 u74 74) u77 77),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7688,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z716,Z4642,Z716,Z716⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z6348 u64 64),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u48 Z2472 48),Z7197,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3427⟩,⟨⟨Z950,Z5206,Z950,Z950⟩,⟨(R u103 Z1802 103),(R Z6654 u104 104),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2738 117),(R Z7368 u77 77),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z5281,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),(R Z6734 u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),Z7415,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4182 u86 86),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1198,(R (R Z5596 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u121 Z2125 121),(R Z6940 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),(R (R Z7556 u64 64) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z543,(R (R Z4452 u32 32) u96 96),Z543,Z543⟩,⟨Z1386,(R Z6130 u74 74),Z1386,Z1386⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z7115 u74 74),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3243,Z7739,Z3243,Z3243⟩⟩,⟨⟨(R Z752 u77 77),(R (R Z4966 u32 32) u96 96),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1594,(R Z6428 u104 104),Z1594,Z1594⟩,⟨(R Z2608 u122 122),Z7246,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5351 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),Z6807,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2817 53),Z7444,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u103 Z323 103),Z4266,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u57 Z1253 57),(R (R Z5628 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z6986 u104 104),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7622 u64 64) u104 104),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4482,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u124 Z1424 124),(R Z6212 u104 104),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u48 Z2405 48),(R (R Z7152 u74 74) u104 104),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3323,(R (R Z7786 u64 64) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z845 65),Z5034,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z6526,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,Z7284,Z2667,Z2667⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3877,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1102,(R (R Z5441 u32 32) u96 96),Z1102,Z1102⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6872 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z2880 u64 64),(R Z7477 u104 104),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4338,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1305,Z5685,Z1305,Z1305⟩,⟨Z2223,(R Z7042 u74 74),Z2223,Z2223⟩,⟨(R u124 Z3096 124),(R Z7667 u104 104),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z4582,(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1484,Z6318,Z1484,Z1484⟩,⟨Z2446,(R (R Z7182 u77 77) u104 104),Z2446,Z2446⟩,⟨Z3385,(R (R Z7822 u64 64) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5121 u32 32) u86 86) u96 96),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1755,(R Z6606 u104 104),Z1755,Z1755⟩,⟨(R u124 Z2709 124),(R Z7321 u77 77),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4116,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1166,Z5522,Z1166,Z1166⟩,⟨(R u48 Z2044 48),Z6908,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2918 57),Z7510,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z4424 u32 32) u96 96),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1358,(R Z6028 u64 64),Z1358,Z1358⟩,⟨(R u48 Z2243 48),(R Z7071 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7703,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z720,Z4676,Z720,Z720⟩,⟨(R u78 Z1545 78),Z6362,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7202,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3445⟩,⟨⟨Z958,Z5220,Z958,Z958⟩,⟨Z1815,(R Z6666 u104 104),Z1815,Z1815⟩,⟨(R u117 Z2742 117),(R (R Z7383 u77 77) u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3741,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z968,(R (R Z5237 u32 32) u96 96),Z968,Z968⟩,⟨(R u4 Z1828 4),Z6680,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),(R Z7390 u77 77),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4138 u32 32) u86 86) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1175,Z5558,Z1175,Z1175⟩,⟨Z2083,(R Z6916 u64 64),Z2083,Z2083⟩,⟨(R u57 Z2928 57),(R Z7521 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z514,(R (R Z4434 u32 32) u96 96),Z514,Z514⟩,⟨Z1370,(R Z6078 u104 104),Z1370,Z1370⟩,⟨(R u124 Z2282 124),(R Z7086 u74 74),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R Z3205 u110 110) u122 122),(R Z7720 u104 104),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨Z725,Z4708,Z725,Z725⟩,⟨Z1566,(R Z6380 u104 104),Z1566,Z1566⟩,⟨Z2560,(R Z7214 u64 64),Z2560,Z2560⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R (R Z5314 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1881 53),(R (R Z6747 u64 64) u74 74),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2780 117),Z7427,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z281,(R (R Z4202 u32 32) u96 96),Z281,Z281⟩,⟨Z1218,(R (R Z5612 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u46 Z2137 46),(R Z6958 u64 64),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u57 Z2954 57),Z7575,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4461 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1391,(R Z6160 u74 74),Z1391,Z1391⟩,⟨(R u48 (R u46 Z2351 46) 48),(R Z7126 u74 74),(R u48 (R u46 Z2351 46) 48),(R u48 (R u46 Z2351 46) 48)⟩,⟨Z3259,(R Z7754 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z758,(R (R Z4983 u32 32) u96 96),Z758,Z758⟩,⟨Z1599,(R Z6446 u64 64),Z1599,Z1599⟩,⟨Z2634,(R Z7259 u104 104),Z2634,Z2634⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3839,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),Z5423,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u46 Z1933 46),Z6827,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7456,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4282,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1274 121),(R (R Z5641 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,(R Z7008 u64 64),Z2198,Z2198⟩,⟨(R u121 Z3038 121),Z7640,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z613,Z4498,Z613,Z613⟩,⟨(R Z1441 u96 96),(R Z6262 u77 77),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2414,(R (R (R Z7162 u64 64) u74 74) u104 104),Z2414,Z2414⟩,⟨Z3352,(R Z7803 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z864,(R Z5071 u86 86),Z864,Z864⟩,⟨Z1724,Z6542,Z1724,Z1724⟩,⟨(R Z2690 u60 60),(R Z7292 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3884,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1146,Z5487,Z1146,Z1146⟩,⟨(R u103 Z2018 103),(R Z6884 u74 74),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2896,Z7486,Z2896,Z2896⟩⟩,⟨⟨Z387,(R (R Z4370 u32 32) u96 96),Z387,Z387⟩,⟨Z1325,Z5805,Z1325,Z1325⟩,⟨Z2230,(R Z7051 u74 74),Z2230,Z2230⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7676 u104 104),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨Z709,Z4602,Z709,Z709⟩,⟨(R Z1499 u77 77),Z6330,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u48 (R u46 Z2458 46) 48),Z7190,(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,⟨Z3415,(R Z7835 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z928,(R Z5130 u86 86),Z928,Z928⟩,⟨Z1764,Z6622,Z1764,Z1764⟩,⟨(R u53 Z2726 53),(R (R Z7342 u64 64) u77 77),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R (R Z5243 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),(R Z6688 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),Z7399,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4152 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1179,Z5586,Z1179,Z1179⟩,⟨(R u57 Z2102 57),(R Z6924 u77 77),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2937 121),(R Z7540 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z525,(R (R Z4439 u32 32) u96 96),Z525,Z525⟩,⟨Z1375,Z6094,Z1375,Z1375⟩,⟨(R u46 Z2299 46),(R (R Z7094 u64 64) u74 74),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3211,Z7730,Z3211,Z3211⟩⟩,⟨⟨Z739,(R Z4919 u86 86),Z739,Z739⟩,⟨Z1571,Z6402,Z1571,Z1571⟩,⟨Z2583,Z7229,Z2583,Z2583⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R (R Z5342 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6763 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2785 117),Z7432,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z306 u39 39),Z4220,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5617 u32 32) u96 96),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u46 Z2149 46),Z6973,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3010 57),Z7586,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4465 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1397,(R (R Z6168 u64 64) u74 74),Z1397,Z1397⟩,⟨(R u48 (R u46 Z2359 46) 48),(R (R Z7136 u64 64) u74 74),(R u48 (R u46 Z2359 46) 48),(R u48 (R u46 Z2359 46) 48)⟩,⟨Z3292,Z7760,Z3292,Z3292⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4989 u32 32) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1603 u96 96),(R Z6490 u64 64),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2649,(R Z7266 u104 104),Z2649,Z2649⟩,Z3548⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3861,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,(R (R Z5431 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u46 Z1942 46),(R Z6838 u64 64),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2845 117),(R Z7462 u104 104),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4310,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R (R Z5646 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2215,(R Z7022 u104 104),Z2215,Z2215⟩,⟨(R u124 Z3083 124),(R Z7646 u104 104),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z622 u14 14),Z4510,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1470,Z6294,Z1470,Z1470⟩,⟨Z2439,(R (R Z7171 u64 64) u74 74),Z2439,Z2439⟩,⟨Z3359,Z7810,Z3359,Z3359⟩⟩,⟨⟨Z888,(R Z5100 u86 86),Z888,Z888⟩,⟨Z1738,(R Z6568 u64 64),Z1738,Z1738⟩,⟨(R u124 Z2694 124),(R Z7299 u77 77),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4070 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1157,(R (R Z5512 u32 32) u96 96),Z1157,Z1157⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6895 u74 74) u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2906 u104 104),Z7499,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z398 1),Z4384,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1339 u74 74) u122 122),Z5831,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2236,(R (R Z7057 u74 74) u77 77),Z2236,Z2236⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7685,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z713,Z4628,Z713,Z713⟩,⟨Z1509,Z6342,Z1509,Z1509⟩,⟨(R u48 (R u46 Z2465 46) 48),Z7194,(R u48 (R u46 Z2465 46) 48),(R u48 (R u46 Z2465 46) 48)⟩,⟨Z3422,(R Z7847 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z941,(R Z5170 u86 86),Z941,Z941⟩,⟨(R u103 Z1796 103),Z6634,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2735 53),(R Z7359 u77 77),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),Z5273,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R Z6712 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2756 53),Z7411,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z228,(R Z4170 u86 86),Z228,Z228⟩,⟨Z1186,(R (R Z5592 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u121 Z2119 121),Z6934,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2941 121),(R Z7552 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z538,(R (R Z4449 u32 32) u96 96),Z538,Z538⟩,⟨Z1379,(R Z6110 u74 74),Z1379,Z1379⟩,⟨Z2321,(R Z7107 u74 74),Z2321,Z2321⟩,⟨(R Z3234 u64 64),(R Z7735 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z749,(R (R Z4939 u32 32) u96 96),Z749,Z749⟩,⟨Z1591,Z6418,Z1591,Z1591⟩,⟨Z2602,Z7235,Z2602,Z2602⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3827,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R (R Z5347 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6800 u104 104),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2807 53),(R Z7438 u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u103 Z317 103),(R (R Z4261 u32 32) u96 96),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u57 Z1239 57),(R (R Z5624 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,Z6977,Z2164,Z2164⟩,⟨(R u57 Z3014 57),(R Z7599 u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4476,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1420 u32 32) u60 60),Z6194,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2401,(R (R Z7144 u64 64) u74 74),Z2401,Z2401⟩,⟨Z3317,(R Z7782 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z833,Z5019,Z833,Z833⟩,⟨(R u1 Z1677 1),(R Z6510 u104 104),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2663,(R Z7280 u104 104),Z2663,Z2663⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3874,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1098,(R (R Z5437 u32 32) u96 96),Z1098,Z1098⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6862 u64 64),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2859,(R Z7473 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4320 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1299,Z5664,Z1299,Z1299⟩,⟨Z2220,(R (R Z7037 u74 74) u77 77),Z2220,Z2220⟩,⟨(R u124 Z3087 124),(R Z7661 u104 104),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R u78 (R (R Z701 u74 74) u77 77) 78) u110 110),Z4570,(R (R u78 (R (R Z701 u74 74) u77 77) 78) u110 110),(R (R u78 (R (R Z701 u74 74) u77 77) 78) u110 110)⟩,⟨Z1474,Z6306,Z1474,Z1474⟩,⟨Z2443,(R Z7178 u77 77),Z2443,Z2443⟩,⟨Z3376,(R Z7818 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z899,(R (R (R Z5117 u32 32) u86 86) u96 96),Z899,Z899⟩,⟨Z1749,Z6592,Z1749,Z1749⟩,⟨(R u124 Z2703 124),(R (R Z7306 u64 64) u77 77),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4086,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1163,(R (R Z5517 u32 32) u96 96),Z1163,Z1163⟩,⟨(R (R u103 Z2028 103) u104 104),Z6902,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2910 u104 104),Z7504,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4421 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1347,Z5998,Z1347,Z1347⟩,⟨Z2240,(R (R Z7066 u74 74) u77 77),Z2240,Z2240⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7695,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z717,Z4644,Z717,Z717⟩,⟨(R u78 Z1532 78),Z6350,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2507,Z7199,Z2507,Z2507⟩,Z3428⟩,⟨⟨Z952,(R (R Z5209 u32 32) u96 96),Z952,Z952⟩,⟨(R u103 Z1803 103),(R Z6656 u104 104),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2739 117),(R (R Z7369 u64 64) u77 77),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),Z5283,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),(R Z6736 u74 74),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),Z7421,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4184 u86 86),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R Z1203 u32 32),(R (R Z5597 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2126 121),Z6943,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7560 u64 64),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z544,(R (R Z4453 u32 32) u96 96),Z544,Z544⟩,⟨Z1387,(R Z6138 u74 74),Z1387,Z1387⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z7116 u74 74),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3244,(R Z7740 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R Z753 u77 77),Z4975,(R Z753 u77 77),(R Z753 u77 77)⟩,⟨Z1595,Z6430,Z1595,Z1595⟩,⟨(R Z2610 u122 122),(R Z7247 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3527⟩⟩,⟨⟨⟨Z88,Z3832,Z88,Z88⟩,⟨(R u117 Z1062 117),Z5357,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1917 117),Z6818,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2819 53),(R Z7447 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u103 Z327 103),Z4268,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨(R u121 Z1265 121),(R (R Z5630 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),Z6990,(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7625,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4484,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u124 Z1429 124),Z6216,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u48 Z2407 48),(R (R Z7157 u64 64) u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3331,Z7788,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z849 65),Z5035,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z6528,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,Z7285,Z2669,Z2669⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3880,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1129,(R (R Z5442 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z1975 u110 110),(R (R Z6873 u64 64) u104 104),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2881 u64 64),(R (R Z7478 u64 64) u104 104),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4346,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1310,Z5763,Z1310,Z1310⟩,⟨Z2224,(R Z7044 u74 74),Z2224,Z2224⟩,⟨(R u124 Z3097 124),Z7670,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z705,Z4584,Z705,Z705⟩,⟨Z1495,Z6320,Z1495,Z1495⟩,⟨(R u103 Z2447 103),(R Z7185 u77 77),(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3386,Z7825,Z3386,Z3386⟩⟩,⟨⟨Z914,(R (R (R Z5122 u32 32) u86 86) u96 96),Z914,Z914⟩,⟨Z1760,(R Z6608 u104 104),Z1760,Z1760⟩,⟨(R u124 Z2710 124),(R Z7334 u77 77),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4118,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1167,Z5543,Z1167,Z1167⟩,⟨Z2046,Z6909,Z2046,Z2046⟩,⟨(R u57 Z2920 57),(R Z7511 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4429 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1363,Z6042,Z1363,Z1363⟩,⟨(R Z2266 u60 60),(R (R Z7076 u74 74) u104 104),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3158,(R Z7704 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z721,Z4678,Z721,Z721⟩,⟨(R (R Z1548 u86 86) u96 96),Z6364,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7208,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3446⟩,⟨⟨Z961,(R (R Z5222 u32 32) u96 96),Z961,Z961⟩,⟨Z1818,(R Z6668 u104 104),Z1818,Z1818⟩,⟨(R u117 Z2743 117),(R (R Z7385 u77 77) u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3726⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31380 ok31380)
