import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s23889 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918833288956182580) (lf 90117) (lf 90117)) (node (lf 30239724199971) (lf 837768492509249588) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698520779) (lf 1022431475360464928) (lf 14698520779) (lf 14698520779)) (lf 974965)) (node (node (lf 9597722763) (lf 131950456012912) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 9371864826031473524794) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178579145) (lf 140752723771472) (lf 132505178579145) (lf 132505178579145)) (lf 14093884496544902529118)) (node (node (lf 10134659219) (lf 10604183638) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 126450683002964) (lf 135802505339063) (lf 135802505339063)) (node (lf 140202699612319) (lf 8191183113528157863958) (lf 140202699612319) (lf 140202699612319)) (lf 3227941)) (node (node (lf 120409073868947) (lf 9371927868729675431980) (lf 120409073868947) (lf 120409073868947)) (node (lf 516153) (lf 1022431474018287628) (lf 516153) (lf 516153)) (node (lf 1941675) (lf 1153043561538371622) (lf 1941675) (lf 1941675)) (lf 3285391))) (node (node (node (lf 1335431) (lf 1144013270459334708) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 98961818550324) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082829) (lf 1022418281623388198) (lf 114912724082829) (lf 114912724082829)) (lf 1859763)) (node (node (lf 9887797121270329483268) (lf 1144008873956327468) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131953275011240) (lf 1135009369000951866) (lf 131953275011240) (lf 131953275011240)) (node (lf 5704818709) (lf 8191147079233580695564) (lf 5704818709) (lf 5704818709)) (lf 9408965512754617893054)) (node (node (lf 12147957909) (lf 94563637510188) (lf 12147957909) (lf 12147957909)) (node (lf 101717107974313) (lf 1144040757645852756) (lf 101717107974313) (lf 101717107974313)) (node (lf 1859779) (lf 1153011675298037792) (lf 1859779) (lf 1859779)) (lf 3277113)) (node (node (lf 120956615032972) (lf 837769590141796398) (lf 120956615032972) (lf 120956615032972)) (node (lf 14161584323) (lf 124809334865934) (lf 14161584323) (lf 14161584323)) (node (lf 8389501005) (lf 7674737344151785357360) (lf 8389501005) (lf 8389501005)) (lf 3375485))) (node (node (node (lf 1105927) (lf 1135009369605242938) (lf 1105927) (lf 1105927)) (node (lf 15637881001) (lf 9371981916323250487348) (lf 15637881001) (lf 15637881001)) (node (lf 52232238784583) (lf 1044959919931719728) (lf 52232238784583) (lf 52232238784583)) (lf 8523817079)) (node (node (lf 927820697673220230) (lf 981883685417205812) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550824099) (lf 112158239785036) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844703002698) (lf 990879888481452046) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211529)) (node (node (lf 3825410071) (lf 9371756731943835041836) (lf 3825410071) (lf 3825410071)) (node (lf 1126002723126591642) (lf 131949449314390) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1908841) (lf 1153022670414479392) (lf 1908841) (lf 1908841)) (lf 3391821)) (node (node (lf 122608365592731) (lf 1035941170838618158) (lf 122608365592731) (lf 122608365592731)) (node (lf 56630687948871) (lf 1044959918052671508) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927727) (lf 990906279579484216) (lf 7449927727) (lf 7449927727)) (lf 10603905029))) (node (node (node (lf 1646727) (lf 8053751815) (lf 1646727) (lf 1646727)) (node (lf 3288702989) (lf 1035927976699134006) (lf 3288702989) (lf 3288702989)) (node (lf 8781650092566125265038) (lf 1022439173955239998) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1024123)) (node (node (lf 11879456911) (lf 1080976071359070284) (lf 11879456911) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 113257751412814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980353243) (lf 7674638249566820237332) (lf 16980353243) (lf 16980353243)) (lf 3195157)) (node (node (lf 1270046982567772170) (lf 9298086849239174463532) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4228309039) (lf 1135033558257041510) (lf 4228309039) (lf 4228309039)) (node (lf 128108541313192) (lf 7674638258362913259556) (lf 128108541313192) (lf 128108541313192)) (lf 3318163)) (node (node (lf 11476967587) (lf 8053882926) (lf 11476967587) (lf 11476967587)) (node (lf 663625) (lf 1022407285701640218) (lf 663625) (lf 663625)) (node (lf 141303419363537) (lf 1153035867104346182) (lf 141303419363537) (lf 141303419363537)) (lf 100064618266670)))) (node (node (node (node (lf 286727) (lf 981883683739484212) (lf 286727) (lf 286727)) (node (lf 88859811120682653817520134) (lf 918833285667848244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197963) (lf 140752723378208) (lf 13893197963) (lf 13893197963)) (lf 811091)) (node (node (lf 10403045515) (lf 139647037456504) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 927843785873408058) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1080978823360118928) (lf 1044959923018727518) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 115457101795695841518534718)) (node (node (lf 10403111059) (lf 1080983767940464730) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 139646433149012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139652943790238) (lf 999920073622405142) (lf 139652943790238) (lf 139652943790238)) (lf 3211559)) (node (node (lf 10805797005) (lf 1035922480349102124) (lf 10805797005) (lf 10805797005)) (node (lf 4228325409) (lf 140752723214348) (lf 4228325409) (lf 4228325409)) (node (lf 1859787) (lf 990893084902883376) (lf 1859787) (lf 1859787)) (lf 3457393))) (node (node (node (lf 1335443) (lf 1144014369836744758) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 98964100251700) (lf 3825606697) (lf 3825606697)) (node (lf 114912724033677) (lf 1022431475763118118) (lf 114912724033677) (lf 114912724033677)) (lf 8389599349)) (node (node (lf 13758734477) (lf 10603888686) (lf 13758734477) (lf 13758734477)) (node (lf 1080961228892078224) (lf 102262635266106) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232641372183) (lf 1153022669072302092) (lf 52232641372183) (lf 52232641372183)) (lf 17249059068)) (node (node (lf 10256777027746147745798) (lf 94566053429292) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717040857240) (lf 138546787582036) (lf 101717040857240) (lf 101717040857240)) (node (lf 57731139018789) (lf 6789194540624220913696) (lf 57731139018789) (lf 57731139018789)) (lf 3309885)) (node (node (lf 105014166282395) (lf 100063611633710) (lf 105014166282395) (lf 105014166282395)) (node (lf 8338874188302428700867) (lf 1022399588717477908) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177933) (lf 8191291214212866113584) (lf 16175177933) (lf 16175177933)) (lf 3473789))) (node (node (node (lf 581639) (lf 112159112216652) (lf 581639) (lf 581639)) (node (lf 3154468899) (lf 9372080995515052818484) (lf 3154468899) (lf 3154468899)) (node (lf 100949364644900102929465414) (lf 140754334122032) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523800663)) (node (node (lf 1140973581) (lf 98966650683444) (lf 1140973581) (lf 1140973581)) (node (lf 3825639445) (lf 981896877006602316) (lf 3825639445) (lf 3825639445)) (node (lf 122610379350227) (lf 7674701296663068655630) (lf 122610379350227) (lf 122610379350227)) (lf 3326217)) (node (node (lf 204821) (lf 837764094462738476) (lf 204821) (lf 204821)) (node (lf 1024059) (lf 1035947769116541018) (lf 1024059) (lf 1024059)) (node (lf 66528037642343) (lf 1153029267484344352) (lf 66528037642343) (lf 66528037642343)) (lf 3457359)) (node (node (lf 7010483411371519295630) (lf 6711574574) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 927851487757353094) (lf 1022407285433204758) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16175194343) (lf 140752253812792) (lf 16175194343) (lf 16175194343)) (lf 837764097616855084))) (node (node (node (lf 1646725) (lf 8926462038) (lf 1646725) (lf 1646725)) (node (lf 95119232770189) (lf 1035927976699150390) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465229) (lf 124809335308356) (lf 5436465229) (lf 5436465229)) (lf 2072827)) (node (node (lf 14026940557) (lf 113260301844558) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930791) (lf 113257751429198) (lf 34638441930791) (lf 34638441930791)) (node (lf 6376087639) (lf 1153035863748902932) (lf 6376087639) (lf 6376087639)) (lf 3326229)) (node (node (lf 12550660251) (lf 1035922479140995116) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705591) (lf 1144052852273938552) (lf 69823216705591) (lf 69823216705591)) (node (lf 893027) (lf 7231952429390097743908) (lf 893027) (lf 893027)) (lf 3514795)) (node (node (lf 1351717) (lf 1144046255204073518) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 1022431474957811738) (lf 14027399367) (lf 14027399367)) (node (lf 141303419347153) (lf 999920077514719312) (lf 141303419347153) (lf 141303419347153)) (lf 5771739143)))) (node (node (node (node (lf 548875) (lf 1035926877187244039) (lf 548875) (lf 548875)) (node (lf 1035920284480454790) (lf 918833288083767348) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1679437) (lf 1022424878559035428) (lf 1679437) (lf 1679437)) (lf 2007267)) (node (node (lf 13624369291) (lf 810742501530304556) (lf 13624369291) (lf 13624369291)) (node (lf 7583703087) (lf 102262635135034) (lf 7583703087) (lf 7583703087)) (node (lf 6107603027) (lf 1153003977374351372) (lf 6107603027) (lf 6107603027)) (lf 141304358887615)) (node (node (lf 14161240211) (lf 126454441230436) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1144034160575987796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778273) (lf 1153009475872096282) (lf 778273) (lf 778273)) (lf 3359023)) (node (node (lf 14832328845) (lf 1144008871808794668) (lf 14832328845) (lf 14832328845)) (node (lf 401441) (lf 1022405085873045518) (lf 401441) (lf 401441)) (node (lf 9224444023323630321834) (lf 7674701315354766327856) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424627))) (node (node (node (lf 106501) (lf 102260219002887) (lf 106501) (lf 106501)) (node (lf 11879653543) (lf 1144013269855027252) (lf 11879653543) (lf 11879653543)) (node (lf 121509793800333) (lf 140752723427366) (lf 121509793800333) (lf 121509793800333)) (lf 8389566565)) (node (node (lf 9961593089371192508422) (lf 10604183598) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959873587) (lf 1135009369001230394) (lf 3959873587) (lf 3959873587)) (node (lf 991319) (lf 1153043559793541132) (lf 991319) (lf 991319)) (lf 3187075)) (node (node (lf 6715326495144419672198) (lf 7527082324569524437036) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1531963) (lf 1035947767908483158) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 990888685782564896) (lf 1892455) (lf 1892455)) (lf 3227973)) (node (node (lf 122606352326807) (lf 102262634922030) (lf 122606352326807) (lf 122606352326807)) (node (lf 97926681079912863791333380) (lf 1022413882368851988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906480301) (lf 140752253747248) (lf 15906480301) (lf 15906480301)) (lf 3408255))) (node (node (node (lf 1630343) (lf 1035941173053407310) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 9371783759039157452854) (lf 12550774955) (lf 12550774955)) (node (lf 122609573945543) (lf 1022431476971077688) (lf 122609573945543) (lf 122609573945543)) (lf 7986667575)) (node (node (lf 2214731789) (lf 100066162032694) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740181) (lf 8855473095452583051340) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610245066907) (lf 1153043559927758862) (lf 122610245066907) (lf 122610245066907)) (lf 3260685)) (node (node (lf 10268893333) (lf 9371783753541599313964) (lf 10268893333) (lf 10268893333)) (node (lf 1024053) (lf 126451891093604) (lf 1024053) (lf 1024053)) (node (lf 66528037642341) (lf 8191291205416773091360) (lf 66528037642341) (lf 66528037642341)) (lf 3342673)) (node (node (lf 270361) (lf 126450683002926) (lf 270361) (lf 270361)) (node (lf 1035941177349128326) (lf 1022424877619511318) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911055) (lf 8560226103384309628990) (lf 16040911055) (lf 16040911055)) (lf 94566926286892))) (node (node (node (lf 1384601) (lf 126452897726564) (lf 1384601) (lf 1384601)) (node (lf 1062946280693907620) (lf 1144014369366769718) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436448785) (lf 1022431477910601798) (lf 5436448785) (lf 5436448785)) (lf 2072701)) (node (node (lf 7674638256168252850316) (lf 119857371365460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65424633159703) (lf 1135020364117344334) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523604055) (lf 6789122477532624715798) (lf 8523604055) (lf 8523604055)) (lf 3277079)) (node (node (lf 12550627467) (lf 1144008871808499756) (lf 12550627467) (lf 12550627467)) (node (lf 140200551866551) (lf 1022405085738827788) (lf 140200551866551) (lf 140200551866551)) (node (lf 909387) (lf 7674638259462424887334) (lf 909387) (lf 909387)) (lf 3506533)) (node (node (lf 99517413499043) (lf 7527091336166825705524) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638077641) (lf 1022408385615937568) (lf 15638077641) (lf 15638077641)) (node (lf 132506789224625) (lf 1153049061915164752) (lf 132506789224625) (lf 132506789224625)) (lf 8926461998)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964099989511) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 8486430114392524308532) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386380) (lf 1022439172210409508) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2023635)) (node (node (lf 9887652990688889487364) (lf 94568603893804) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91882494582086001678942224) (lf 102261292974138) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569923) (lf 7231862344203410636812) (lf 14698569923) (lf 14698569923)) (lf 9445881521099734106334)) (node (node (lf 10182981044251920580612) (lf 139648580960356) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8120639543) (lf 138546787418196) (lf 8120639543) (lf 8120639543)) (node (lf 1859683) (lf 8191291202118238208026) (lf 1859683) (lf 1859683)) (lf 3309873)) (node (node (lf 14832279693) (lf 98961684070446) (lf 14832279693) (lf 14832279693)) (node (lf 4765294659) (lf 1022421578547707918) (lf 4765294659) (lf 4765294659)) (node (lf 7584194605) (lf 1153025970023153712) (lf 7584194605) (lf 7584194605)) (lf 3424633))) (node (node (node (lf 1155205) (lf 1080966174076698682) (lf 1155205) (lf 1155205)) (node (lf 12416524453) (lf 98964100382772) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132620) (lf 1022425978875985968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7852564533)) (node (node (lf 113810124972175) (lf 918833290633904180) (lf 113810124972175) (lf 113810124972175)) (node (lf 12148170899) (lf 112155958083660) (lf 12148170899) (lf 12148170899)) (node (lf 991257) (lf 6125039686479826386958) (lf 991257) (lf 991257)) (lf 3514795)) (node (node (lf 819742003734659206) (lf 8043591158634331406380) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911211163) (lf 126450683117654) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108608413863) (lf 7674674284960909033504) (lf 128108608413863) (lf 128108608413863)) (lf 3260743)) (node (node (lf 87421577519247) (lf 113255335444526) (lf 87421577519247) (lf 87421577519247)) (node (lf 112163408068740) (lf 1022425976996937748) (lf 112163408068740) (lf 112163408068740)) (node (lf 7584211023) (lf 7674701319752812838968) (lf 7584211023) (lf 7584211023)) (lf 3539327))) (node (node (node (lf 79791760605869320014184452) (lf 8926298196) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 837764100167843978) (lf 927841586850152502) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 122609439662223) (lf 140749837197368) (lf 122609439662223) (lf 122609439662223)) (lf 8121147497)) (node (node (lf 5436088337) (lf 102265185566778) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025301) (lf 1135019264605880396) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224362949183415074970) (lf 6493992585651732906004) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211535)) (node (node (lf 12416393365) (lf 9371864818334892130348) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 138546787582052) (lf 1564735) (lf 1564735)) (node (lf 108807751488355205487591464) (lf 140752253616160) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3391835)) (node (node (lf 88521290481808) (lf 119854821228590) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047028807) (lf 1022439171270885398) (lf 7047028807) (lf 7047028807)) (node (lf 13577312605488510992464) (lf 8560226106682844512324) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1135001673023848492))) (node (node (node (lf 1138699) (lf 139647037456484) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 1144014369366933558) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178595533) (lf 140752723689542) (lf 132505178595533) (lf 132505178595533)) (lf 1153060609606975708)) (node (node (lf 3422724115) (lf 10604183636) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091763) (lf 1080977168320561230) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364451407) (lf 7674593214670058078230) (lf 69825364451407) (lf 69825364451407)) (lf 3195163)) (node (node (lf 120407194820755) (lf 1135001672419557420) (lf 120407194820755) (lf 120407194820755)) (node (lf 139650796044470) (lf 1022418279878557708) (lf 139650796044470) (lf 139650796044470)) (node (lf 109412288176133264657432618) (lf 7674701309857208188966) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3309929)) (node (node (lf 810740302977712260) (lf 819754096281436212) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6107537483) (lf 828750300621242400) (lf 6107537483) (lf 6107537483)) (lf 8892402629997261095088) (lf 139647037456430))))) (node (node (node (node (node (lf 155653) (lf 98964972666932) (lf 155653) (lf 155653)) (node (lf 56628540137507) (lf 9297996781644673400884) (lf 56628540137507) (lf 56628540137507)) (node (lf 13758980235) (lf 124809335013408) (lf 13758980235) (lf 13758980235)) (lf 958547)) (node (node (lf 10403029131) (lf 1135039056419192944) (lf 10403029131) (lf 10403029131)) (node (lf 34637770743823) (lf 927843783591706682) (lf 34637770743823) (lf 34637770743823)) (node (lf 132505178579089) (lf 124809469722718) (lf 132505178579089) (lf 132505178579089)) (lf 14093884496544902529086)) (node (node (lf 10403094675) (lf 139648580960342) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 131948912230484) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202699514015) (lf 7674701301061115166742) (lf 140202699514015) (lf 140202699514015)) (lf 3260709)) (node (node (lf 120409073868939) (lf 94566053871660) (lf 120409073868939) (lf 120409073868939)) (node (lf 516145) (lf 124809334849548) (lf 516145) (lf 516145)) (node (lf 1958115) (lf 7010591507102250238000) (lf 1958115) (lf 1958115)) (lf 3375473))) (node (node (node (lf 1204363) (lf 837769595174993974) (lf 1204363) (lf 1204363)) (node (lf 3288670245) (lf 981883680853753908) (lf 3288670245) (lf 3288670245)) (node (lf 121509793849541) (lf 1022421580158320678) (lf 121509793849541) (lf 121509793849541)) (lf 1728691)) (node (node (lf 9731940491) (lf 100066161770542) (lf 9731940491) (lf 9731940491)) (node (lf 1080961228892078224) (lf 981886980059775034) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6376054855) (lf 8560081960708442816524) (lf 6376054855) (lf 6376054855)) (lf 141304359002353)) (node (node (lf 810731505810817156) (lf 94563771727916) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107974297) (lf 131949449314388) (lf 101717107974297) (lf 101717107974297)) (node (lf 1859747) (lf 6494001599448057430048) (lf 1859747) (lf 1859747)) (lf 3391803)) (node (node (lf 120957017686156) (lf 100061195714606) (lf 120957017686156) (lf 120957017686156)) (node (lf 13624729795) (lf 1022439170734014478) (lf 13624729795) (lf 13624729795)) (node (lf 8389500973) (lf 8560181059691454447664) (lf 8389500973) (lf 8389500973)) (lf 3391869))) (node (node (node (lf 122887) (lf 1144016568860000314) (lf 122887) (lf 122887)) (node (lf 1400875) (lf 1080962874669400116) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 140749300326448) (lf 44535523106831) (lf 44535523106831)) (lf 8121147495)) (node (node (lf 927828394321764486) (lf 98966650519604) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12550824083) (lf 1135019264605585484) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844703002650) (lf 1153009475066789902) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227913)) (node (node (lf 204823) (lf 819749695819005996) (lf 204823) (lf 204823)) (node (lf 9224227823600260169882) (lf 138546787582038) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 62129454243941) (lf 7674701306558673305632) (lf 62129454243941) (lf 62129454243941)) (lf 3457357)) (node (node (lf 122606218043535) (lf 1080977167783411758) (lf 122606218043535) (lf 122606218043535)) (node (lf 98530627489893313900199942) (lf 140752723279892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523735119) (lf 8191291218610912624696) (lf 8523735119) (lf 8523735119)) (lf 94566925844524))) (node (node (node (lf 1187973) (lf 9060679764) (lf 1187973) (lf 1187973)) (node (lf 3020201997) (lf 100063611879478) (lf 3020201997) (lf 3020201997)) (node (lf 8781650092016033906830) (lf 1044959920871243838) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1040507)) (node (node (lf 14026940559) (lf 112160790216780) (lf 14026940559) (lf 14026940559)) (node (lf 1098977826827436180) (lf 1135020364117213262) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353229) (lf 1153018271562596372) (lf 16980353229) (lf 16980353229)) (lf 3227925)) (node (node (lf 1270064574753816586) (lf 94563772039212) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8523341879) (lf 1144040757646000230) (lf 8523341879) (lf 8523341879)) (node (lf 1080992019110232232) (lf 8191147092427720228900) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3408225)) (node (node (lf 12013838499) (lf 139646433263662) (lf 12013838499) (lf 12013838499)) (node (lf 7047094345) (lf 1022418280818081818) (lf 7047094345) (lf 7047094345)) (node (lf 141303419363505) (lf 999920076843630662) (lf 141303419363505) (lf 141303419363505)) (lf 102263507337262)))) (node (node (node (node (lf 548871) (lf 98964972798004) (lf 548871) (lf 548871)) (node (lf 88859811120685952419553286) (lf 918833285802065972) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698504387) (lf 1022408385884373028) (lf 14698504387) (lf 14698504387)) (lf 111830139851395718072385586)) (node (node (lf 11476787339) (lf 1144052852743716988) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 102260353433658) (lf 1450033) (lf 1450033)) (node (lf 1080978823360086160) (lf 140752723886174) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 141304358953183)) (node (node (lf 12013723795) (lf 119857371611226) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 119853479051348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1144036915530023070) (lf 140752253534230) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3227943)) (node (node (lf 14832378011) (lf 9371981911925203976236) (lf 14832378011) (lf 14832378011)) (node (lf 4228259873) (lf 1022398488803180558) (lf 4228259873) (lf 4228259873)) (node (lf 1859755) (lf 8191183127821809025072) (lf 1859755) (lf 1859755)) (lf 3482023))) (node (node (node (lf 1597587) (lf 1144014369970962486) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 1144013269855010868) (lf 7046832169) (lf 7046832169)) (node (lf 130306960662733) (lf 124809335062566) (lf 130306960662733) (lf 130306960662733)) (lf 8121131109)) (node (node (lf 7527046280383705464964) (lf 10603905070) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 1144016568390025274) (lf 1466419) (lf 1466419)) (node (lf 712789) (lf 1153029266142167052) (lf 712789) (lf 712789)) (lf 141304291885296)) (node (node (lf 84023517546404981246148614) (lf 1144008871808188460) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 833265998702641304) (lf 139646433427540) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 107598678076773038304280644) (lf 7231916398394055458848) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3350935)) (node (node (lf 122606352326811) (lf 1144014369366392878) (lf 122606352326811) (lf 122606352326811)) (node (lf 1613893) (lf 1022405086275698708) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 8560226095687728234544) (lf 16175177901) (lf 16175177901)) (lf 3506557))) (node (node (node (lf 1171591) (lf 112159246434380) (lf 1171591) (lf 1171591)) (node (lf 3959808043) (lf 837769591886659638) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465358) (lf 855785090914435128) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523800631)) (node (node (lf 2214731791) (lf 1135006072748081204) (lf 2214731791) (lf 2214731791)) (node (lf 31339638464533) (lf 1035940071327170636) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610379350219) (lf 1153029266276384782) (lf 122610379350219) (lf 122610379350219)) (lf 3178765)) (node (node (lf 3825475609) (lf 8855274919476792344620) (lf 3825475609) (lf 3825475609)) (node (lf 3959857197) (lf 1080983765390327898) (lf 3959857197) (lf 3959857197)) (node (lf 62129454243913) (lf 7674737335355692335136) (lf 62129454243913) (lf 62129454243913)) (lf 3490127)) (node (node (lf 8191075032088930599054) (lf 8053751854) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486430125394151096454) (lf 1022408384944848918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114734831) (lf 1153043562746331192) (lf 17114734831) (lf 17114734831)) (lf 927836086473162759))) (node (node (node (lf 1253521) (lf 9060679766) (lf 1253521) (lf 1253521)) (node (lf 97318390243469) (lf 100063611895862) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434573) (lf 1022439174357893188) (lf 62127843434573) (lf 62127843434573)) (lf 2089211)) (node (node (lf 11879587985) (lf 1135020366399242318) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930775) (lf 1144027563506188366) (lf 34638441930775) (lf 34638441930775)) (node (lf 6376087631) (lf 140752253517844) (lf 6376087631) (lf 6376087631)) (lf 3162391)) (node (node (lf 14698143899) (lf 1080958476085788716) (lf 14698143899) (lf 14698143899)) (node (lf 69823216705583) (lf 1022395190134030348) (lf 69823216705583) (lf 69823216705583)) (node (lf 893003) (lf 1153022670682914852) (lf 893003) (lf 893003)) (lf 3391845)) (node (node (lf 55528894341157) (lf 138546787581998) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 124809334964250) (lf 15638012103) (lf 15638012103)) (node (lf 132507057660081) (lf 140752254009424) (lf 132507057660081) (lf 132507057660081)) (lf 9060401198)))) (node (node (node (node (lf 286739) (lf 1035926879402246196) (lf 286739) (lf 286739)) (node (lf 8486322021408760414342) (lf 9371864822732938641460) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 1022425978070679588) (lf 44535388872717) (lf 44535388872717)) (lf 2007251)) (node (node (lf 7453250302387237781643) (lf 837764099294576684) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 1135009369000935482) (lf 7583703085) (lf 7583703085)) (node (lf 6107619411) (lf 6493974566855176880140) (lf 6107619411) (lf 6107619411)) (lf 141304358756543)) (node (node (lf 7748434236364146507923) (lf 131951999451236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 126450683117652) (lf 1515577) (lf 1515577)) (node (lf 6376005665) (lf 8560081968405024210970) (lf 6376005665) (lf 6376005665)) (lf 3408175)) (node (node (lf 10805747853) (lf 9372080991117006307372) (lf 10805747853) (lf 10805747853)) (node (lf 3825606689) (lf 1022408384407977998) (lf 3825606689) (lf 3825606689)) (node (lf 7584194661) (lf 990896383437815856) (lf 7584194661) (lf 7584194661)) (lf 3506547))) (node (node (node (lf 172037) (lf 102263507566650) (lf 172037) (lf 172037)) (node (lf 12416524455) (lf 9371927873127721943092) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898132676) (lf 1022418282294476848) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8389566549)) (node (node (lf 81605370723237347941498886) (lf 139648580960302) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12282405043) (lf 1144016568390189114) (lf 12282405043) (lf 12282405043)) (node (lf 712729) (lf 1153049057351761932) (lf 712729) (lf 712729)) (lf 3195139)) (node (node (lf 711652314142883974) (lf 7600869300864496861228) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228341787) (lf 1080983764853276758) (lf 4228341787) (lf 4228341787)) (node (lf 57731273252903) (lf 8191147090228696973344) (lf 57731273252903) (lf 57731273252903)) (lf 3342661)) (node (node (lf 105014166282383) (lf 1144016568389681198) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681115941660810297348) (lf 1022418280415428628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1957999) (lf 8560289146082511536176) (lf 1957999) (lf 1957999)) (lf 3441023))) (node (node (node (lf 204817) (lf 8926183508) (lf 204817) (lf 204817)) (node (lf 11611234443) (lf 918834385179476022) (lf 11611234443) (lf 11611234443)) (node (lf 114912858267791) (lf 124809335210040) (lf 114912858267791) (lf 114912858267791)) (lf 17114783975)) (node (node (lf 3288473613) (lf 100066162311222) (lf 3288473613) (lf 3288473613)) (node (lf 99517816152213) (lf 1035940072535146572) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675210) (lf 5903633724897170210836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293453)) (node (node (lf 10805780631) (lf 7600977387255553949740) (lf 10805780631) (lf 10805780631)) (node (lf 1024045) (lf 1144040757645852772) (lf 1024045) (lf 1024045)) (node (lf 66527500738601) (lf 8560226086891635212320) (lf 66527500738601) (lf 66527500738601)) (lf 3211609)) (node (node (lf 270353) (lf 8053768238) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 1022425977131155478) (lf 1646665) (lf 1646665)) (node (lf 17114718415) (lf 999920076306759742) (lf 17114718415) (lf 17114718415)) (lf 1080958477495304236))) (node (node (node (lf 1646745) (lf 131950321729636) (lf 1646745) (lf 1646745)) (node (lf 8707655931444491223180) (lf 1035927977907241014) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7583965201) (lf 124809335324742) (lf 7583965201) (lf 7583965201)) (lf 1711436586065756268)) (node (node (lf 1204243) (lf 10604019796) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 1144027563506303054) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523604047) (lf 990879889018322966) (lf 8523604047) (lf 8523604047)) (lf 3293463)) (node (node (lf 14698111115) (lf 981879282807259180) (lf 14698111115) (lf 14698111115)) (node (lf 140200551866527) (lf 1022407284762116108) (lf 140200551866527) (lf 140200551866527)) (node (lf 909355) (lf 1153018272770555942) (lf 909355) (lf 909355)) (lf 3359079)) (node (node (lf 99517413531813) (lf 7600878312461798129716) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044949476249747652) (lf 1022413883174158368) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 141303419117745) (lf 140752388325470) (lf 141303419117745) (lf 141303419117745)) (lf 8053440519)))) (node (node (node (node (lf 1138821) (lf 1135006071070359604) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 8855364995867386429492) (lf 2751782949) (lf 2751782949)) (node (lf 12249124496039062568972) (lf 1044959919126413348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2023603)) (node (node (lf 9887797105876965343236) (lf 981879287370694700) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132503030833321) (lf 1035930175722405946) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569875) (lf 8191093036038052151308) (lf 14698569875) (lf 14698569875)) (lf 9445881521099734106302)) (node (node (lf 83418980840614172431630340) (lf 126454441377894) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136281) (lf 139646433263700) (lf 66524279136281) (lf 66524279136281)) (node (lf 827491) (lf 140752253567002) (lf 827491) (lf 827491)) (lf 3408183)) (node (node (lf 87971266199692) (lf 981883680853491758) (lf 87971266199692) (lf 87971266199692)) (node (lf 5570601027) (lf 1022424877082640398) (lf 5570601027) (lf 5570601027)) (node (lf 8389501029) (lf 7305793455477668479024) (lf 8389501029) (lf 8389501029)) (lf 3449251))) (node (node (node (lf 1220741) (lf 102262634921989) (lf 1220741) (lf 1220741)) (node (lf 15637749925) (lf 1144013269855141940) (lf 15637749925) (lf 15637749925)) (node (lf 8707854107422429315212) (lf 1022431476434206768) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852433461)) (node (node (lf 113810124955787) (lf 927840489888661556) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550856883) (lf 981896874993287244) (lf 12550856883) (lf 12550856883)) (node (lf 12691900401952093700120) (lf 6493974567954688507918) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3547567)) (node (node (lf 1253401) (lf 8855247897879028072492) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078634) (lf 8053882966) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076870068535266394310) (lf 990893083829141536) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293511)) (node (node (lf 122606218076311) (lf 113255469662254) (lf 122606218076311) (lf 122606218076311)) (node (lf 112163609419908) (lf 1022431474555158548) (lf 112163609419908) (lf 112163609419908)) (node (lf 7584210991) (lf 990896383974686776) (lf 7584210991) (lf 7584210991)) (lf 98966650789940))) (node (node (node (lf 1187975) (lf 9060515924) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 100061330178102) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 140752723574840) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8121131113)) (node (node (lf 5436219409) (lf 1135009371282964538) (lf 5436219409) (lf 5436219409)) (node (lf 828761849185206420) (lf 1144026463994839116) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956382669815962) (lf 1153011674492731412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244303)) (node (node (lf 12416458905) (lf 927836086876094508) (lf 12416458905) (lf 12416458905)) (node (lf 4228341815) (lf 139646433427556) (lf 4228341815) (lf 4228341815)) (node (lf 131957033582792) (lf 1153043561135718432) (lf 131957033582792) (lf 131957033582792)) (lf 3440987)) (node (node (lf 1335331) (lf 1144034160575987758) (lf 1335331) (lf 1335331)) (node (lf 5436416069) (lf 1044959918186889238) (lf 5436416069) (lf 5436416069)) (node (lf 13577312605488510992432) (lf 1153035866970128452) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1144008872278605868))) (node (node (node (lf 1006739467) (lf 1144040758115811430) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349391) (lf 9372080996614564446262) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858316945) (lf 124809335406672) (lf 114912858316945) (lf 114912858316945)) (lf 1153060609606910172)) (node (node (lf 1812127763) (lf 138549069316180) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 1135020364117508174) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364418639) (lf 7674638250666331865110) (lf 69825364418639) (lf 69825364418639)) (lf 3244315)) (node (node (lf 102815008776331) (lf 1144008871808516140) (lf 102815008776331) (lf 102815008776331)) (node (lf 1144019321196298398) (lf 1022421578413490188) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1958125) (lf 8560226090190170095654) (lf 1958125) (lf 1958125)) (lf 3359083)) (node (node (lf 810742502000967812) (lf 9371765743541136310324) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6107553867) (lf 1022421579755667488) (lf 6107553867) (lf 6107553867)) (lf 9445818464107209818288) (lf 819754097153851444))))) (node (node (node (node (node (lf 90119) (lf 98961684070407) (lf 90119) (lf 90119)) (node (lf 56628540203047) (lf 9371783757939645825076) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198019) (lf 1022439171941974048) (lf 13893198019) (lf 13893198019)) (lf 974947)) (node (node (lf 11476770955) (lf 138547391594616) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 8043708259921224646714) (lf 34637770711055) (lf 34637770711055)) (node (lf 1080978823360118984) (lf 127558584336488) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 14093884496544902398014)) (node (node (lf 12013707411) (lf 119857371447386) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 8053768276) (lf 105015642742935) (lf 105015642742935)) (node (lf 139652943790286) (lf 990900779739562006) (lf 139652943790286) (lf 139652943790286)) (lf 3309861)) (node (node (lf 8043618172539877081226) (lf 1144008871808630828) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 516129) (lf 1022439170599796748) (lf 516129) (lf 516129)) (node (lf 1958091) (lf 7231952435987167510576) (lf 1958091) (lf 1958091)) (lf 3408241))) (node (node (node (lf 1335435) (lf 100064484425782) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 98962758074420) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301381) (lf 1022424878693253158) (lf 121510062301381) (lf 121510062301381)) (lf 9224480056518695862450)) (node (node (lf 11610988683) (lf 102265185058862) (lf 11610988683) (lf 11610988683)) (node (lf 131953275011216) (lf 981886981401952314) (lf 131953275011216) (lf 131953275011216)) (node (lf 6376054807) (lf 1153018271025725452) (lf 6376054807) (lf 6376054807)) (lf 141304291885296)) (node (node (lf 1237015) (lf 981879282806931500) (lf 1237015) (lf 1237015)) (node (lf 833265998702641304) (lf 1135039055815114836) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 59930430971973) (lf 7674593220167616217120) (lf 59930430971973) (lf 59930430971973)) (lf 3440955)) (node (node (lf 88521357615255) (lf 100061329932334) (lf 88521357615255) (lf 88521357615255)) (node (lf 14161600707) (lf 1044959917650018318) (lf 14161600707) (lf 14161600707)) (node (lf 7315497005) (lf 1153030368069730352) (lf 7315497005) (lf 7315497005)) (lf 3416479))) (node (node (node (lf 188423) (lf 1144016568994218042) (lf 188423) (lf 188423)) (node (lf 3154485291) (lf 9372026952319524274228) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784527) (lf 140752723509296) (lf 52232238784527) (lf 52232238784527)) (lf 8121147447)) (node (node (lf 927828394254614662) (lf 1035926880945750068) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1482805) (lf 1144026463994544204) (lf 1482805) (lf 1482805)) (node (lf 12765696389844702937114) (lf 6789194530728616263694) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3260681)) (node (node (lf 2214797333) (lf 819749698234925100) (lf 2214797333) (lf 2214797333)) (node (lf 483381) (lf 139646433427542) (lf 483381) (lf 483381)) (node (lf 66527500755045) (lf 990896382364074016) (lf 66527500755045) (lf 66527500755045)) (lf 3490125)) (node (node (lf 122608365592727) (lf 113257751363630) (lf 122608365592727) (lf 122608365592727)) (node (lf 98531217785703672605851654) (lf 1022401787874983958) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735087) (lf 1153035866164822072) (lf 8523735087) (lf 8523735087)) (lf 810742499852582956))) (node (node (node (lf 1253509) (lf 9060515926) (lf 1253509) (lf 1253509)) (node (lf 97318390292645) (lf 1144014369366638646) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 1022425980218163268) (lf 1712209) (lf 1712209)) (lf 1007707)) (node (node (lf 10805715085) (lf 981897979068366926) (lf 10805715085) (lf 10805715085)) (node (lf 1098979476296204436) (lf 981897974504931406) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 138553297944780) (lf 1153022669609173012) (lf 138553297944780) (lf 138553297944780)) (lf 3277077)) (node (node (lf 10671579283) (lf 981879282807242796) (lf 10671579283) (lf 10671579283)) (node (lf 8523341871) (lf 9372081023002843512934) (lf 8523341871) (lf 8523341871)) (node (lf 131957033337000) (lf 8560081973902582349860) (lf 131957033337000) (lf 131957033337000)) (lf 3473761)) (node (node (lf 11476983971) (lf 1080990361923141678) (lf 11476983971) (lf 11476983971)) (node (lf 860233) (lf 1022424877887946778) (lf 860233) (lf 860233)) (node (lf 132507191877809) (lf 140752253927494) (lf 132507191877809) (lf 132507191877809)) (lf 8926167086)))) (node (node (node (node (lf 155659) (lf 98962757812231) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 918833286741590068) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698504331) (lf 1022413883442593828) (lf 14698504331) (lf 14698504331)) (lf 2023669)) (node (node (lf 13624270987) (lf 1144052852877934716) (lf 13624270987) (lf 13624270987)) (node (lf 3288719405) (lf 102261292957754) (lf 3288719405) (lf 3288719405)) (node (lf 1080978823225868432) (lf 140753059471464) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 141304358953151)) (node (node (lf 14161207443) (lf 1135026963469008986) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 119854821228628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 139652943691934) (lf 1153043560464629782) (lf 139652943691934) (lf 139652943691934)) (lf 3260711)) (node (node (lf 10403094669) (lf 9372026947921477763116) (lf 10403094669) (lf 10403094669)) (node (lf 466993) (lf 1022399588314824718) (lf 466993) (lf 466993)) (node (lf 2056395) (lf 8560118009296671146032) (lf 2056395) (lf 2056395)) (lf 3359091))) (node (node (node (lf 1597603) (lf 102260219002885) (lf 1597603) (lf 1597603)) (node (lf 7046897705) (lf 981883680853770292) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301325) (lf 1022439172344627238) (lf 121510062301325) (lf 121510062301325)) (lf 8121131093)) (node (node (lf 1171471) (lf 119857371365422) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 1035930176930496570) (lf 3691421747) (lf 3691421747)) (node (lf 8120885333) (lf 8191291194421656813580) (lf 8120885333) (lf 8120885333)) (lf 17249059056)) (node (node (lf 10256777044238889312262) (lf 6715425585324827770924) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717040758936) (lf 1144052852273938516) (lf 101717040758936) (lf 101717040758936)) (node (lf 107598678076773038304280612) (lf 7305703374689027883040) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522881)) (node (node (lf 88521357582479) (lf 102260219002926) (lf 88521357582479) (lf 88521357582479)) (node (lf 55531042086981) (lf 1022407285298987028) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980484301) (lf 1153035865627951152) (lf 16980484301) (lf 16980484301)) (lf 3359103))) (node (node (node (lf 1237127) (lf 1035940073541779532) (lf 1237127) (lf 1237127)) (node (lf 3154468875) (lf 837769592020877366) (lf 3154468875) (lf 3154468875)) (node (lf 122609573945547) (lf 1022421581366280248) (lf 122609573945547) (lf 122609573945547)) (lf 7986798679)) (node (node (lf 3288473615) (lf 1144013272002838580) (lf 3288473615) (lf 3288473615)) (node (lf 3557072917) (lf 112158239916108) (lf 3557072917) (lf 3557072917)) (node (lf 122610379350171) (lf 1153035863346249742) (lf 122610379350171) (lf 122610379350171)) (lf 3195149)) (node (node (lf 270361) (lf 837764096744439852) (lf 270361) (lf 270361)) (node (lf 8389091373) (lf 1135026961187274842) (lf 8389091373) (lf 8389091373)) (node (lf 62129454243881) (lf 1153030366995988512) (lf 62129454243881) (lf 62129454243881)) (lf 3178833)) (node (node (lf 8191210140627843104918) (lf 139646433132590) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035937878814244998) (lf 1022413882503069718) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175194319) (lf 1153049060304551992) (lf 16175194319) (lf 16175194319)) (lf 94563637493765))) (node (node (node (lf 1384593) (lf 138547391594582) (lf 1384593) (lf 1384593)) (node (lf 130304007577765) (lf 981884782378696758) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965263) (lf 1044959921273897028) (lf 7583965263) (lf 7583965263)) (lf 2056411)) (node (node (lf 14027071633) (lf 1144027565653999694) (lf 14027071633) (lf 14027071633)) (node (lf 31339772698647) (lf 981897976518230094) (lf 31339772698647) (lf 31339772698647)) (node (lf 8523604059) (lf 1153043560330412052) (lf 8523604059) (lf 8523604059)) (lf 3211543)) (node (node (lf 12550627475) (lf 94566053740588) (lf 12550627475) (lf 12550627475)) (node (lf 69823216672815) (lf 1022398488668962828) (lf 69823216672815) (lf 69823216672815)) (node (lf 892971) (lf 8560226089090658467876) (lf 892971) (lf 892971)) (lf 3424613)) (node (node (lf 88253503491431971867082756) (lf 139646433427502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399365) (lf 1044959918455324698) (lf 14027399365) (lf 14027399365)) (node (lf 141303419314385) (lf 8560289163674697580624) (lf 141303419314385) (lf 141303419314385)) (lf 119855693643822)))) (node (node (node (node (lf 548883) (lf 1080962875541815348) (lf 548883) (lf 548883)) (node (lf 1035927981128999046) (lf 927840485056823348) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 59928551661581) (lf 1022431475628900388) (lf 59928551661581) (lf 59928551661581)) (lf 2007219)) (node (node (lf 1155085) (lf 918828892587393068) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 1144016568389894202) (lf 7583703081) (lf 7583703081)) (node (lf 6107586627) (lf 6789122472035066576908) (lf 6107586627) (lf 6107586627)) (lf 140204310257855)) (node (node (lf 1220629) (lf 10604183652) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 131948912345172) (lf 3825655861) (lf 3825655861)) (node (lf 663585) (lf 1153018271965249562) (lf 663585) (lf 663585)) (lf 3440943)) (node (node (lf 14832378005) (lf 819754091852234798) (lf 14832378005) (lf 14832378005)) (node (lf 1441185969377509408) (lf 1022413881966198798) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 8389533805) (lf 8191210149419573297200) (lf 8389533805) (lf 8389533805)) (lf 3252619))) (node (node (node (lf 303109) (lf 981886982274367546) (lf 303109) (lf 303109)) (node (lf 15637749927) (lf 1035926877187637300) (lf 15637749927) (lf 15637749927)) (node (lf 8117504253868195217548) (lf 1022421580829409328) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8389566517)) (node (node (lf 9961593105863934074886) (lf 819754098831573044) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12550840499) (lf 9372080998813587701818) (lf 12550840499) (lf 12550840499)) (node (lf 991317) (lf 1153002877996924942) (lf 991317) (lf 991317)) (lf 3260675)) (node (node (lf 819738705199775878) (lf 810742496564248620) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 94905178124557991190806554) (lf 119854821228630) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 108203214782563847118798918) (lf 8560081971703559094304) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162439)) (node (node (lf 122606352326799) (lf 112155958018094) (lf 122606352326799) (lf 122606352326799)) (node (lf 918844288368394372) (lf 1022421578950361108) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584211047) (lf 1153043562209460272) (lf 7584211047) (lf 7584211047)) (lf 3473791))) (node (node (node (lf 335889) (lf 9060401236) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 918834386253217846) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945487) (lf 1022439173552586808) (lf 122609573945487) (lf 122609573945487)) (lf 17114783927)) (node (node (lf 5435957261) (lf 1135007172259708982) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 9371981929517390020684) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675162) (lf 1153006176934510612) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326221)) (node (node (lf 12416393367) (lf 918828887621337132) (lf 12416393367) (lf 12416393367)) (node (lf 8389042221) (lf 131949449314404) (lf 8389042221) (lf 8389042221)) (node (lf 66528037642281) (lf 1153035864554209312) (lf 66528037642281) (lf 66528037642281)) (lf 3277145)) (node (node (lf 10805829785) (lf 139646433148974) (lf 10805829785) (lf 10805829785)) (node (lf 4899528773) (lf 1022431474689376278) (lf 4899528773) (lf 4899528773)) (node (lf 1974385) (lf 140752253861950) (lf 1974385) (lf 1974385)) (lf 1080958476085460999))) (node (node (node (lf 1646761) (lf 138547391594596) (lf 1646761) (lf 1646761)) (node (lf 1062946280693907596) (lf 9371981917422762115126) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901283135817486237712) (lf 1022439174492110918) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 9445872513900345131228)) (node (node (lf 1543675923) (lf 126454441230420) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 1035941172046774350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232909938767) (lf 1153009475603660822) (lf 52232909938767) (lf 52232909938767)) (lf 3326231)) (node (node (lf 14698373275) (lf 1080958476085805100) (lf 14698373275) (lf 14698373275)) (node (lf 140200551833759) (lf 1022408384273760268) (lf 140200551833759) (lf 140200551833759)) (node (lf 811083) (lf 7674674288259443916838) (lf 811083) (lf 811083)) (lf 3424615)) (node (node (lf 6641602578041397330052) (lf 819754093865517108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663051) (lf 828750299010629664) (lf 1663051) (lf 1663051)) (node (lf 9445818464107210014928) (lf 1153049062854688862) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 9060679726)))) (node (node (node (node (lf 1138823) (lf 1144013270325116980) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 927840487338524724) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082885) (lf 140752723410980) (lf 114912724082885) (lf 114912724082885)) (lf 2056419)) (node (node (lf 81000834017446539126980612) (lf 94568604172332) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030833297) (lf 1080966172667199546) (lf 132503030833297) (lf 132503030833297)) (node (lf 119860928987282) (lf 1153011673955860492) (lf 119860928987282) (lf 119860928987282)) (lf 9445881521099733975230)) (node (node (lf 10182981059645284720644) (lf 139648580960376) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8120639541) (lf 1080990361923141716) (lf 8120639541) (lf 8120639541)) (node (lf 843875) (lf 1153043560733065242) (lf 843875) (lf 843875)) (lf 3424567)) (node (node (lf 120957017735316) (lf 98962757812270) (lf 120957017735316) (lf 120957017735316)) (node (lf 13356277955) (lf 1022425976594284558) (lf 13356277955) (lf 13356277955)) (node (lf 7315693645) (lf 8560172052492199690288) (lf 7315693645) (lf 7315693645)) (lf 3187075))) (node (node (node (lf 1351813) (lf 102263507845178) (lf 1351813) (lf 1351813)) (node (lf 12416589993) (lf 8855473082258443518004) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898083468) (lf 124809335144496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16980549813)) (node (node (lf 711647915559436422) (lf 98966650388532) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12282388643) (lf 112156897607756) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 6789122473134578204686) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 1677910037) (lf 810742498980167724) (lf 1677910037) (lf 1677910037)) (node (lf 1126004372998078618) (lf 139646433263702) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076870068535266394278) (lf 8191183119025716002848) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342663)) (node (node (lf 105014032031887) (lf 981897974504865838) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 124809334915092) (lf 1630279) (lf 1630279)) (node (lf 8523735143) (lf 1153025970560024632) (lf 8523735143) (lf 8523735143)) (lf 10603888645))) (node (node (node (lf 1253511) (lf 126452897726548) (lf 1253511) (lf 1253511)) (node (lf 3288703013) (lf 981884780365381686) (lf 3288703013) (lf 3288703013)) (node (lf 8781587041621250719886) (lf 1022424880303865918) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8121032761)) (node (node (lf 9731956877) (lf 927853684028194892) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319140) (lf 113255469711438) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103053766861) (lf 1153012774004375572) (lf 139103053766861) (lf 139103053766861)) (lf 3260687)) (node (node (lf 1269787) (lf 927836087949836332) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 1144052852273938532) (lf 4228341807) (lf 4228341807)) (node (lf 131957033582760) (lf 1153049058693939232) (lf 131957033582760) (lf 131957033582760)) (lf 3473755)) (node (node (lf 2617548835) (lf 126450683117614) (lf 2617548835) (lf 2617548835)) (node (lf 598085) (lf 140752723296278) (lf 598085) (lf 598085)) (node (lf 13577312605488510795824) (lf 140752253911108) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1144008872412823596))) (node (node (node (lf 1812045835) (lf 1144040758250029158) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994343) (lf 918836584336949306) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178595529) (lf 1022439175163199568) (lf 132505178595529) (lf 132505178595529)) (lf 1139548161054703836)) (node (node (lf 3422740499) (lf 139648580960340) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091751) (lf 119852807929940) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202699612367) (lf 1153018271696814102) (lf 140202699612367) (lf 140202699612367)) (lf 3277083)) (node (node (lf 120407194820747) (lf 8855419034664868462636) (lf 120407194820747) (lf 120407194820747)) (node (lf 139650796044446) (lf 1022424876948422668) (lf 139650796044446) (lf 139650796044446)) (node (lf 1941731) (lf 1153035864956862502) (lf 1941731) (lf 1941731)) (lf 3391851)) (node (node (lf 1368103) (lf 7600896326860307644468) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 1022424878290599968) (lf 13893214411) (lf 13893214411)) (lf 9445818464106941382832) (lf 819754097288069172))))) (node (node (node (node (node (lf 155655) (lf 98964972683316) (lf 155655) (lf 155655)) (node (lf 88858040197222780681601030) (lf 7600977391653600460852) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698537163) (lf 1044959918857977888) (lf 14698537163) (lf 14698537163)) (lf 974931)) (node (node (lf 13624254603) (lf 139646903238776) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 927843784531230778) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 941365585509941392) (lf 17181728988) (lf 941365585509941392) (lf 941365585509941392)) (lf 14093884496544365527102)) (node (node (lf 14161191059) (lf 1035947771666677850) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 138546787303508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610177917086) (lf 1153035863883120662) (lf 122610177917086) (lf 122610177917086)) (lf 3162407)) (node (node (lf 10805797013) (lf 8855473077860397006892) (lf 10805797013) (lf 10805797013)) (node (lf 4228325425) (lf 1044959917515800588) (lf 4228325425) (lf 4228325425)) (node (lf 1958059) (lf 7674674293757002055728) (lf 1958059) (lf 1958059)) (lf 3441009))) (node (node (node (lf 1597579) (lf 100064484589622) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 1035926877187506228) (lf 7046766629) (lf 7046766629)) (node (lf 130306155323589) (lf 1022425978204897318) (lf 130306155323589) (lf 130306155323589)) (lf 2007157)) (node (node (lf 13758472331) (lf 113260301500462) (lf 13758472331) (lf 13758472331)) (node (lf 131953274978448) (lf 9371927876426256826426) (lf 131953274978448) (lf 131953274978448)) (node (lf 5839052823) (lf 7231952416195958210572) (lf 5839052823) (lf 5839052823)) (lf 141304291885296)) (node (node (lf 10256632912558071889926) (lf 1080958476085477420) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717040857256) (lf 1144046255204073556) (lf 101717040857256) (lf 101717040857256)) (node (lf 64328477483077) (lf 1153012774809681952) (lf 64328477483077) (lf 64328477483077)) (lf 3277117)) (node (node (lf 88521357615247) (lf 1080963973643681838) (lf 88521357615247) (lf 88521357615247)) (node (lf 14161633475) (lf 140752723230734) (lf 14161633475) (lf 14161633475)) (node (lf 16980517101) (lf 990906279042613296) (lf 16980517101) (lf 16980517101)) (lf 3441021))) (node (node (node (lf 319495) (lf 112159112200268) (lf 319495) (lf 319495)) (node (lf 3959791659) (lf 1144013269855305780) (lf 3959791659) (lf 3959791659)) (node (lf 52232104501263) (lf 140749300523056) (lf 52232104501263) (lf 52232104501263)) (lf 8523800679)) (node (node (lf 1187857) (lf 1080962877219536948) (lf 1187857) (lf 1187857)) (node (lf 3825639461) (lf 112158239801420) (lf 3825639461) (lf 3825639461)) (node (lf 12765696388194831515674) (lf 1153018271159943182) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293449)) (node (node (lf 3825410069) (lf 9371765739143089799212) (lf 3825410069) (lf 3825410069)) (node (lf 483373) (lf 119854821310554) (lf 483373) (lf 483373)) (node (lf 57731273498665) (lf 1153025968949411872) (lf 57731273498665) (lf 57731273498665)) (lf 3408207)) (node (node (lf 122608365592719) (lf 5772050478) (lf 122608365592719) (lf 122608365592719)) (node (lf 98531217821732469624815622) (lf 1022405086409916438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449731119) (lf 999920075904106552) (lf 7449731119) (lf 7449731119)) (lf 819749699107340332))) (node (node (node (lf 1384581) (lf 126452897726550) (lf 1384581) (lf 1384581)) (node (lf 97318390292621) (lf 981884780365398070) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523156041) (lf 1022431477776384068) (lf 44535523156041) (lf 44535523156041)) (lf 1007675)) (node (node (lf 11879456909) (lf 1080977170870698062) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 1035941170838683726) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 8191291198819703324692) (lf 1826911) (lf 1826911)) (lf 3293461)) (node (node (lf 10671579275) (lf 94564711563308) (lf 10671579275) (lf 10671579275)) (node (lf 34638576148527) (lf 1135039055815180400) (lf 34638576148527) (lf 34638576148527)) (node (lf 909421) (lf 1153018272636338212) (lf 909421) (lf 909421)) (lf 3490145)) (node (node (lf 8338730055520019054755) (lf 126451891093550) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 1022425977399590938) (lf 13490512069) (lf 13490512069)) (node (lf 132507057856721) (lf 1153043563685855302) (lf 132507057856721) (lf 132507057856721)) (lf 8926183470)))) (node (node (node (node (lf 286731) (lf 98965107015732) (lf 286731) (lf 286731)) (node (lf 819747502366670982) (lf 8855355988668131672116) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8043708269824413548682) (lf 1022418281489170468) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056437)) (node (node (lf 11476885643) (lf 94568603566124) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688749) (lf 1080966172667183162) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 1153002877862707212) (lf 1728595) (lf 1728595)) (lf 141304358887647)) (node (node (lf 12013756563) (lf 1144034162723766362) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1135026961187029076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778321) (lf 990879889286758426) (lf 778321) (lf 778321)) (lf 3309863)) (node (node (lf 14832328853) (lf 1135001672419835948) (lf 14832328853) (lf 14832328853)) (node (lf 466977) (lf 1022401787338113038) (lf 466977) (lf 466977)) (node (lf 1663147) (lf 1153022671488221232) (lf 1663147) (lf 1663147)) (lf 3391859))) (node (node (node (lf 7158066364012550996100) (lf 102263507550266) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 98964100268084) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323533) (lf 1044959919260631078) (lf 130306155323533) (lf 130306155323533)) (lf 8121131061)) (node (node (lf 9961448974183116652550) (lf 126454441230382) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959857203) (lf 1080966173204283450) (lf 3959857203) (lf 3959857203)) (node (lf 712777) (lf 1153035863212032012) (lf 712777) (lf 712777)) (lf 17249042672)) (node (node (lf 100615985488019) (lf 6862999537914772619308) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716906541208) (lf 119853479051350) (lf 101716906541208) (lf 101716906541208)) (node (lf 107598678076771388835266596) (lf 7674638256163890004000) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178821)) (node (node (lf 105014166282391) (lf 102260353220654) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926090784102505085681668) (lf 1022408384810631188) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16980484269) (lf 999920075367235632) (lf 16980484269) (lf 16980484269)) (lf 3383707))) (node (node (node (lf 1368199) (lf 112159112495180) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 837769594302578742) (lf 11611234467) (lf 11611234467)) (node (lf 114912858300559) (lf 1022424879901212728) (lf 114912858300559) (lf 114912858300559)) (lf 7986798647)) (node (node (lf 5435957263) (lf 837769596852715574) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740197) (lf 1144026463994675276) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510733373595) (lf 140752253468686) (lf 121510733373595) (lf 121510733373595)) (lf 3244301)) (node (node (lf 466969) (lf 9297996777246626889772) (lf 466969) (lf 466969)) (node (lf 434221) (lf 1080990361923141732) (lf 434221) (lf 434221)) (node (lf 66527500754985) (lf 990906277968871456) (lf 66527500754985) (lf 66527500754985)) (lf 3244369)) (node (node (lf 1318945) (lf 119852807929902) (lf 1318945) (lf 1318945)) (node (lf 1035941177416278150) (lf 1022418280549646358) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 17114718439) (lf 8191291221909447508030) (lf 17114718439) (lf 17114718439)) (lf 94566926155820))) (node (node (node (lf 1646737) (lf 1080983766262743130) (lf 1646737) (lf 1646737)) (node (lf 792728653582860428) (lf 100063612010550) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965261) (lf 140752723673156) (lf 7583965261) (lf 7583965261)) (lf 2056379)) (node (node (lf 14027202705) (lf 10603905108) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 9371927887421373104206) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376054863) (lf 6493974572352735019030) (lf 6376054863) (lf 6376054863)) (lf 3227927)) (node (node (lf 14698111123) (lf 1135001672419541036) (lf 14698111123) (lf 14698111123)) (node (lf 105015911309471) (lf 1022399588180606988) (lf 105015911309471) (lf 105015911309471)) (node (lf 909411) (lf 1153043561404153892) (lf 909411) (lf 909411)) (lf 3457381)) (node (node (lf 88255274378863047984037892) (lf 1144052852273938478) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012101) (lf 1022407286104293408) (lf 15638012101) (lf 15638012101)) (node (lf 141303419314353) (lf 1153043564356943952) (lf 141303419314353) (lf 141303419314353)) (lf 131950321729582)))) (node (node (node (node (lf 548899) (lf 98964972961844) (lf 548899) (lf 548899)) (node (lf 1035927981061849222) (lf 927840485996347444) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124497688531386436) (lf 124809335046180) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2023651)) (node (node (lf 42334217707533) (lf 927836091842150444) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703057) (lf 981886979388653626) (lf 7583703057) (lf 7583703057)) (node (lf 6107586579) (lf 1153009474932572172) (lf 6107586579) (lf 6107586579)) (lf 140203773386943)) (node (node (lf 10182836929063844724740) (lf 138549069316196) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136309) (lf 8053882964) (lf 66524279136309) (lf 66524279136309)) (node (lf 193520355377184) (lf 1153022670011826202) (lf 193520355377184) (lf 193520355377184)) (lf 3457327)) (node (node (lf 14832377997) (lf 927840484519739438) (lf 14832377997) (lf 14832377997)) (node (lf 1597507) (lf 1022418280012775438) (lf 1597507) (lf 1597507)) (node (lf 7584194637) (lf 8560145030894435418160) (lf 7584194637) (lf 7584194637)) (lf 3408249))) (node (node (node (lf 565253) (lf 102263507681338) (lf 565253) (lf 565253)) (node (lf 11879653541) (lf 1080962874132430900) (lf 11879653541) (lf 11879653541)) (node (lf 8707800064226900869260) (lf 1022424879364341808) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7852564565)) (node (node (lf 9961593105863866925062) (lf 837768497341087796) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12148170915) (lf 927853681478058060) (lf 12148170915) (lf 12148170915)) (node (lf 991305) (lf 5903633721598635327502) (lf 991305) (lf 991305)) (lf 3416479)) (node (node (lf 819742003801809030) (lf 810742496698466348) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 105015911276699) (lf 1144034160575987798) (lf 105015911276699) (lf 105015911276699)) (node (lf 108203214782563847118798886) (lf 1153018272367902752) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211591)) (node (node (lf 122608365609119) (lf 112158239719470) (lf 122608365609119) (lf 122608365609119)) (node (lf 109964384813188) (lf 1022424877485293588) (lf 109964384813188) (lf 109964384813188)) (node (lf 8523751535) (lf 1153049059767681072) (lf 8523751535) (lf 8523751535)) (lf 3506559))) (node (node (node (lf 598033) (lf 6711574533) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 918834387595395126) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967695) (lf 1044959920468590648) (lf 131405666967695) (lf 131405666967695)) (lf 16577781943)) (node (node (lf 3288604689) (lf 1144014371514466358) (lf 3288604689) (lf 3288604689)) (node (lf 134702591025317) (lf 1080976068808933452) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956933029609626) (lf 1153009475469443092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162383)) (node (node (lf 10805780629) (lf 918828890037256236) (lf 10805780629) (lf 10805780629)) (node (lf 1423205655862738988) (lf 1144046255204073572) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 108807456308923179341512744) (lf 999920074293493792) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359067)) (node (node (lf 10805829777) (lf 119853479051310) (lf 10805829777) (lf 10805829777)) (node (lf 5436416071) (lf 124809334931478) (lf 5436416071) (lf 5436416071)) (node (lf 62129454063665) (lf 990906280384790596) (lf 62129454063665) (lf 62129454063665)) (lf 94566926450732))) (node (node (node (lf 7379454317793767374980) (lf 139646903238756) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062944631225090188) (lf 9372026953419035902006) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858317001) (lf 1044959921408114758) (lf 114912858317001) (lf 114912858317001)) (lf 1153060609606975724)) (node (node (lf 1812111379) (lf 131951999451220) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730988573316399126) (lf 9298194954321929224270) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825364451415) (lf 7305658333195195957270) (lf 69825364451415) (lf 69825364451415)) (lf 3162395)) (node (node (lf 102815008776339) (lf 94566053756972) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015844192414) (lf 1022413881831981068) (lf 105015844192414) (lf 105015844192414)) (node (lf 614443) (lf 8191183122324250886182) (lf 614443) (lf 614443)) (lf 3178857)) (node (node (lf 774711505958748292) (lf 8855256909476329340980) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5302231115) (lf 1022418281220735008) (lf 5302231115) (lf 5302231115)) (lf 9445818464107210014896) (lf 139646903238702)))) (node (node (node (node (lf 1204359) (lf 1144013269854748679) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 9298086853637220974644) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301387) (lf 1022413883576811558) (lf 121510062301387) (lf 121510062301387)) (lf 1859795)) (node (node (lf 9887797121270128132100) (lf 1135001674701570092) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318323159184) (lf 102262635151418) (lf 97318323159184) (lf 97318323159184)) (node (lf 46734814781461) (lf 6789194529629104635916) (lf 46734814781461) (lf 46734814781461)) (lf 9445881521099197104318)) (node (node (lf 12147925139) (lf 810742494416715820) (lf 12147925139) (lf 12147925139)) (node (lf 94300641405253634983526424) (lf 126451891093588) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1892579) (lf 6493992592248802672672) (lf 1892579) (lf 1892579)) (lf 3473719)) (node (node (lf 120957017735308) (lf 1080962874132037678) (lf 120957017735308) (lf 120957017735308)) (node (lf 13624713411) (lf 1022431474152505358) (lf 13624713411) (lf 13624713411)) (node (lf 7315693613) (lf 1153029268558086192) (lf 7315693613) (lf 7315693613)) (lf 3219847))) (node (node (node (lf 1613957) (lf 102262634921991) (lf 1613957) (lf 1613957)) (node (lf 15637815465) (lf 1035926878395613236) (lf 15637815465) (lf 15637815465)) (node (lf 1695823) (lf 1022439173015715888) (lf 1695823) (lf 1695823)) (lf 2023543)) (node (node (lf 7600770206283894702214) (lf 98966650404916) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12282388627) (lf 1035940071327039564) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905947) (lf 7674566188674247294990) (lf 52232909905947) (lf 52232909905947)) (lf 3178761)) (node (node (lf 2214797335) (lf 9297969755648862617644) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998013082) (lf 126451891093590) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076870067985174806694) (lf 8560118000500578123808) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375437)) (node (node (lf 122606218076303) (lf 113256409186350) (lf 122606218076303) (lf 122606218076303)) (node (lf 47834058006599) (lf 1022439171136667668) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927759) (lf 1153029269094957112) (lf 7449927759) (lf 7449927759)) (lf 10603888647))) (node (node (node (lf 1384583) (lf 131950321729620) (lf 1384583) (lf 1384583)) (node (lf 26941055082509) (lf 100062269702198) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297806) (lf 1022431477373730878) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13872496543863466164280)) (node (node (lf 10805715087) (lf 112160789938252) (lf 10805715087) (lf 10805715087)) (node (lf 1098979476296319124) (lf 1035941170838667342) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832853197) (lf 6789194534027151147028) (lf 14832853197) (lf 14832853197)) (lf 3178773)) (node (node (lf 50031738707979) (lf 8486430109994477797420) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341883) (lf 9372026979807314968678) (lf 8523341883) (lf 8523341883)) (node (lf 1080992019110232232) (lf 6789194542823244169252) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3490139)) (node (node (lf 11208532131) (lf 131948912345134) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 1022405086678351898) (lf 7047028805) (lf 7047028805)) (node (lf 13577312604388730732592) (lf 1153049061109858372) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 100064484048942))) (node (node (node (lf 1812062219) (lf 131950321795184) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 918836586618650682) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595473) (lf 1044959922079203408) (lf 132505178595473) (lf 132505178595473)) (lf 2089087)) (node (node (lf 5570224147) (lf 119857371365462) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091735) (lf 6711590996) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245034143) (lf 7674674279463350894614) (lf 122610245034143) (lf 122610245034143)) (lf 3195173)) (node (node (lf 120409073901723) (lf 981879284820557868) (lf 120409073901723) (lf 120409073901723)) (node (lf 139650796011678) (lf 1022425976460066828) (lf 139650796011678) (lf 139650796011678)) (node (lf 1941707) (lf 140752253665318) (lf 1941707) (lf 1941707)) (lf 3457387)) (node (node (lf 30239724216359) (lf 837768492375031860) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758980291) (lf 1022425977802244128) (lf 13758980291) (lf 13758980291)) (lf 9445818463007429755056) (lf 837768495663366196))))))
set_option maxRecDepth 524288 in
private def p23889 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a6a34fc66b0d3d1a6633586988d4319ac350472d8cd637e210ac04f042907de01e81f689af19b426b44d58cda13521a1c66f0685136e33684da89a719b426944d98cda136226ec4dd0e5919e6334867883cf148c0f343a98a420ea2060c04b0181031602580c48a7f147c29f4133809a04ca09ac04d026904de02681368187012c06140bd809602f205fc04b017d02ae01c80aa824700ec0914131809a04c229ec51f0a7914ee28f853a83eb00f40fa41f9807a07e20fdc03d03f50ed601f83b4877300fc1dc43b7807e0eda1ddc03f07750cee337833a867b19bc19e433f8cde0cfa1a0c66f068119f6334867c8cf719a433d46778cd219da33ac6690ce9008601e80209d6b19b475a4e85809e3a1264ec26104ba3272784c0bd011602342c84f0780b2045c37086c09b9b152418c8dcc9e0b36dc32e8d8e9e0727ac1488b669e030f3429083a50c493bfe31281130127162c2c480931ced3bf60158023081d3bee1d3840f0046127277cc1a3033a020c0554ef787460f2a225c3f708d2112a76ac02708123b5277ac4090176024a010c05f004207e2779c04d009e0c42778c5cd08f217ea777c51d0b82193c10285369ddb0fec7024ee186e23b823a4c78b0e913bae27b86809dd300ec01e8e169dcf161c2fd47918f36123c3c847118f5e1c42772c21b185d3b5e02c8ed701413b8e0318067053d3b862e5869a9dbf172429e4edd9caa105a3b7c78b0edd1ac602186b08d871e5436180588e9f1d3c02c4ecb80b23b2c0f64edb8eda1e6c3d346eb8f3a1baa767c15b1d9d1e3e3d2878f0c153b6625086c58d8a0162370c79f0dc13b5e36686c095d713a427584ed15d52bbe5728b3709de2bba572c4f109e62b9276ac3cd08c51c763cd871c9da718e4768c79b0f231e4430546d78f3a1b5a366c79f0d993b3e07580769d9b01640f78ecb8dfe1b02362c6c502321e04372474f8d861e543a74ec9853a01da763c23d053d1c063ca87009d8b19ac337837c8ce73814319856b0ce53b0e75a84d90b22126c24c8253049e00ba760c0ed03b201cc2454ebf82d2383275ec2c305823a0275dc66b0ca6173c34d4e698cce0da43b3477b81d607622bcc5790bb239a43bd474b8ed21d2a75cc49309d2130275bc0ef091a01d415446479cee16422dec6470b7a1a0275ac5890c3e136229ac3c10a693ace2a185da8abb1574758c23d065d3abe1fe84329d0719bc6ff83411c020b041618e829d5b169c35646f78f3a1bda725ce4b00b137fe337858f04aa095c6ff45398a721582755c5b70d011dfe3bf85788f47172c34c440b8cde188c16082c30816136a35bc6b70f453aa623585dc8f5b19941fc85a10f593a9e0b48e969d4b16c47504ea384a23a8605482748eaf1ebc3ab46878cc61a1a74fc66f04ae060c1a04e9d8b861a1a70ac66f1c293a6e2e5869e8ecf192c34246b98d721d9a09cc10902713a5674a8a2e9d33138c21c4e978cde0aec1b7833c9d2b12ac5144e938cde0dcc35042a5847e0a7a150c2a500da0a82748c0ad08bd1af63ab86bd0f061772341c5c50cc6192c1b686829d1f1024202802e9d1b198c32385bd0d053a2e1fe8e669d1318cc514473f8832396439f86090efb1af43bd85788e2715e4143877d0f4a1c4a743c5ab1c720842742c51f0a4608423afc6b90ebd1d663d287589d071034205c40b005d3a0620183ff005d122624487589cff189473ec091074e04440174e7b8b5e09c273cc2930bb539de2908523005d39d63d487438f161d0a739c17702f600ba738c5db1cdf1e8c3d287848d631ac436b80b09cdb380c3c14e6b8e2239a63d787829ccf16c471a47ad8f621adc3ac87ad0d7a1e8433986030981399633186829c9f393c3d647158e2a1dd63cd87749cc70914147828686530ca42bc4e6181ce0a9a72fc0a904ed09ee2b685770bba09ec2254e5d8b2a396e33086728d03198c3404e598982106472ace550ead395e3d68e558f5e1cfa729c24b05220a1a728c7571c9f1ebc3d047178f161c5a726c1010245083e027820e9c971e043624e49873a0f2a723c03d045e077c0fc42e5806e0524250811c85b70b6c30a82e4820b041c08286249c8b0ad419d4e439c8634a41168d349c8708a41158d3e9c830f941f08d529c7f00ec0ac80769c7b013c12782109c7738d42c8866d030938e6118822f04e109660f282589c6f0f9c1f484329c6b19bc12885909c67013c11980769c630fa4228848a9c5f01441f580769c5b147c33586530c4938ae0c382e29c53064c1714e278bde0cb403985629c4b0fc42f685628dff1e7c37f4e2382b60762710c04f0462085239ac79d0e69387e128827703220d0270ec3f100ed386e33182b10c960cd4708868289131adc3d84485890a01bc2444e1988d20fdc20c4dfd9bfa136a70bc2b505c5385619e833f0c2a160433e4e138dde1e5436d472d8cd216b4200867d0c26136235dc6bb0e5938463d887238f4a1c8a707c6630eae1d6435e86b70f421ec433985670d013836128833e9c170aec1bf4e098cc61a143d886b70eb20fe42d28e090c121302704c6630b8a09143418e078af21ec4194c7a50ef90c9e1948071064d381633284910981380e3d787ac9c03136431183409bff13646fec499093600ba6fdc3a307a137e632a86a09bef13bc1fb83c10891157603580710551156e2ad80750ab9) (q (ReplayFast.packedGroup 6 0x33f46528143088e03242a64925924613a449249618b0e15ec750495392a609d22a5c0350a96150c766495b80ea01b42454953832e37aa3e5c07f0d6107be0f781ed0a860c54104454d9b6215340ca818b19c634541a780f700fa3eec08b454d92be1f2c4a98e0109c615344b0895b0c6639c62ca8e709fab0f643614fd381de122c7e8c075054d3f3e2bf858f04e110be2d784218c7a19f2187c421085e1642183c30f0c360c1a7e6c14901ea129c0954fa581ba3e92087c10f0c493f2e071845301813f2607a81189f8f045c00680989f8b1c143694fc381ee04627e0c6e102313efe38286e69f6f01ec7db4fbd8d9a1b627ddcf7301353dde08b8f77025102ce03d80b29f6f02c47db86d89f7303ec0b181290dde1bea7dbc6cd01353ed6310861706193ece20384ff09b53ec611b81f89ce339c472d4faf85be3eb61718fab847207da7d4c1b71f4f03ac7114a03827e3e7407d86db0dde04a249fca03068e24fa4a7c34f068a253a7d2c08101553e8e27689ce954318dc31c862b145125e6550834912f12a865508fa186a625222b3c5671cc93e7e07d81269f3b01fc0584f9b8dde049a7ccc3e118fd3e5e0ac82e29f2b0b9c196413785fe04da7c9c2ff02aa0cb24c7cf93131e0d244a64f9386a60d1c5584f919a623e3e28a8da69f1b386c21b4f8b80e60cb270dc3e71c353e260ee81ec9f0f02c403f8bc49f0b09ac0fb4f8381c20a7a4bcc34712f124be1a9834906a224ba7c0c52107993dfe17e81829efb18541a04f7b82a604da7bcc1171eef1b843764f75844e392a7b2c2bb06e23d947b34a1b8b3a286a7b9c6d10dc93dc603582a69edf0e9424e441b87f2106a3aace4b0ea93db632086848eab1d5425d4b039ed62c0c25a8b409ed712c42558b229ed316bc33b45718c0e15c426046018f6e1eac34386850ace180472d4f678caa0dc434d4f658b0e0d0a7b1c6411eb53d8631e86769ebf0af41084a1b875a14ba507ca0f08d2286a7aece8f0b213d6e72d8e4f0d0915d62ba84c09eb302040174f57856a0cf2713c5c71c4d3d563148ed69ea7163c13a464787fa141a0c1c233042906060c181810672191a73fc6910d1a39fc71a4f5182b60cb26f1c4a71bc53d3e035848c9e9b0ad416f4f4b8dc21afa7a4c6331dae39447024f4782ea3a0a7a2c4011c1d3d0e0ba8f3c9e8316bc33e4f3f84a20cea79ec40109be136279dc2b50c491d3e3a784749e731ec435b8e5a9e6f166c3188e5a9e6b138c33e408b81160312799c2511c493cc60f882709e5712447954f2f8ca6173c34c4e0f8b6202a421c456b9c1e13042b585711cb6393c3404f2d8c763b42795c6330ce6383c26087b10ae21a02794c541077a14ea0f1c1e303e93c9e1ce83c89e4b173c329853f0a7608d42b24f23846a083a790c15906493c7e3ac84c09e3b18cc76b4f1b875e1cac02c460b8ebe182a78cc08901793c5e31585450cbd3c5612883409e2709042b14f119c3e37d2339c7590d6e19ca787c0f502563c3637586b49e13022405f4ee18afe19d23c0c3f90f013b5e2d08e5a8f1b11a43c64ecf8b423b3c7288e5a9dab138c2d6867a9d9f124c761c3f909813ae61fd84c09d0f0fe42624e6384960cd272fc23f0ac539662e986989c4f09143bc4e1f8cba372a70dc39d079938161fc8e048e7f199439f4e0180623b5a6fec66d1d8509ee2e3827a9bef199472c47af8cde387a3d2c04b1e111e7e00e8ed48ce71984339479d809e3a1a3cdc66d1bf914d632685348f3308f471347958cde38023c9c3691c351e362df8df68f1719ac7704789847a3b3a3c0c6651d711dfe2dd8e628ee716c472f47678cc61d9a295c51b0a55045e019811683df00d40f741ed806a07b21d8c03707610ebe01b83ae876700dc1d9409d8062027204fc031013d02660188098813700c404d40a180620282095c045025504a60228128825b01140964127808a049a08dc033023502be02180ae8167010c05940b1808602c205bc043016d02d602180b48413011c1044207808e081a08ec0330239082e023820a823300cc08c43c580920f121e3c049078d0f0e02483c28d0b198c34245378a3a14da3a0c7a50e811dae3d2876a8d8f1ebc36347698f5e1dca00cc78100311c363c0870c8e071e0438146d18f021b4236ec7810db91ce63c087388e631e54398470b8f2a1c2a377c7950ddd1b8e3ca86e28e8b1da43a247798f161dfa3b6c78b0f111d863cd87988e671e6c3b6472b8e561cca3a8c72b0ea11cf6395873c8e531d843bc47198ec21ca2387c7610e311c1e3b0870e8e0b1d8438246b38f3e1aca37cc79f0df11b263ce87068c171e4c30546c78f1a182a02cc6c900b11b0636380588d7f1b0402c46b58d7e016200cc6b500311ace35980189e170eb42ce86370836025413b81e90a5d3a763318e9c866b199c19a46898cc61a22262c6650989130633284c08987199426144c78cca131a296c51b0a5914be28d852e9def014477b4edf8a3e3b7a778c5a91de13a8e2d88ea29c1b19bc7064ebf8cde3afa74dc66b1d351e8e33587a29cf708bc1074e4d80763932724c0511c9139161288e7a8273013409c4e258cde39126fdc2411c49084602782108427013c1094217809e085a1e6c05107990f4602883d0879701441e543c980a20f221e7c051079d37e60288dfa8d3b19ac34e469b8cd6) (ReplayFast.packedGroup 6 0x7bc14ac3911b6907be0f7807500de175415341ef816602d46ad81ef04cf14546f741ef816602d46ad81d303a23cbc2ea81ef1b6a11cc0778e5f0822122c6fa8e590caa38846c083e50a9608840238c8b0baa38041338cb083df02cc05a83911ab502d60598511096e07bc14888a70a221fa40598f2f0e5e174c34f82910e5e175414a8297074612341fe8411087e30241498d59085a10ac2128c971a9200c41ee87f3042a158c69389790276011c71a86b50d7e0ddc36b86cd016a0274661807d037a34423f9c29305220a2c4bc838d1a8208e413c45638ac60cb46ae87f30cba1fd43f88076874701b407180e91156158c6618c971aba01ec01883a28e5f17541e7848b12b601ac2b1832d12c21cba453c6551cb21a741ba88a6915701b4035832d0fe51fa605987e90a2212da453c8a709de22aa3f9c5111a811fa63f483e907e207bc14880b30fe614444b0c4a31a99254e03a8f8a8fe73cbc4dd87f31cb11fa61f8807500e607bc1488f2f09de22ac3f9869d06ea1fa23f9c07500e619543f4c32d0e5d07be05985d50fd207bc21f8f2f0baa0f3c3f9848b01de038c6d28447198d1fce0f7846d0166254a0f7c0b30baa07bc208846f0fd21fcc4a9c5111aa91fce23984ae8fd301bc03a82a7095d11ce077848c83df02cc2ea81ef0a2211ca2a6c42d091911ce69b8473096f143c6aa44739812099e073866b05420a9c7e9826700ea174c187848c83df02cc79785d503de031c0e984731a6e325c6aa80c919860a9c7e9823f046208f42298d5d1a4e35043f48d4c83df02cc2ea84b703de144464b854d19851ba60388f708d63049c00982068a9b01ec05886d90d9a02742a5c25b054112e607782a683df02cc2ea80e1054e08f40f78ca9071e325a0f7c0e10baa0a9c11e8231046e08fc10c82a104b602cc05086cf0a2235746908d271a821c0438581dd03dd12de05984af8a2234da230c4a5120102ce2a584af1e5e1754059806f00da031c07580e501be158c25b854d05220a5414985d712f232bc666803100f60e8c6e28f510caa1a642bd858712a50e8e02183e50cba053c4e986b509de1ac2059c54b095e3cbc2ea80b307461ba423084b9054e397c11e82310a9a143c6f08dc51afa1fa6251865d0a662cfa374c5d503b2388c0388563054e153425b85d7071a37121d1cf2f079e0f342e9802707461a7c22f81b3017902ce257854b137a02cc2ea807300ea0764153818b0972174c72c869f0c1a18640d98fb308be13942bf8676897312bc25b82910a9626f40c58197124a1fcc26d857f0b1e09d425c44618ba61ba4230454b816612bc6f78df308de17542a584b7052226dc25889b48a9703ac1538195047a08fc11b82db19da372c6fa82c90cba2842059c4af1e5e175425c825b01660a4425b80eb054e01c410c823d047e08c40ec8961046e372c6fa8d810fd237bc6b7865d029e011c236847303ba152c57a4961896e03ac2ea82a7046208fc03a85b104b6104479789bd12c20654133825313720f3c2a680c10a1e33a40a489d092c312dc07582a7046e1dca059c4b90b62096c20884af1e5e25844d280a9016626e449249d1995e37846be8ccd07ca032402482211c0126f62878dea9373174c1fe8f8d08b502ce6f78cb108da11cc0508df30d9e1b2c0ca818b0dc61b5c6768d1d0166052407b8cd1022e037c1648e231b9526963f489251bde11b44dd84ab13712586257892389be3d123f9cf2f0c32126434e83d1036606bc3f9850f1a0e378466684a5088e26ea3f9cdef1bce343423684a713751fa62e983fd08be1ba60d9869e8a9b143c6f844b9895e175415089bd096f36d42878dac895f3cbc2a685d31cb21a7c30c86170caa12ba259c4b3096a12c44b144b392da12ac4bb44af8baa1ba41488295052e0a4c07685d5095e1234039807507e20cb44b044af8baa156c20880ed134a01c40ec81a91f6612bc4e889d30fd2248c25b84b90a9202a47008cb2895f104425884b3095e1fcc49489d91c0202a42748cb0934b3d444b0c72f096212ac4e5472f934a27446e689d28dd303b439786e909191cbe039807507e20fa41968215054e36dc6d28f051ae636d429984a3167d1ba621f80ed082211dc1fe896105420a9c7108e5f04b6399c2d880a9043208f41bb81a9036606bc2318e1b079a10ec1cb81950dd2332c6df8ddf1956010c064814f07ca3802374c6e9095612d42508a6b13a62cfc1028cdc8dd30f741d7872f0e621cac36b86cf0dd2324465a8cd5191e03247ce4c918292046400680f5013e32424b0c4111b6210946cf89611c3e0f741d78ea11e7b1cac3744ea19b6206540c58ce31a2a05247e14e1f894236c40ca8ce295cf150c59f4961872e0e641e68da48a9b03b42ea848512b6122c039854d0d3a1a7c32a832d1fa625844de8d990702363a4dec291052625e649485b38962248a2a6c0ed0baa122c03983e907e23b044ad84851e5e0dcc0d481b3035e0dd47e982150b660a442a686990c323cf419689251bea34346f38e1f094e274a492c92509d213bc4de4925939e13ac4dd45b39b6e36946638db51ae614cc251844715cd15362ea848501da122c1f68fd312c216142bd83e907a61534216867b09ae25e449282931b6115364b085b30b0a15ec208843b09c6137c2a689799a1a379c25389788a9b24941498da5198e))) (q (ReplayFast.packedGroup 6 0x12e463f449f828a127a00ac51f1db2148c12d85f31022084400a8b8718da2f0463f80d108260514050849f8d9e1b8c08b80f5070a2f6c7c98c62802b406481080d9076200546129023176d005606c83b1082600521d8cb6d16ea05141d8401581b200545b68baf008e08840e88e00802b147c0a2801516ea0ec602382211c961b9408b838501ea2dec7c98b6e802b028436786e30e62045c00380151c020ec42a9854715a51056406851f1ffe2d445a38acd16aa127c2da83f9098e104c20a86bc901b147c4068fff075a2b5c51ac54315a520362a8854515a20eb458e46c18a3e16bc3088677178a3b6433e84e30a420ee42c590310c420644052819904d60b8c360880d0f3a0e3c51a48198a3e206251ac51f18ae303c79182cd103328d451c8549146d2036308862105c61e741c78bb28f3b187c310823d065e01740aa81131ced1b063088621178a09ac2d7867d03320b8c0c8851f0cee3b64271858b0a46096c14d85f30f3a1b0409d814b028a0cbc5d946c18a420ee44088be120321b045d68bc1176e2ebc7668bba8d8314841dc881117c2184431082e303a61b04023880d059a302a408d02518da0f6c63f480d8a3e011c40c880d102215146174be1a04e3b9460d46c1a0321b0472587050dca2f841668117002607b25f0cbe11f8612846085039859a3e22766c529008e077406c8ecc9db317bc2ad4bc58b5e184433e84e30a420ee42c5903104ea09c40c880a5033240dc76c823b029a2f1481c4ed9871e40340a68ed918ae2f0411c8bc49db33b6481cc39117613b6680c8bc500be08e473b8c33189e30840798ed8978b187c31085230c2207e416282df2072044c73b805d207603dc07a8bc4a077045c36f86eb07220cb45e682e7024d40e61c883851f2630d281bc58b2062187c310851f0a4618440278e390426391c73b82df0606044a81ac30304253b6606b83df008e3b62819c0dd010202f2818c03d007209da817c0d1205b01f404c502b8a463ec2573c0db019a2e7a521c51f16822b9c59d49b78bde0a6c2f989b6947f290c51f5029859a28927fcc2ed13e9390616482c7175926de291851f042216245fb8bfd180e30047208bf1029e00dc116865d008e3fe47c281f916e210dc16280d50826392c56989b70e42081418f4ff997ee18843088bef05ba0b1c7fc4f97864e3e5c1965027844e0884605502587c60f7c6334ecb83ba3b2a810d0191776319c5c08c29028a0f7c0689020a0470514810c0470442407e36186bf0d9e3f1e3708fc6a03b10c41dc501b9fd62c1280cc033006e2eda80bc0e1054d3c1e0198f06a02b0b5477550138a2a31fa5c9c04700862e4a808c0810181403e66885da83df175c0f7500da01a310410e8c2ea01b08ac1108c1ea0174024602850f1801402628a851118f9401e28a8bba97732ee42538ba8a00b01b4035832ea00701cc03a832ea00301340848e769fff147c5918ffd962e150c58f4abf95822afc2a28abc9487150c5214ffb8192392a7fcc52914713fde28f82410ac201cc1974eeb8a463baa7fac65d18a53fce6288c4f08262de27f8c52917f93fbe09f81289fdb01240228bd29fd7147c580854515fd3fa66468fe78cba316a7f2c6930d593f8e6018fe18a2a31ea7efc523047607e27eec4a118dd3f6e2508bfc898713a424984c29fb314841db4f818a3e3e020f7c27f03dd3f5e640851518113eee2128f8d87da0ed27b8c29b048217da7a2c2ed178d399e01d8e669e7b306c5e082cb18ad3cbe1f680e908521232791cc0f0a52313a782cc0318a60e4c61e454d81d215320bec0e9090d05e60be81791ced3bae11c81f89d432fdc5f782cb17553a0e6048c5b0726311273ccc75094e2f62736c2310421399e08180831ced393635187a29c4303bc245417382e605bc0174e1f8ba6140c3964df58b6e19047324a9789e22a5a29cc2350a7137c61ce83b69bdf17341534de78466084a6f0c1511c9907d60ef81f49bbf0b0412a833a9b9b14fc791853a9b9716c413b452b8c5614aa6dfc0e701de10da6c0c17509be3a0a2f5c5eb0bca16426b7c17f081635ba6becd4d068135be0bf8d4d0685102e311840a9a9b163c12a82570f3534863258e649a3b100426945ff8b4e3d822b5c649092615aa2fec5ff0af617f229ac51d0a69134631184c909a237fc1a14d119ca2131a686ce5b1ca23ae2206c5d30a063a4a205c4db081a102a683c6491dd533b62688e8299d30fdc2244c8f8d4619da2cfc59f063a07ac6474cdd846e0a7a66ac2b9020a0b8a668c7610f0d332e15d833a996b166473c4cb38ede1d72658c3ef077532be335865519570acc3124ca98b6e165c23785d89923186c16e49a5934a1ed23b5c76b0f09323e29687970cbd14ae2a8852a8f2f1dac3cb4a1181da07624e8ce031cc926f615c811f05bd26e613c827503e2094c01749b58a8614aa4d2c76d0bb525e6736868092c305a478a48ab8c66396a453c485091a038c23147f5850a081a3f9c2cb03d91fa609a810b821a042c312472f835a02f22b1c5630d6910f62bd8585086d10d621e857f08691c3e160825506811bd61ea839902323cf41d7469f82aa08cc195c3030655158e37581268a9716042c7843888571cf437a43a3822a0b2c25082e114490a662e786a083df1b043878298816b0d941ae836114a102ce05980b51ab6) (q (ReplayFast.packedGroup 6 0x9c2827c0e30181290e11f8a42811f02440478590a09b03b4246504b856e00ba151c0ef0545412622a80e3090d411e2e683fd0b521642822c5a107f2105a79dc66f1e75410e2718420a0833c5471a903f82e205b473b503d81c21e9281dc3f7082d409e1f483ca8ea73e7407d8752a04b1b5c37580b1001a049a811c5bb051140861b78f56936b164c4da45c98b9214ea80cc1630dee1b7a7e4c13d1f9140060aa82ff02613ffe3668fc2822301c403681d8821f04440874e1380f6032404d442b80fa00c406c813f008a1ad435f86f70d9a05841a3902e84f3104404d426f84de160413c412b825610ac1e347539c26049a25dc4bb1f821d4a7eac3eb07993f1e1ce83e7076910a621484869f8b0354209809a9f8701f404d4fa9848201da7bfc23306490c0603d80c901610be618082f90c493c1e32a869c85af01247ea401d8036007403b42cf85ae0b3c3124ee58d9a3f1a766c04907323c6a746c2410ac10b6609182d105b21892043c1451f85021604280870b2138e61f783b68d8b0a1405741f5845e07d222bc0330d8906f60de8f18889f113c22b85909c3b174c3504c0587420ee25f6c4ff09a52f162538128813f027c7e28f88976b03dc1658116813b097c04e4baf8e0e08225bdc02d00520edc039812296ab01bc03683b7005a07e25a7c035028601141f28f7495af04340994ad181f603f430584c6948703bc70e4a39806e0f747254a3780fe02ba501c4a717b526de71c821090e314545c0485d871e0e44619485b871e0e14626484d8a2a317a406c51119111ee60448e768e33032c50146e78a2a2fa2172c58b05c91b4e026804f1f69154e28a8c50882b390460782cd17650b9613b902b04e904ee2eb8c00823b05245d540158b5e184433b867d0b16147c290825b09c60ee400a811d02762ff4172818f03322f7c13b827516e23b64815807d0142301c16a809918022fdc06485f308e612145c883e908aa2ffc602865d0946290a172c015027604742d786110cfa138427186771756105417282c5059a0b245f78eeb17ed105629083b917fa162c28f825b02ba064413a8b7105163b6460380a1180217cc40684151fb62c541cac5491625028620980d501410b9600a813b175616bc308867d09c614841dc8bfd0cee162c28f8bdf033603dc05282e5180e156c2f68ed9180209c45f983db206e036c5f88047043a052478342e58276066c05280150b5e184433e84e30a420ee42c590310ce22f7c5d58bfd0c3e1884308825b1fb60b94373871906ae0ccc5fd83951cee044c2a98bef05c614a4512455384d62fcc1c68bf7093f08e47c943958a3e218c42d854510b904ee00a85af0c2219f4271858b206219dc30b861f0c42147c29186690316065c0ca827704ea08dc1458ed9205603ac16282df1c460c4c7a882e704220a9c2aa86a30be61b041ac8f931f523bfc29083b90276127c37686f10dc2154c1ca8b7d18ce2e6c635807d01aa111436e80b08aa731b41728bc0893f14841dc8553072a2f0424f8bda8aa72edc5e8849f81ee04f4093413b8a420ee45f6839517c9047600a85af0c2219f4271858b206219dc28f86cf0dc61b4c3dc827704ea08dc76c902b023a062c0ca8bed0aa6127a08ec2c50a420ee45ef818f17562134011816702763f6c08e413b827604f40998bc6909b213408b813d20022f1a426c0f301ea39dc0268bc68f7306440cb8bde8da71b3c37180150b5e184433e86710f72065c0528199175603dc3698bf70f3b0b240a381168da705742c590310da63bac3ce82708da72eac07b86d30e321b3c37186210c22096c16282e303e60d5c08b8333027a2fec7c98bc68f731ee40ae80150b5e184433e84e30b1640c433b851f04ee09d45b8849f046e3b640ca8553170d1ee60ae86cb0dae00542d786110cfa138c2c590310cee147c291809500fa09dc13a823720563b6424f82d50336056c7a880eb03b2084415385530aaa17cc5d286c118fe03240588fa9088a32222a9c0eb02b607647a882e706260a2c36786ef0a420ee430b861f0c42147c29186110cd2084415386a30aaa1b041ac8f931dfe0e542a98bb70d7704f407a8126872b147c42687b90d760e52426c871136e21341d6885c936f1514746888890e321c474688788d83185c31083111de604bc04945558c2e18840d981ad0621127e2d7858b04ea09dc81586110cee08dc31080150cfa138c29083b920620b7c4de81950aaa024c070849e8aab162c13a8277046e016c24fc9b7054d00562d7858b0d8209dc5e2902b0c2219dc33e84e309c208dc00a82d50a420ee424f854f871e313a24fc25b178a147c2d786110cee3b642c586c104ee08dc815867d09c6138400a818f05aa127c25cc38f18ad127e01b851f0a460f7c1c78b7917c6034403e821101323084367804704420ec60e886c2802b0b1428f8ed9039e14841dc86210c22096c0cd901905be005424f84b916fa0f7c1c28b7b1efe0ec406382a6897314841dc90190972153c1c28bb48a9f1ab43498511177d12e6068815d051614841dc851f028a153c36786cd0dc6045c00380f5070a154c40683df082a12e435f455398ba3e4c5e8454f828a03440ae828b0a420ee404c8005001a01ec08b86e50a9e405c5cd454f8a3e20341ef84151c9612e62a78555169d127e5c38c6d1782034424f80a10826) (ReplayFast.packedGroup 6 0x1e4c3c787250ade1e42503c46f140d135e26b84f91d71419e19a85730aee419a895c5af1ec13b861f286c282373d2c08d468989da3b0a26bc5c309f21a22136c4d509ae184c770426584ca09b42c851298afe135a201c0a7080610e20a8c15102692746128829e8acf12442b345699c9e3cda2b3c5670ad215bc4e88e5aa173173c32990b8a20b137c8824f358b5a3cd2893c36d22111e3e1b482b109a61364273815d0f1e1a12794c3f70bb23ca4224511782d6445a708c155026934862db8d208aeb39a42ba87b30ade3b423c7ce11066914de10285368acf19843c78ed10f621e9c2b34d6f8a0235ba2bac6650d021ecc2ba87b0a24b147c2ad8c8c8efb171c1fb877ca247174c28351218b0e09d268ec4df1a39159e2b38e5aa23f16ac13a452b875614aa840c4df2101447632a869c817f037c05f42bf82ea3c5215ec2bd057d446e1cf8c0509b54466270842ea22f101c27f84d6a10f0fb422d469d8d3a421c3505115807a00ec17151138c7a138433c50878b961aba756c151210d1c4e1b291088a3b14742e082050e2519e633c8ead0cf944463af8e04a21f08f47a84ddd99d612846ee510d8b5a138c33e861512c1437e86f8f14a21713e477645759da21d642ba4f2b89ee3caa884c5c51cc927464e887a09d73122475c502182d240821f7c3ef1fb126de13b81df136d441e6ac8dc9072636c2882c0a9033d440e0ba8f56a20314043964fd180de3f426ffc1751bfd1a6e32a869aa15f14041b9817f215d41a6280816b20d143fe23c83fd086d43f623c83fd1c1d3a0615a825120821dcc0f88e808e5b0dd439650fb83921a4c0e54f7981ea04f47bc4f0d9e1a04a287cc5031c3943de1288ebca1eb0acc090832305bd43ce2e7853aa14f0a4485350c3a18604a2878c503053143be14885bb0bb943b61b990daa1d70dcc75f50e989d63bb2873c26f21cb066416d46bd852216ec35e50e38b7618e2870c05b005d42462a28ad48577185c15d836f212205ec77981771ced437e0b4837ea1bb055475850db82d23d5a86cc5890c49435e20384d69b132d246c450d5856a0d023e5c17f21211d363e5874ca0f341e479950c783d20a2c12182708e1b081c38686f0933f1be40b0493b933e0a3449d4d938b4210661fc84189693431c6c9477f92fe2d24102877ea1a7057483a4e1b9c36116a29bc5b50a92190c29b50d1870e0e4c6a24f799ef2049a867c0f7022d43362a486430cbd0a1e85c8286a19711ac81d50c986ba27b2863c3891a6143166f88434a187006437842bf857e00ba860c3b7086942360ae84d6a01f16b4821476b8ed6176229ec53d211a14fa38ac2870e2a14da31cc5930aa2403c31c41e7856e079a85fc5cf0ca614f20f3c24f03cd42f62bf858f04ed42ee01e803904dd42e60fe853ca16f0ff421c41858056061246dc10f0309227e46d8347113d42d6038806b053d42ce07380aa9d5316e475450b180da01ac1964d4d9a9a102c1a050af8686161c2c786a10c32136a856c637075a42b4263c49107f2131a295c5930aa214ac3b585daa15b32cc29750aba00204c409082de873f0e7c1dc50a9847a0cb2853c5bb0bb542661bf833c93d327a484c898ca13b4274523831514f142961198210a147161426d50a18a862d923b4c7690f0527a6149828d13d1427e2a48b52a13b0c7418c89faa137124426343a7874e127284cc2911255425e03780bc99a305a419e4cb5996a334483650958cca12443c75093865a0b82848c2bb06de0d0a78fc6410c922c12683cd07092613dc78f87b0a11f1df43c1508d87d61592845c24b0562081438fc2f3050e1c5c38f4c918c1a3242798c24f1e6142260aa8132934b0a444d24d7d82fe35f2843c1010265060620085a903014216320864b14c5420e2cd86310a59420620080a920ff16c421d506d8c8a41b283ec03d00ce00ec032832d05b541ee7cb82dc9b9b00b41d28dcc83cf07c40f3507986fe0de483bc16920eb0ad478a50738b5609441385071848215924d2c5b70b2637d42a889a4999709446654eb385223aca31cc6390aa22b427d8c5b11b963ec413a506f94460fe450450658a863bba1cac55107292b4618b86450cbd1cfe24b8ad0830319bc0c0458d87f21cfa048c58d012134862ca8d208977052425d4ecd87aa3b3204fc21b013d0b660ac82d8a06f15f481b459f8c72167a780c0511e0137de1fc8df6885703ec2154a9789da2a5a676c4c919d937362e78dcc976b051c5da409d81a602725e2c143178940e610d90389ee316ac7b8505d828a04627dbc0c91f6d1fce11287f29e2f190c78b504b81ce4192808c23b20b92fb62038bec9f13086c7c4452b8b2614aa172c57d05c914d62df85349f0b08dc7c2413782aa04da3c5c6550f1537c61f38df09e7303748084e1f86ea387a14cc65305313c9e1f38f269cf7077c73d4e4987ce39226e6c6531b990246087809103093af61b88cca9a433ce469042b98572412a740ce811d7a05b41a0506d8632197a835c1d703aa01da834c40109be135a833c4c509121a2232bc6570a7d419611b826b0551418e11f85648e371e3c38d82f2a0c30c0c09a505f87d211441e7505d87de158282dc04502861b0a6f7c07500de37ba82cc23d0dd20cb282bc5ab0bf1002e01b87310d86002c1d7505581c23c62829c5870b1e118a828c57b0b0e)))) (q (q (ReplayFast.packedGroup 6 0x39943248b348cc7198c143c28709ce184c68e82870d7a13c45a085a30d7a19fc31e86a5050e13c43bc84e713d62adc24288e9075a11bc6ed816b223527ae309840709b605ac48048818a86246a3bcc6bd09e60a1a339c2870c7a1af42788b42850f18f414385bd89562d0a143c5a30b7a164c45586bd0b7a16dc3d08e030d0e1a0432482868cc709ec35e836513b117462c983ad11023c722dec4ab168109ee35e827b0b7a2c8c7378b408b7b1af427685bd0d7a09ec313856b160916f613d86bd0b6e19cc3d886871cde0a1e1b289d284f71af433185a30a3618f45948b670b2616dc276828715f60fec23690e90eba1d243b6877904f627aa2bbc593075a0fe4702846f1db90a1e35e863d09da2d9c2db828716c216f43da876d1e550a1e2e886bd0c7a13b45b385a30b262ca4248860d16ce16dc4f58f0306ca1a1c3da87b10e2e1db43ac90a7098215042bb82869e57168c2c9863d1d6627aa737c6491e5539662db86868d7b1af45a6c8f9163312ac4804b0b8c263d0a57cc4911a192abe7378ed6910339d486546bd8d7a18f45b4834915661af431e8b690c2a2abc1b78d6f11012abe35e863d16d23ccc440c353132121fe206834915211af62d1863d0c4e1834357887f11021af457c8b2316ce13ac248859b1a19272624889c89103140c72c46bd8b46164c31e80b30a06220459489eb15f611b435e90e8910302cc28184e70b46164c79b87a90f421db43ab88811dda25562558ae89103272c570846d21dd21fe3578b19161621fc4408b4b12aa0d245574b0b8b363cdc3d4876d1616276405990ef0a0611b45764b198d5e2d9c5a68b0b8a0202ca4e4c4eb1a191e4627e90668b47168c58c879106a6260c83a816912291e462d18b1906922aa22d1cb19096a41bc25a8b1906a6259c25a85a316363ccc1b988f28b4712d42d18a5f1632185433f815f151a0d4c6b789668b4712d48468a8d0b462c6c87688f28b4712d44e48365096a19048798b0b0b462c643138790a1e712d48468a8d096a2c6430a8353057e259a86fd1010a02428a846c3491631168e25a8b190b4641be1a48a8c8b4712d458c85a312ce3ccc1b788f2a0cf101c26d504587d608ec2b24e518b2a22aa29ece7b03e614f2263c4c71ca23c72821c6150c2605d41a0858f09b540ee2808e929ffb42d43bd4b198c7a2d6425a8b189a0f0fec6834b1d9be2117258acb151646151458e4395872a3ff2659ce05196618da46dc5d308b50cd614883348c0f101c27e84d28c031eb430086850ebe181c344408f811e236a737ce6f21dd3ea61f88fa89f730c74317865e9a0f170c6834eab89e219247554fb382d63eca556c37522392a6e55684b115353dde32086809ed317e42fe85a70d5107960f2820e9d97086c76546b18dde1c2c3584f1780f602ba76fcce30942367a76dc4b5145536f61c58dbc8237052407b811a9d531aa42fb4e7f9ed218546b74dff87fa11e4219460b8cca1e04249860a8ae715cc2708dfe9cd3006437e81609adf437c79f4c4ba1063b6c79b4b0f87ba0f848224a2781ea115a50dc15f096a26962588b0892cb0fe43bc495586e635ba42bc365134915ae276856a8c6f18dc50d47958b5243fa15dc58b057515ce2708175068218542b987948ac7011c2b143a386260e8a3e6c66f1cfd1e5e03685648e531e5c78b47258b3a15d235cc60d1c9918b62d7867a8c07194c8794575875a11a481d45738afe19f22b7c07f1f71155e09e847181ea3dda19ac5971d510bde0b5910482bf0cd417b815f1cd21914893856f09e2273a19ac2f702be39a427684f115f90bde25a8335080e44bc270912f02be39a427383690c8a39942b9867f0cf2189c17b433582be39a41b486451cca170c2788adc85ef423419a420389da2c3a0afc4b5225e11c479a87b30e3a0da4158864506321ec41a3820305ee1d6433f867909c225943e689550d1213b41fc84c50f02125c24a815f0e4a2482238c347040644bc31e83451269080e89785af0aae446482182030c0618b43d88759133212c43448ab8840712d43d98761225e155c88c867f0b5e3d8435686450f6a410c18c906d0e3a0da415882f31332088417a814307ca1754162825b05ee1edc35c87b10e461dbc33384ed096215d48338495092e057c09486f30dda1bc438287291f12080c2388ab88407088442b8202933312c457e4557a25e16bc3d887590aae189c301862d0c5e3cd433e8a0909c21a24511455785ce0c9c3d883690cfe19141588331144e0c646258a27097a44bc3da855709c60d14512906f14121acc4cc45578f661c741b482b10c8a0c6417981fd225e16bc3b08556947308144cc4a27944e28e41a284ad145928e61a28a22944f1ecc38e83690562191418c82f303fa1d8489785af09c2155e33d867d0c1a41b42a0867f0d5a3b7c25a83190a5e3c5c1a28a268a5f0d1451244718b3a14bc51c81d308e1080e1018556a25f0d248974c4ba12a0de4625512f896a44b62588b06a18742c47114f5d8b9a1172304c6091d853ae623785970bb933a62348ce888e311c428b4ad18b9a3d723c8c4ed1eb50bde023804505ed1ace28d859d0f21080e10186b28f27161421d456f8c8a18b42b747918cce171412587788f1f18bc56847258c8a0bcc17a82010286430a2b7c2b10cce13b42488574866b0da41588667066a) (q (ReplayFast.packedGroup 6 0x3a0a62dc30d11121ee462d8c070bde302262dc38f18ae17bc62d430d8a3e148c1868e6d2201424e4c9909314914406186909f01d61b4c30b85830b12162c310857d061206bc880837d053e40c482051018b1618840338b6906f943fe037806d16850c3635487b90c2e160c310857d0bf603b488090ff061a3ece0a98fb2a203185c310830921ff160c2be851f0bf617dc1f882350ac1436661e8c1704be2e0a865c22504523032849c34b15693f9e84983089d9300f42c5857d04ea07cc0748076981730342948c3696c7148c01e82371d9207da5aecc0b0a52309248ec51f0a4639b2444c889123a2d745ad491d8a3e24745b1888916bb1aa47f3491d8a8a2d7448e85450a3e432c15d83491565432e43d8545110d42468488ada9d5326442a2898a911315042be87b90b063aa45ae86a92196147c44487b90a8215f42c185f501de08f42c583510692436451d82ff1c4a2a6c2a28ab2a1e70fb47ec50d997ba1ee42a0857d0b0617d4310851f0c220d4451d8323222a01dc1f48c79094e434e2ba8b08a1971ee42a0857d0b061aa42fa823d0a3e148c5a990af18f214cc1088c30a15f185c310861d0a3e1844851c3e91e0121de43c88770b061624310857d06924104555488990fa151444450a1964215145954b69a07e0d025aec51f16ba2d942a28b68a13f147c2918e6d1f693fc67f88beea137064c0c38092a1273ecc186508da1422d72837cc1b04be2e1a5a5c5890afa2d2a7bbc5230a423dda3dcc6ad0f71419e5d884a1186d410e2be8611032e19f27b5c06900c2185c30f86210c3a18440ca818b1dfd1ee628f855b0f723dac646503b832e10ca7d9c1af03b13df630b861f0c42187430881af03523bfa7b5c51f1ed53dde0b98eb49ed73dac2a8854316c53dae28f909f16b5217642e8bf7071a2fca7adc23703ed04ee603813b17e5263662d838f18111ee64c68a4516ae147c5af857d0e3615143dc8f0b8d5a3d824c6cf0b0d5600541a7898c9e17147c2ad8b570a3e3c2c5af4f43982e14a46344f2d8b1215f429083ed1e5710e41dc47b98d4e4492084c1090f713c2e38d8545191929061f88b429477291c51d854514813c0e2c085870bed3b760758ec69d97356428a8dea8fdf0a3414987ee9ccb170c7bb402b80560f2254ecf6b15391d9e0bf90af0c36188c3b34e2791a60db44584b4182ea3832316c6ad0c591c6e7b58b408c770ab431d83150e35376e2d782511efa19f268ec66d21b2136a136c4e104d92d9e2488f2c96c31ecc3894b4d86ba36625a5c0a708752d0e28f856087f70fec3d04b239d760842585c2031cf6083c11982dc95f708ec0fb42c1858209541a14aed85ba08cc7cb4ae384060b8c16f82391ea127ae122828d0a392696101867892ab020c01748e98baa1ab22bac4b50ae9237e101803d00760b8246cc16921a922ae10189bd023e3eac70b46bd8406019c01e803b00ca424a004c00903d909ee0238eca840709ec25a827b04061af443fc4b115151d9e85186a08d7b0d2435e4203840609ec87684b111dd18f687684e911dd183e35485fa8407183c13d82031349168e1a48a948ad708c415345698956237a101c27b096a080a1fdce030d05080e101827b07f619042d1861309e613c42b585691f662b722b4c569115115ae1fd84f3040618f430988fb1f662b8a101c3fb0c7a080c1a9834904f619042d1856b0ad315a4389456b935a248483a816911510fee13d87670b46166c32086270ad61d9c2d18f3704f619043b387a11c061a042e2860f07f60d244d6902113451d9e30786bd84f618f4896466386be26b2307c4b504f515ae1b18f5a89fb1a042e288a887f70fec2d1856904f6190438984f9896a22a21fdc27b0c7a12d447d43f586c61d9a15fc5c506ca1a1a13dc66307f6189c1a986bd057e09ec4bf856b12ed09ee33183fb04f618443078f3320ea09441ac816907ea2c3427684f90c02411c56043f587f60fd427c890a87eb198c2d1859b11561e843ab87a90e861dbc128827b0b56184430785cd208e38d427e83f51e162b2215fc66307f6168c2cd8615057e440c821896d12520d6427388ab0b8a393c34346bd8cc60d241fd85a30b362a4445587a11c0626c43898649153d0fee1fd8b2b0aeb12ac5a244f98cc6168c2cd862709f223a457c88f889f313e447444fd8b5641d471a815d07ea426a203c4ab16690fee331834907f6184c2ba840715122a947d988d8880f0fec306840715da1034485440782ea183413d85cb2076184c27e840711d113f626d84fd11d115d635e83fb0b46198c2cd8f370f521d0c2ba887f154a23648348a7e90ff168c331859b1e6e1ea43a1857507f609ec2e5887f161643b4485487f8c1a2b2481d88e28d7b0fec13d85cb0c1a2c34548903b11f10fee2d186630b36198428d86bd07f621fc4aa89eb152213ac79b87a90f42389c3ab896d21a613124f5c6bd0cc6168c2cd86271391255635e85a30cc6166c31389c9139521fe1a486628d7b2d3435e86630c1a21fc33183490c1a1af4206877989562a7a35ec95515c11a960dd819a8ce701bc03981d88cc718f42de8b28850f1c0c390427b8d7a0a1c59185b704f63c7c2d1863d165215a4732427b8d7a0a1c13d8b0d11f20d8c531866306be2a42331c17f1d2d0a1e143827b0cc61af45a585b70b4619cc79b87a11c06) (ReplayFast.packedGroup 6 0x28e051824712a63f62495c3e51f3122362908fba90fb31fc2998c2889bf148426f83b890ef2fc42998c0685cb10441dc418d831a323215dc0731fb10a7628f85231bcd05ee63285291825028e051817b05ca091c2c1857d05760a72394c81d06a60d24394464389422eb22d1cb7d09422db215dc2470c42148c30883270d5200547d680a30d52091c193857d0c2219f40ac82d5033242a44c982ba853b17dc854815910f2147c8508b1a831b30c42998c788147091c0c68f8b0145063617282470b1615f428f8239047a08cc60d8c41185e09c412e89471316081449540a385ca31b40bd88770146147c123852304260b94617829d0b1615f4818818d02b22f042508b2d0fee168a0c6c18d06490a76123851f0d4d06362be858b2062160c03b829d20ae3b2413840a390ee0b94123864302b20c9401d852303ee028c03b818d1119028e01d805b0fee047c87080a31fb9190e17285230a3e091c1098c2f18da2f042508643139921de12386210a46184400a81f71f2d1a9e415887d040a1fe20bdc52302f608e40fb801505ca21dc3538c8c90ef148c0bd823903ee005401e851f12b225c41a488770a8621f43fb8a9a92e3147c84649598a3e2d7c5ab85450e3505ee356817a911308f415148459fb62eaa0bdc17b0a3e091c291823d04260b946468c6f183a30c42948b5314e208144f147dd9fe2301a0bdc2e5191a31bc60e8c450a522d5c14889e282ef05dc0bd8e76831b162c2be83530692063442290830fba09da0c6c58b0c4215f41a0818d22011fde2c5862116d11ee60e083408c872c841028a648b3f06cc71143b5848e162c31085230a421fdc4d587f906b626cc739834285cb147c12382411f161582123c2e50afa184433b8521048e0ed42cf87b90bda38e417280150a462bec2c586210c86138c4f6818f068222244ac89710332291a4b8c971068e2a524acc959068e2a02523c3ad096a2b1461b825d132127b6310861105c63fdc20a86759db6291a321c2e50afa184433e459f98820b942cf828d13da12d44e6459f802a183a1dac24705ca00543dc878d0b3e17bc1da860f8c1e26421dacc1b0c860ed45ad81eb148d0ed61da81eb1db5190e60d86210afa184421082e304c606645c3459f848e0b942be86110cea138c29083b90afa0b9400a851f1ec231bc3218b1b16562c844b8859f1455190e28f8acf075a2b6c4ac8ad51426167e321859e959f12d45ad4a3b8b0615f42fb85fb1d0626161208a408b7f08fc5a1424785ca16fc3dc8247208626142f98fe3002a1e342c586210a3e18440c8819906820b8c51d8889069e3aa24c2c57d0c2219da123c2e50b7e1ee42be8611048e17cc33b424785ca148412383b9123316242be8e98848f16242be851f086e091c8488ace848f0b9400a85bf048e246414f48899112261248cc2e5002a16fc3c6823d213e3fcc310851f0c220b7451d8de11c811e362918f5a8b7f0b942df878d1326147c17280151d5215f429184211231264e28f80151d521484271909121420ee41d68c3704c22df23c6c57d05ca18442c185410f7217e42df878d0cf9246651d81fb03d6305a3c6c51f0a4210b4848819721420ee41d68747986e0e445fe45bf96b60ed625a8b1a857700544c282bb181a0c361308b72857700544c2826304ba2dda123c2e5002a1ee42c185190afa147c037806d00c6158418689930bf2120c076847f076a2d4c4c28acf15e616942df83f712320aec5558667048e0ca43a3878d16790ed6290806f076a148c00a806d03ee3fc41c88c0a932701bc28f806d0a460b9400a81f70b1215f407380ef13263aa47ec8dbf21222b142948c6384c62df2562cc1516e6104c608499385ca00544c2806312320aec444c34715550c36444806f0a3e01b42b082e5002a1ee42c1857d1322264c2fc830d1881264e037851f00da15844c9488980de147c03685611112264e07580ef180e01bc28f806d0ac2404a444c06f0a3e01b42b082e5002a1ee42c1857d0bf23104186860f896a25c2186c52300da03a40fb906e85cb1aa4172888919190b96172830d0f72147c29182411fee29043078f851db218843088e291fad183e1208a410b0615f430747dd8072162c3108e670682420c052811f1ced1ca62c185890c4215f4502882120822502172cac50a460c3417287dd0642264c0fb81e90626222428f834910ee2a6c3948ab2958b0c3417287dd13260b5416288890a3e2ad44f7835d18c640445624c6385ce2f0463182ff1ef22f6a562c2e50a460c343ee8321132607dc2be858b04ea0b5428f8a411db22b124c9c2e51786420c4c983471569420e1a4835312a13f765c38c1b04c6264c1a48950958b16242be843719022e24637887915892f0e2c5857d04ed21e67ee8bc28fbb0c342c5857d1dd609dc497909285cb0c3444487b905ca01bc2c5857d0a3e40147468b8710f21f7414e82748fbb162c3ee90d490f301b4291825b03ee098c60d42e5861a22243dc82e504b63b1c841828d10f1420e2c1857d0a3e3104120856107e2183a43cc35313dd0b962c5857d05ca00f413b87da85cb0aec45088890b1615f4172907504ee07a443c903e8e531ca4841487990f2312c4464ac588262b12882cb7117e6097c5f750e18a46148403190e0a20309dc3eec7dd0fb640fa62dc27503ed0c361868c5b0d52))) (q (ReplayFast.packedGroup 6 0x18440ad8e2b1d611c862af80d101922ff45cd815b034e1dea154c25b047a03bc15485f318dd157e5f2814901ee006c370811704370b1477582cd1821035e06b89e317f9035e10d8c3700361bfc06b8c2504fa1b342af8b7d032e31a22afc55f205a2f94384c18b18d1157e291825b04be3eac608421b80361bfc06b8c2504fa1b3410d8b9b0e122df403d809904b61e342af8c108e13148c7c28c1101ae309400d86ff0dc20b3481c825b0e12020c5f280f7022e051476e8bfc8e1316242be90b3086606440cb8be517fa175e07b88b28437006c37f80d7184a09f4370804b0bde304410d8bfd028a175c01c80811cee03cc16681168baf035c612801b0dfe09f42f785d718211aee0708ec68bdf012c11e801b0d9a148c01e8eeb03ee3e14162825b16fa3b94816813d17ca04245e8421b80361bfc06b8c251822086c2ebcb7d0abf098c81c421b8436235a13ecc670a46036c06780d501b230dc5cd8b7d17fa3e1446b8c110437096c81c40d784663a1200dc6ed003617bc14e401b80663094023801b01ae2f4409e872104361afc13e85d718cd09f606b8bd101ea157c37683e904f9175e06d80d9186e443c5fe455f81ae2f4437680f50c2e188430e851f0c223c0413ecbc518c9086e28f827c840f0f3463240d781ae081c61b40d7843631742af80c701a6035c0668b7d17fa2e6c04081af0179157e612821d184a011c019851f02921afc13ec3d30d75086e0aa801b184a086c13e90a9186d086e1ac801b0c2e160c2be8207186e157c63385d70e121a8410d801f0bf20d8c4d3470987162ff40d890c28baf147c2ea85d70ab631b22afcc6f184a081c61b821d02aa011c019851f1bf631b44d081490d7e031c06b80cd17fa2e6c22dc1ad03b1081e637823d02aa006c61280470066147c3cc855f18da0c9411081490d7e031c1038c67063f17cc15342078c42148c30880d901aa2ff45be8f851c51006e61287090c2e160c29182e7063e0bfc00d86a118de086c636822108b6081c0ee8c11047207dc00a86a888b7317430b85830d420d9400f421b98d631742c18c6f184a162428f8dfb1d1a3b6463383eb186e319422d827d094611044dd401b82920bfc62e82e70e1200cc291821b0e42006c63689a1053625140ee8c11007a3bac11c81f71e66251c5cd80cd019220424a3c04d0a3e14840848be506662a6c2998c6508b20f424a2c7f504122e6c29981c301861164632401b84360bfc62e8155009a0b9c02387090482251460881dd0fea081c5cd827d038602f461b801b010200745be83d3128e1afa4a2c2410a4600f403b8a4107a6319c35f80d501b620465be8f85186d1c8610e8221186e2544636421b82aa013428f806f0e42086c10e8221182230dc6368b631e251c86063806f008e147c35f86bb93423a34636431f85ce1bb418f45ef86060b9c18fc6bb17a10a6e02382210d7d08fe075823f05da0ba45e88fb318b908fe11f89510cba31b2143c19518d108fe390823f18da0a1c14d81fd0e4217bc07583130c2e18847f3429b98220c4c310851f0c2229cc53780a3053625140f582dd13f10a1e3908c1103ba03ac10f829f04b6256418f828703d917be60883130c4218440ab8153176e0b847da82cb13f108fe075823f18de17bc1534721843e011c29182371f0a40ac5be82c5063e1c844088c6e928f03540648c671736012c5214811806203ac15385ef0be6319c40880d51c950ed60268101128e0ed24f1c51518cd157e28f83d31342157c63649a187a60f644c9cf8118c9262e0758fb292e3188430882df20552566162902b058e30424a8c51f1db231ba2dfc3d30b7e20424a3c1ad0ef5237e0d9877a91af16242be903b1f49157e11f85ef0abd22ce0a2811691170a741098c4f10f70e4c61b482b82ce39da410c36313411ca628f8523050a085c61243b58076426a123c2351481028e2a285430e35007e051801f06c2007c1ac83b5116505de1778bce8147091c4d58247105220ac00f83590b16188405a834302ee235a00fc0a3048e007c414882b0afa184433b887b14f5028e4458247003e20ac05186210a4618444108a7b002a2bec16e872890431504123851f14ea29c43188c4b03d2208414585ef14ee16d4738488b848e147c00f8a7514e2222c2a28a789117091c00f888b14f600540518c57048e007c41586210c221ca41c6897105b9222e123801f105220ac43dc3490fee2942426c84d17f5208612380a30b1618842be861104e20b744a3835513f5084e28f85230462084a353c8df17ed008601d85230a420224081802e803f028c353887b003e017401088210246105243dc6a70e531ca400a887b103a25041a387f7140921ee1a783450fb61fdc4a847298e52222c52483450fee2ad2394c3510e511fe65e58bdb0a662f4a353c6a70ff21884353858b10f60d044ac83491365256605186210c220b7c16e857d12b2005433e878d032a21724acc6a713dd21ee30880a30c420b7c2be887b031e19f44f748df9e8a2fc243dc0a30c42237c1a4903f13651a9e123851f0a46085c3538379184608144ac8349068e2d9400a898a8d4f162c31083410a3e148c123821701461a9c6108c2306fe06a41c78bf08d4f091c28f86a7040a21ec81f49718f1a31024acca9b040a26ca1b3c64f0b820d9c845487d90fa31c243bc87717fd) (q (ReplayFast.packedGroup 6 0x2245ef82e51f85022648e8bf101c2012c2918521011204240178bc701e6158c17781bd17f504ee60080dd16e203545d58c0707c6137c5f78227006a012c01f85830b1615f409d85f9220a09cc3ea86ff02122f1c09e852105ca380237fc7d516e22eac5ef902d0d9e052436140dd80961484291803f010200bc06e861f0c423ce405e86ff02ca044a37fc5830b12147c0e18e1a8be32fdc603865d0be1137e60384df17ee08b48798c0107c6148c290814f0cba17c47c2878d16e2096c1dc8df101aa10445ff80491c0117c62c1857d027617e438d44df980e43cc60085230a4208e4775901503ee0b145d5814909be4074019825b07c62dc406a8ee505363a145f844df8b12383c11f43c1848238fa143c5230a42012c040802f0c3e18840d681a7022509f6025861f0c4207642f881ad0225059e28f8a3f1031035e26f8eb4814f001c14383c1000e3f641f6851f087e392406b81670a4238e4039806f00c20ee405680a718f2110c64040a7800e09f401f86170b06187c310861d0afa184437f85f9014e1dea37fc007007e185c30f86210c3a18440ec85f10d5e06c48218efe814f17c40d88eff0226029c73b45f182ca07622a1cb7f088e2e121e0c51f087e39245ff84430be10a1e00383c1050e37c45ff4287800e43cc143416582ca20aa143c0070a4238e41eb80ad0b0616242c586210a3e37c422e8c77050e08fc20881890152410c5f383410dfe150c57b8a9b069a257a37fcaf112ba0d34543454387c6033c2a1874d08e90a1e6f8823f0b12160c056845d050d0f5e6f88c708783001c1eb85f121e60f0413ec193032a09f21e0c3ef21e631fc1ec8589077a160c056845d0a3e2eec1e08c5f0e121c8437f887d18520a144e046ff84260b9c1818bd51f9a1bb436686fe8e43317c63f85830afa147c2fc8c3b050226fc4e0854313851c2662f8589077a160c056845d18a21c241c38c3a8e1331445dd8c7f0c42147c3088971182a0b841658a19142e151450e43c1977616242c180ad08ba188428f85230c221c24736887d078231444b88c1505c20b2c50c43c18a3e2144075803f07823df47114709806631fc02180ad18762b9c11581490d861b3c37fc521077231ec20884311c262e02365c13d144d153e28f854e8be343cc600454f8be2397a14ec30305390f5e00383d70a9e300c1f78465019e14847ec83b9082210c45b8807b01361b543a884750baa3f4409d454f8a9e001a2f7c4a717ad153e2c483bd0b0602b4232845d0a420f041dc8287815a09f40c58195082224647ec807300ea3dac2a782871f6e2db22a7c4110b163a943bd81b11f6e081a143c52303ee184431082e30b160d0414382cd1f6e2dca1e0c5890b16188429186110312065c821819306822ef411f8e0f1f5e148c0fd8c17059a0a1e4fe8a1f069a24ca13ec5890afa1484795423f8a420ee2114c6930a15081e5c0850f170907b600f8aeb15c9059e63e844318e9040e73c84a3094a2f4a06bc445088e31c204ccfbd0131006e02f80611685001e0038bb701ae3ab45e88c69000e2edc0c7819517ca006c5fe40d781ae040c0d881c517fa0e1462e410397a2040c0f68be48207035c0038bb70076185c31081030042059c0e08e77173631740278ef3184a1ca417787e083db001c5db828703d907be0258f5883db2ff4634801b827e03ec0038bb703322df403e801b205e1b3c36586ef0e021bdc093816105ce0d141c7888b189e309480a8f89182106e654d8a9f07822a2208ac1011ced03662f6855a81af31a46358007176e144406b40218096008206bc19517f9006e12d826304c230443c68c36800f001c00d8c4f022a08a41128c3712e23042003c0d718ce006c6278147000e2f4407a854f022e1b9406c870301b609f461b8c25213e084a06cc04518ce006c62781470066147c29086e51c960f4c1eb8206800f035c633801b189e051c019804d047e17bc37280d9000e2e6c02186bf0dfe06e460882cb176a045c5f280f3002607b463185230a4200e44aa41b981ae319c06c823f0036001c5cd81150c42184416f801b022a25c461b8043189e051c01985231c8e3f7c0fd8c2518da096c0f740078bde1b94026801b189e051c0038c11007a04245f280f70592045a003c5ef0dca06e461b80d718ce036411f804d0036313c0a3803305962ed408b8be5000e004c08486bf00721bfc5be825f03d906e600d8c4f022a25c46088bb517ca06e482a40d9818e033c06a80d917362df45fe80810e5d17be06b8c670e0617bc06d827d186e247461245ef81ae319c11f801b189e051c0198e4b008e30942f780751d0917be01980d718ce08fc00d8c4f028e392c0248992847f0f4c1eb899281af006c627823f17fa21ec06b8be501ee006c62781470a9e045c3728703022a25c4608851f0a4631bc2f98e6d0542309412d8f88847f006c62781470a3e148c2f7823f1cda30922f7cc3700360e34627455f80fa034c04c454f80360b2462740d781ae1c245fe40d78a9e006e00d80d70e8d0aa621f83c2843701ec04c40d78e12157a00dc55f00361b8429180d716fa00e40418f8518220b340c48bfd028a045c07980f51cee01345e840d781ae006c366872104362e6c03d82a90131086e390821b0abe006c370804b0bde02243cc8bfd028a3b9408b825b01e63b8c73b47998c42) (ReplayFast.packedGroup 6 0x3240e9805300ae0154063800703da08fc5f8887717fe0e6425383c702561cec0098bae847f056c711823f215215545d3423f847a0c7a0f6c089055206b485781670192074c06386170c42147c5e38b8d0ff2167c7118311036a040c5344089855206b485781670192074c28f909f0426022411f81ed17b62f3c3fc827c847f0b2c5fb41eda13e084c0d68611215e15f411f82bb03da3fa406b81950cf907b628f8a6f14e629ac0f6809c8597147c603887704fb1974539423f8f1a00544b8909f035a42bc06b8fe914d6129c0818b9d08aa09f2044d09f042606b485786a70596022411f878d002a035c5ee82ed186108fe28f82d717b61fe414e823e8113427c1098b9711be022216bc00707560bb46138c2f16ba129c32e8b3a8597427c10981ad02ae25c485782bb05ca0b5c1658ba5173a129c80d42e5800e18843088bdb17522f245e7829d07450b5e16582d7185e0bb462b42d7a0360a7408181b511e50b2e0038643094212d45e08bb90a522cea15dc2bb0c421844170851f14be29844fa81ed1e790aee00384a1096a2ee453542a982ce034c06480d503a6031c00386210c2230045ea8b9f1876247461482bb18a2427c17682a902ae2eec4b882e10942305416589f485532f5430b85830b1618840ec81b50366069c63e86a10552317a15dc91d18522f5430b85830b1618840ad859f03b2317c18881b5034e0bbc63e86a105530d0c2528a4d06be007a14ec007075614a45ae8f2305da2f220b3c1d316e20a740b38b7f0a3e14841548b85215e0f4422c8b81019e2daa154c16716fe2dbc02b8b6d01ea001c1d5851f0a423f545c385a3094a0b5a0b3cb6f000e0e641548b6d01ea0aec25482e507720f5c5b5844702cd0f5e25480070732031c784843f02cd0ee617284a909ce001c1cc86170c3e18843088d1d02ce13ac47f42e58952139c0038399077a074c5b886170b06059c2a18b6b03661a84279801e85770aa40e98b71170a0aec5b581b505ca2e0406d8b77123a2dd41dc8b6d16de001c1d586210c22056c4b88b79213e168c5b982e105963fe21dcc1d316e2031c0ec42e5970a0aec5b582a900a6015c172841116de2db407a80070756168c37a42e596de2db407a8007075641241f885a3170e129c16bcfeb09750aee1548b6f094e03345bb8b6d00a611c416282cd20562dca154c1d316e20a760ca8b8284fb012c01d81b5032a3ddc2834279894a04a211fc65d16a1059e029805702cd089e22981ba83db001c1d5817b0a662d720ddc51f0a42409a0d6c3f10a9d059e0b3812882ef1c3409341678de21ce41e14109843208ac113810881b3147c06c40e18a46086411181f9182d00862f6848a800f001c1f7802081bb148c8068f8517c1008606e81bb0442001c070888d0042059c28a8c2882cf037410c8e848213162c2be852318b6303206ec02103a60084084800701c2223449581ed02ce06ec0a6852102ee00cc35f80590d9a1b8439e83b9000e038444681ed004214546389009029a10442188b8101ba026c70984cd001a00445cf905d037e12ac154850682ef008428a8109000e0384446892b03da059c0a683130a4240741dc8177035a2e0420882079ffe1afa0d6c033006a00c40d68b6c82cf059c14e8fec8377008400380e1111a404a084c00701c20424010888d0a420ee4218887082ef2eec0c78be88213008400380e1111a404c0bb900720120344018814d125600fc28f851518a2197411680dd099a07b463880490d7e1b8408484ab1fb201d4742887d167d04262c185891f922f5402681bb0212117428341ed9be2001a06ec021000e038444680d10dce0f5c03e80310a420b5c36780dc82ef00840688031029a001c070888d0a420ee46f88411031e1b9c03e809b0d9e05dc16b851518e105de28a8176835b2dcc80a8b7882ef08b41138c51202a305208ac04d0229038600390f301c1059e0248047184d04ee2f78c7281c33f84010409f84323a145f0409d940631da044cc2102ee3132010c007004202740448fd9013e064c79640d78be61aba04fc0df007e0aec7ec8f2d050e0762044c021000e223404e80890316065c0ca80d71fb201cc03a83e7013d029e28f881902ce028c2a88a3c813f24ac06f804b007e185c2c1858b0a46148413e81d9005e06cc0d681b51dea3fb435081031d0a07b4616820718fa2f646448c61177e0884177803101aa0524787409d8042029c00386170b0616242c58621174222345cf818b032e035c7ec8df1171e0d0403780731ed62e7422e81d9035e06c45cc8ba30d420ccc5758441150902261f780068043029c0038521172238e48798c0709be2fbc1138035009600fc28f852318020f8c044809f17e617c406d80210e02416c5e381011cee0204882809d046640d204ecbf11f120b146f0402180422f7c3678c030a4240741dc8b71082201f404e409f9802148404f80d516e24074601409f89be2fbc48e8bf1011200846038c0107c6089c01a804b007e148c290809f16e2020401780f302022f1c0a1856305ce0bb45fb81592151027e5f8804717be301c60083e317de089c01a852100fa027c35f86cd01bb09e41dc409f97be01f45f88143178e08fc2088de1058a098c04f4089980e30041f18bab01ba2dc406a813b0292137c5f7891d17e2011c6038227006a00fc29086bf0d9a))))) (q (q (q (ReplayFast.packedGroup 6 0xeb46eb41dd80ba016c0ec405783ba015a170c20305c10da603f80cb0dbe1b5c37b8f9d09d6058a1aad00503b10d361a684b516310d3647784b111f10c7e130855e85cb13cc275890e857700e47d442078062081a154c52909422892147c23302b20b44192427d860e3d7c18542778c5218d4744425f81a23f0a0fcc5b90eda1d242358f2883db1d8438e8645062e1e3c1798541217107860f08d47070e35020f0c3931b7906ee1ee83ae82df00d47ba4167896a1de20afc143025101a62d7806784de09d40f081f880cb0a143fa800f016d018e01b841307b63c6a01ec57b0b0e09da01cc1ed051e0d4401c8885007212c44364039807a019c0f68065065e00e415d827c807b07b4147403b994a098c6b34039807601940318039007a019c03486a303da1594153832f04de057c3eb87d10f861f143e9831d052215446c6415f83da057c1a7881682bf019c01d80690d46159403182a703da1fbc0af834f0551057e01c803d1aca098c651403b8076057c3ed834f03da20720afc03b02be007c0318039007a019c2d790bb217a0a9c2f18e3503da210c1a2881c82bf00ec0328067110e057c40e832f063a09f20afc03b02ce05ba01fc7251caa43a201dc31f02be00fc0f6803a807f057c031806703760a9c01f803d1c8a1f4c1a781ed1029057e18f806300ce06ec153803f05ca00f442b815f106e39143e8834f04bd057e172831f10ae057c1a2882502ce202a18fc03f00c6019c0dd82a7007a0d3441e8e450fae0d3c18f434d868a0c7a01dc641007e06ec172803b007221cc41c88150a3618ac1b582af22121ec43918e6310be057484a81a109c221ba01fc03f110a00fc0dd888305ca215c43a43438406385a15dc03b007a0b1c1648cda84fb00ec01e8d6b059a33920ddc2bb0376097e0f6880a83770b941a186410e261ecc3b082bb04fa096c771828d00ca019c1a381ed0ffe0cbc12f81bb1d4e1eea12fc62b007a097c6af85290cbd0d0e15d831f83da205a15dc34f04fb00fc13e85a705760c7c8188251107a20cc256882e863f1f5c25a87ce857707b41a2828f902e12d4401427d8fb216ac81881ed04a2206c1a28840807f09f415d83a3007e17541a1403f869a059c18f835504fa16542db831f051e0aec1eb834d074639743d4876d0bba119401c803f06d2202420084370b021f2c3dd4369900639bc403431f84fa175415d83a3063e0d443e242e585ca1f921a6c3d707720da41f3834d07a2208a1f3c3b906921f8a1b4c3b905760f5c01f83e70fca1f8c3ef87c30562192c1b4856721021fb21f3c3b907ce0d2441143e787ae0f421dcc2bb07ae09f42ea831f07720d4c1e887c687af18cc318885887a309f41b68d20877309f42ea82bb06870c7c1a987c2863f018c01c803d00ce16c412882a704e50aee13e831f0f621adc72888470576216218fc27d1d561f9c13e8eab0b2a214c424863308de2aba13ec31f068609f41a987ce868700ec01e83430406385c1d1c27d069220ba1a1c3490b5640c412883510ffd0c7e42f827d84fa0c7c3ef8365104e190488487b10d6e3cdc412431f863e059c1a883490ffd0c7e0b382e506ca0c7c3d08e03221219043248868863f00e401e8f1d06a60d4440087c504a2372a13ec27d05cb12d43f8427d85ca0d2418f86830f621adc78e82e706a60d0c3e2827d0f910d0e1a181ed10010d0e01f9080863f1a0c3d886b71e3a00fc1aa84b5109e42043eb42e585ca0d241b1831f06860d44404434386c6192c319856705560ab43dd835312c21f1218fc64b0c661ffc41a82ad0acd0b96325863304060d241b182e5106a159c155911485cb080c77442d78b6e176a165c0450d950aee3188ed684bf00e401e803f1ad2329c12f8d848553202c2a8881484fb0ad435e423f89e63992113c51b1da507be1308d6283db059c83e41bb86320c743fd417b80f6032404c8f1682df221c41486bd14360ad4421416784060acc88a412b8062010c7fd40578fe63efc5da401383a6004c02b8bc7032e2f5a04bcc3d019a2e82044c4510375015e00981d300ae064c0cc8c0280af004c0448167032e2e843108013012e022409581670c3e16240cb84d90c22148c7c28e292086033c63d852300263e1404a90af035a2ef400383ab0942015c63b8c1302f640a202bc0f5094e015a0b3c1d300a6001c5d58b91094203d4067811918021b7c85786eb178a2ffa095c5231f0a001c1d5861103a618840c48bab17de2e4417184a1059a033c5128c01035a1f72044c0130072031c30f86210096022408981651e31025e30f8611002602540e986210afa025c5f98bab019a036c07a8b911802089c0448bff022605bc25381910cfa015a04bc0130b12187c31081970312410c26c81130112025c0b384a70255059e06780cd187642bc2538c38812f025c09580cd187904ae5ca8b9d215e2b9a04bc013012a30f40668b8b01ea036c02b40898072148c29081ee80af014c02b800709421bd457f84bb160e2bf42ce862b1cb639d46c9401383a6014c00383ab0b1615f40b380d3055242bc0098c3917e62f342538c3d032a2ec4833827501ea1bd404b896280270aa485781670192074c06380070756147c0d6808900260b9c109823f178e2e446038bf110ee2ffc17784a717f62ce47f881bd202a066a009c91d01120aa40d690af02ce) (q (ReplayFast.packedGroup 6 0x115219bc3370c69046e019811a840f0344103484386c227aa360c5b10d810e261b0835d119d0c266cc8cfd05d6363a0f0c1e10711058e03f816283eb210c44041e383ea078c18448879b860e3c6a8488582d205d428442179cf6085c15b82dc910725e42ee4881946a2b3243ecc931a3e34ac2948d348f3f3e943cf80aa90f710b42424875819e036c663487385720b8a437cdcd093921a61d0849c8c8f1004323485190d236da163c85119be0b1c66c486d8b6a16ec45745f18c22188430f85f090d335cc2998da48f2715ec3c94803871e37223fac7f51005217e1489022801f05040074083810602aa42cc4cd09c910ce2be8589086510ee2be85890875044e310861f0225214e15c82de82a304040a84851859a0b246af484f99260e3464a400f85da003a41ccd31071a34ea1c5cd8901360e2c6dd455f83be157a413c3fd20fd20964138824906b20e441a48498afa162c13a457f8afe3d4a423c57b2241210e2a8854915952106497894e907b0a4c148891e90530dd44144839871e0e146dc48379aa232fc2238d4a88db11b450348359a860e0469c4185a07a427c1bb4027804e0612419c00704de2ddc6208529181920ae41589150a922442174c2e91b72340c1768d7885d320cc67f82e919f120ce17582ef1ae920be81985031e7120ae2a888809053195413e411382261652413c38f0722361a412cd2f071a34e240cc0451031208e47583511175207640e8d9d07aa368a40ec3df07b2366a40dc25d0bbd116e22d88c2903301240238cf6902f011440b445b86a2245a06fc0df02a6116a133c51104cd205e0218cb6902b0e146e8481181aa0324666408f8ba643e4047480b9a260ccc6cb4809871e327a391c72319c1007600e80aa900f013c03b48039a6e20061c78d8e8e47361c67d87231ae11ffe11b823d05b51fee237846d11b90e266c78d37071236623fbc293052224a23fac391071a35023f9c15520c11f5613087d48437098410d47f1872235723f7c0e909191f1e2d48dfe84c71f1c13147ed894e219a3f3c6930d511f962be8589086d1f8e69e838d1a650b4e10182d30c491f86023804319711f7e17f8e10861f0c3c055477f94da1c6c3bf89d88eb71c6c237846d156d0c5e18b82050eb50c6e18d814305e9003e13f800e8887331c2218da4800b0f6c002403b993a00ea3edc667049616ec84790ee8c130a4c49042bb82b603b415d43298cca11bc1fc85dd0f0a1d6430483288fb31a8c89547d789ca12741d38199074210da3eac033203d000602290250162000435a442981d20fb4214402187e200823e9c8891b8d1f463e884ed09e225ca3e8c98109d225ea3e7cd410a2a37123e6c04d009e0c1a3e5cfc7210e0eea2dcc5bb0b7216d44e047c9892612444b147c789da13c45164263946613a451841ef83de09741318ca083df07bc64d452984c614a42ef47c5925a0db448f477794560d1454a47718ee2243c27489028ee313c427688fe8ed70b341544031806e00d40188c988eb7192c179474595d62bba39ac4f309da2392364c7570f01137e26f875a8c77124431d45df930612d44b345598b2e11bc2ef43c587f20eb431b8cb30ee2143c3a284168413028c3b589b4802f14cc2ac87770e6a1b241e2801704110abe0398f4e844f0abc11347c388a214123ddc3a1076d1e7603e81608f3708f411c826e8f3305dc16e82b7041d1e3e07a879c8f13032481646eb8c8213b434046b186821c3c31082c30dd51a1e2708f4082c703ec0b145718ece13b4888421d89da1d9c34286870ebe15c20bbc2b305b9003e10e86b10db602bc006800f02ed09e607d82788ef308dc16e476789da1edc7b686870d0a19242e289d28e9b267c36c474787f2344476b473f8e7e1d1c27385cf0e5a13a448084b511dd1d1e39f84eb0e8e387c48d84b511e91d1e57a84b515bd0266180807b01311cfe27684e921a5021604280aa8e7b13a44ea473b8cca2592397c2390649135e1b184d6883700c401b85a108350e4e31983928e5303ec0b0472385da3de20b2d039059a1c0c372800a807300e40b2411580720452390c0391ef91c3601c87f68e1300e47bb428780720a1a37fc03920d51bd601c8f468ae700e42b946eb80722b42365c0391a990af601c82bc8d8300e474041818072060235ec0391af90ae601c82b88d4f00e46c04173807205ca0bcc03902f11a0e01c86c089a300e4268465f807226e2205c0390815190e01c8cec8c6b00e43e6460180723be22f8c0391dfd024e01c80928bdf00e473e45db80721e222d1c0391bf9167e01c8e8e8b2b00e473b456780721e6a2b2c0391c65158e01c8e2e805f00e40174077807201da2afc5cf0421153e0a081268a87168455744df8cca2d9a1aac15b06a90ed60ab83b484f700d413d44bb805222aa256c4ed0c0111c63198af888d718cc4e443d78b260f5a09ec59d2159002e09e800a88bb03dc3ce4459819628da22ac3730ecd114e10190f48883080c7a6443184063cea1fdc20313790fbe1018cae85bb080c16e42e384060b8a16fc20305bd0f9e10190aa87af16d475943d18cca1cfa1dcc2031c510ebe25a8998813743445a440918b120242031c0371d9900461018cd4801703d408b40058826002c367809b000a004403143a3913e0d241a9889287270fec76b410d86220c24086908886d7) (ReplayFast.packedGroup 6 0x5345fb490fa19630ca47cc143178d234e02380451795213e030805b091909ae1358cdc89333ce424c45a78b4e323a300c601109d158e7b480f10ac63d72299c53310cd234625a87fa9193160c2be88c90bed052e0a58bf702822f1a0a5c13f02962f3a464c9850bf5222644488ab86ca0d7c4d684b51361222645584b5139a0d7454a48398b5222242c847cd90721f32429c853116a0c6446447e391a612c4468430b8fc60c2a476c0ed1c6105f6216817c91cf172c2e6850a879738dc1e547b9838a078219dc7b9067523862c08ee6801f342c6bf8dc91b62003c66748d7829a235a3fbc7f70e35235e0a4814319a50f861f088d68cbb19746a948df8cba34d2001c14d0005237649a84b51279235e1ee83e51bb122ce00a88b290430d7c41048cf896a2c92461c5490aa2277241ec83d127522ee1f4848a916709442d788470afe1642236c46d141d22c60a987e880cf16c403348af87d24132205c64f0b82102a455d0c915650d8e1b28363132920e6255883889bf137c77648a58c062a6a35ec3110616400c2b2440b840a0d8415683150e3d05fe0bf840b0d79228e57e8893896a2cd2445c34712d1217e125835d10bd1f2e1cf87ca90430d9441048858f0e429a440c4a5094634120f6c2ad03d917663b485d88fc7429418841f98b2e07e21c5c41f071519ee33d87e282f3187c30b862102f23472007c0cd001d1f3656e84b515d10af63e682bc90ff03243a9484980663d2c22e40178442005a3f2c00707561f921c4c3891091214e18e831511a52126452835b114516f642984b50b790b4e42482d304dd214e8968b2890732b842588adc901318843c682e28fa712c44a446678cce1f4a3fdc87f15211f4e55c84b5158d15d62ba87c3896a12ac51745758aea28823cbc7fb110113e6220802710a512de27c88b0863f36a468c8cad19ce0c7c6e1426784ce12da3bbc34720590c7e22e8f73063d1c960768e228e3311e47c646ab85660b7a33dc391071e362a25bc4b71ab519e607b9019219d199e25884ab158119261c883851b3118061c8880885d70bac2a7457b997a032464a4003828615ea000d02500021ad436d80031f3516d61d78b0c80d310bc034457b829e33c223fcd0b094e379223ec47d08fe38fa27fcdaf0a2234c2183c3071ba510060378796861f080c65542098b6a0822183c5111a890bde25a8b4485b312d44804259847e12d425589d2847f272c25889c6844f0fb41f483a883cb0964183419d84660792060c6291ec5008e01186110afa19f43e1870900470bdc113823f018213fc2d685af0b0215ec334819d0ade008c46c87711aae18041c787d2833b142444288d9033a0d0415080230c36188c16182d908022092060c2f7044e08fc2d3867b0cf2185421083310cd20d340b48e151bb606740cf83411bc2161c2c78257061e15bc0e5849b01d211e4060430f8a0a0c3c21f87188c0314441c88dae8803145441c430f8a0a071c23c8b1d0f8d008e1578023033e068c0b6812280470c3c3f78023080108fe37a822785ee0d3411f82270c022a2c25a8a9e8c031aac113c9a5044e434c11384ab0eed137658884ab166d089e11385ad0cfa13fc10186670c02192426e8345096a28ba324c35f0ece1d7c449910b068a43f450a4227915626941af866709da1d9c3af82271116381426ec96306962882113c35f0ece1d7c276864909261e0434287b309ba089c39248ab86be10bc33384ed0ece1d7c4458e050f02224e1a28a209117222c1a28a0a91170d14392c4ab1411199e33383451459199e1a284ab1445089e333822689bb28341a585de847f0e8c26e87250cf2184c5f6823e8e4b19e4101866d8c0219b211fc6ab150629f454c8a8b153e08fc72b87248d5712ac2588a908cdb0d1451784b5144118061a284ab0aeb12c451444dd82d6137227fc6ad0cf510060378073024618021d1c575161212c42558b2a85ef1f0c37a84010d563b2c44f87c305ee0e8c27f866c85ef10043558ecb113e1f0c17b834c8cdb35641c88fd31b610bde27f82f70909168e0b590d6880310043548eca880310043548d5907220e3c6d88dc901de3b1a2b7c56f0a2222aa2b7cd570a1e353a26cc483090201da24dc5e1112512661bc81c888031f0c37a87c3097a22bc354888b113e07040e281c709fe12642008ecb033e05f41f48d591a36342c6678de503a2126a24cc499113d126e253856e893313fc2d5866d02d6067c17b84d90b46029424d84990b0e00bc6ac85151bd617ac0be8f312006441a457c6a906fa222a127c24f005d22ae28a8de8913f35642888df2911735641c28dd48e9b05440e547199f4a1c64449888b1a1e33046798d4f019e01fc7ce80fb0e99224e2f4889291170e4444580e71f1d224e074808491170e441c78f8f1d8e14546e047c38d521c666ac83850a2a14446ea8deb1be61f0c28485051bca07040e281c7087e342c253871887171784445409b81360e2c69d488d800e0eac054843a911717a42c8430f81d20c3a1eac00707be0f5463b464b8b3e117a26bc64b09ad222620f85fa9103238423488e68e6b1cd421c4719999e342c68d87191ab11cd61ff90c085cb0b946ad472181f63fba15ec2bd06150b96172873511d9001606a8004821b188c086463583661c8210bc183042d09e60a682788abf08bc2af44558a02))) (q (ReplayFast.packedGroup 6 0x66c01c870d116e0d1c44840ab8156402a067c001012602842918521033605cc01c80cf01ae1f9408b40cf8b06185c34c87711915029e64585111811028604980010c2e187c310857d0c22064468e814b0142033c2f9842d0cee1392050c5231f0a028431082e30426105405384b9180d084e2918f850c420b8c2ae414b8c42184430f80010c2e064468e80930a463e142c580150ee61392050c1ad2015024e2c5857d0126028413a80db12b1028642e80010c2e187c2c586210c22064468e814b0142036a0a5c58b0afa09c42c18093029617e421680e90c420b8c000851f20061e7c0be414b8b1615f413880010b061624067854d085a21ec1f48fa508c5033e000900a8127033c291858b0afa09d457d8092819f000430b861f0b1618842918611032234740498afb0143005449d409390ba188417040018002024c05081950316065c2f880bb1f4e25c45e181ad0aa5028605080010126263405dc5f301ae00542718eb68143000404981ad0156035c38180a0815715f430880ba8143000404980070756035c050819b022e133401c885b0f2a141a050c0010126035c38686210a463e140c887f88127024c0cb81950002062c2f88fa712e22f0c7fe409380020a8c00a878d0c420d5416e851f0afa184433b8ed90e1a001c1d585bf015606640c78de11232427c109822d11a621140098007006e052c35a86f70d260dec0e3809301420e3c079834717c61e745bc40ab80020a8c00a878d06aa147c2be86110cee3b6427084e3000e0eac2df8523108a1a4c73680ab033600e428440ab845a06447d28b93082a188416e891101562574140893d071e21240678c0086ab0a8c00a8001047a0d540cc818f02b23ac408f8f8301250d561518001002a08f44049005053d0a8e1518fd70fce2112154c62105ba2f0c42042a380020a8c0cc818f0d750a8e29182a31f0a25140cd42a39fae1f9c11e86170c4218447cb82e321ba247418842818dce2f7a05dc015054619da000c0010332065405d811d8502217205dc0010e1a04742be86110cee06540cc84e10a3e156c06c85a710ba148c2908ff70552047c282802f01760df4444884c8553147c2ad85830b12056412085630a090476000819510ba00040cc870d023a0a0680a8958823b162c2be819904ea18842918afb023a261412ec2dd108104762be851f0ab6160c2fd809f8fce027c5fd838317e5036e31085230ffa07ea000c58b0c4215f429180010316065c13a85f100120b7c0fd841500f220cc1c680ab800e2ecc62b82a9181d01e628f81110ce61582004c62106aa24cc171400190ba002408d80790112188400a893305c6138c19390052006121c824843f000206444ac40019256047400383ab0a3e148c00090a50fba027e1c283911869000617382ff05fa004c8068001128e2e4203cc6210012005443c811b12660b8c271811d01b615f42c185f9125624cc00380370a3e148c80289591fca3e940558079214a027c5c986b50dae213449e80af0d8a0a0460f411b802a203a004c85d0012162c2be811b032209d4499894f1231046e00488790336160c2be86a90d5e17e4216895f09c9002608e8879000e0eac31080d91256036c4a2881305be3f7c20a890f023600244a8895d0dce097407b9067100a115a409c8790e1a147c746861f0b161aa4407881312a63a940c884e521be0d3243cc5830afa24bc2be85830a3e156c2fd8a4100da01c443c818b032e17c40ec495f8a020d324aed007175524be2fb885a90f3147c51d855a8d7740540ac8eb11786047c35d809290b7001c1d588790f1e4492409c58b0afa09d4310881305be2102409c58b0afa09d4499892e901f18842918afb05c30b8c7fb411b8c420b84750811a8f1f147c1ca878e8ffb24cc16f47f985c6210431085231f0a0b8c052811321ba26323c7c51f1629015e61e8c531856305c5de8beb04ba015a3b5cc53071a30f21dcc0070c42148c7c281930772305c3b58bbc8da7098c3e8834b152d14a60038c89170a14a460c461d8fca13921c3cc3f18aa0e1c63045f18c2e18742f842738b1615f413990d90bbd17c60da81b10be1028600380370026052c35f86cd01420e3c5bc429d8da60144027804d0c42147c4b882e1082a1ff44078813053a1fe462b878f178108b642d822d0442308242dcc57043e30ba422c85b17f60e045fb481b8e1a2102381d01503322f0c2a9c007191a2e242948c1c861b162c2be8271000e0eac61e8c85182e3d0c40d422584ba0c3208bc5230a4213940b9819a801324ac003803703a6401c373895101ee045c37286e10e06002411285528013002435f411b97562f7c4228805023505be49588f90026305c6428bd718e605bc3788bc492b320cc1c88918854708f42f982a292ab14a44a849199786246400349518a2a30524a7c19112930e44419494783a600041c88b948fbb21143ee88771625251642c81910fc90286003902d01422fa2438c87116e124fe1c4884c8003010c00380370d6a1b5c0008f86927b2e4428a8b9e92773a9427249338a463eaa06dc1d31802036c5f9484b800e212c42a83ad10c924be31082e30b1615f41388841925e210449f490f921e432c1118c0e91f3053447c492b87ba001a08ec14d0239211600383ab1089246e5c08c7f0a52305248ccbef16e214a46034911829e) (q (ReplayFast.packedGroup 6 0x223a09dc2511e2a064488f411f840641ea04fc5ab013d047685a8f5b21520b7208dc353112104662b085f4822f239447f8535120d04564d5835b1365044e12185870b1e3a44811408d811a0262087c2910c11043652c8af5040a2712064c9d1019100060008838821700041c54109800222c2083c001061d0416000849a820700043f4408f8002023a042c001010903e6000826481e7000474540e18002411a06ec0010861036e000844e81b3000408740d580020b3a067c00105f1032600085ea817f000408540118002004205dc00107dd02ae0008336814f00043d240a18002041204fc0011c6902760008e3a813300042c8409780021892049c4b5121502267278e5881030e641e340799a0e2b82031c5810b0e17d2030c5d30c95017e467871a80bb16ac128800880b7056416a8eb080b3254c7894057913213ec44b40518e3217f2009c2ad0025012e0648098800f16ec00340498c320432020c2fb051d007e137887c803b3b140c2401b8c8a0c6a00bc5970651005608387d680270db418b40098cde1ac2003c35d1ca500161ec80168003006c00a8001000e0eac00284330876064c0c4805700b100160008709002a001c2be8611000a321400e81930cfa2e0c004804901ae0ed463d801317ae104c28780450286007c25a80408093000402490150ed5007628f80010e120014642800707ba00dc28c8bbd003a12840a4801f00962e0c2098c7b001217cc61e81090092034c1658bd700a23fd44308b1f162e2c343aa84570a4e193407c860a80a300540a9857d0a423bac11c832d12662844097865e809700045de8149000e128400e8c8507ba005401b85830afa06240288beb0bf20c3407b80db023202943708113206e054c615829b012e0a1c508400580020054003858b0afa147c308855b0baa00140c381930cfa2fac5c1807d009631ec20980d51f8a1b3c36a8c870e621d4476c805b187a09d425a826112ad012e000804a800b150400080070afa147c5de84a1029201745c1800901b23b6463d8c3d0826001455e80e1044610846258ac280bb005482180090a3e3b6400086a90ed643fc00a86170c42147c2918e231d1a254c556837503620c2a02dc00707ba2af45608abb158606ec23a850f0c56166c1cd8d0c80af00040d689851482091c11d805680b300046428007075610ec2198411002a16242be851f0a422ef400e84a102921f1c1e58c73001217cc02c8097050e020405f4051802a00041dc401580360052024c001000e0eac7a182728083001c02083ad16b23d245a34041800e0f7c01b851f03ea2b645698acd159214942a384710e9d005600383ab0002005420880511fc6321c02085231806074c0a6851119060224639804900b212845de888d1696165408a80f3023e07ec0b740598002001c3c780630be608ac61e401580a2001c333805b002a016425584b5075a2cea02cc00700023f8c6018511190602246398399009205340e98c8707be00dc1d5878f0be630f411580590e560ecc7a189331e09016e0008c030a22001c02d84b5075a2d647a48709168d016e028800700023f8c601851119060224639839907be01240e9814d006e321c3c785f3187a08ac02c872b0766149c2de901b1d9e1c242da405180820004642404180020104025c0d9190d01060008fe28037006c028804f009a000428f8c85185631cc09d8532803f147c55f401d8a3e156c0008007190a2ef4250878e8013321c000c0090002017402f86210a46007400a81f7032a0b8c19784150ae9007600080090036017c2c5857d0a4601040cb801d01ae09d40fb8833044a12ca00ec0090c3e001c1d5818b032e010400085890afa10dc27284db03ba140435440098002006c02f8523001200540fb8051009a017402d80610082138c425801d013a246400f884f0be6252200fc00712aa21c2004c01f0082035c0008041013e0022020c00100360144027804d0a3e2f740c687ed18f100e687d834c803f00042c58621003e063c1a08fd70096002402686170c421aa43f390fb1de624fa00fc57d0b06000400d801f0bf2013447c800900a20f54009805d009e010400380370c42148c4a2819b01ba3e1472582e30dca3ac414e401f8d5e3f5a004c01b00a2013c026851f020621ac43288670a8a203443b40018afa147c30880010012007c0cc81950072005433b878d1db2246405d80150a52001c289891a807300040048195003e00e406b80a6807300240cc8078803f00240ca8009003e066408e401f803e00042be86110cee0364805401f8012065401c8009003e047201cc01f00f2036401c40798c42184430f80010c2e00240c78d1d0c3900e600f858b0afa09d42918afb0a3e156c38686211192097200fc1990013000430b85830afa147c3088039001201e400a878d032e13840c586771012007c76c8415012618d435082630a51024e00a8ffc80f3002401c809303161c3400f89710551007e2ed8fa7123a254c31a85550d05002601c80010c42028400a8197003e036c41982e3044a14a42708009082a2372004c0150b060024193872d0fa1007e01c80a1032e184400a80010c2e188428f85230ab62bec08d80791c9a0b8c31a81790e1a007c36983868143162c310857d012609d406d82e31035024e0cb80398002024c05080cf002a1e3440480ab082a) (ReplayFast.packedGroup 6 0x36640d38cc7005633f4252803519c603d42878dad01da013403b8807008f35cc14287ea806b01ec0158cfd006a345402383130352061c184827319c500d60238313006a33f40158d370a2201c201ac0530822011c0398d37006a1b3412f8ca500a210b46d84035808e014c20880731a6e03ec022814f04321bb413c82eb0a9e36d46cc82ed038e35cc6638235045e032c6db8d6707ca00d435f407381f6053c04186ed02520bac252807281071b3437c809d194a384c66381b300d901ce0418d9880a7011c029806580e634da029c0470056014c67e8065198e06cc6cc82eb0dda1b8437c806d194a064c22e8ce280db36640158cfd00fa0812032c047005633f40a08053062608640368075013a32940328db5036e366418482eb10fe1bb4378843f0d9a04ac2438e1308ce36b2032c02b19fa36c40ca8ce300fe050422e82c90dbe155c33c86d700c9020e0db8db480e7073c039407b808e01ce18987f480e31ee46da40479b1e02dc69b804700a314546d6404780e601d4023817d1b61011e6c7807300ea02dc69b80470a9a36c2023c43f047209040288d67006a01b403a80710aca35cc02382191de217347b8808302463e9468a8cc71f3a0ec436d40519b6e0f8c1ef83d91b5a367c6d284291e5e0e7402840739b1e02dc69b82391ace00d4036807500e215946b98047048236dc652807b01be03946da81c50382071c67e8d15198e03441f183df07b236b46cf80731b490346068821900da01d435a842b040e1b5c6d68411060210fc24340e59b1e02dc25740df9a6e04fc0a28cfd19c60bfc0a8407b816e34dc65282391ace00d4036807500e2159412082191b3201ec66380e501be33f2072c21900da01d40388565048208e46b38d73006a02dc69b8ca51b3201ec66380d11b6e04fc1778b4f0de204b40fb84a51a2a06fc6da40df8386031e2888db480f703446b980471b6e01ec36286db029a3b8205bc02b19fa08e46b3806d00ea01c42b28d7302de338c0b2803b013b065c6d8406589ea0c02029c02b19fa03ec07a809d1a29013667183d307da0fa46cf8edf1b4a05241cc844709460f0c7e08736805700ac10f8d148057054c06f804d035e3ecc0378a111b5a00ac0b78ce302223e4c6c78147018e331c7ce86db0dc604e2015c43f088600ac099404d81be331c0b78ce302a601346cc806501ca06940d88d151b6a03dc03f81d70666058437d86fd0dc61b7422e8d8f00a610fc22284471b5a369415d88bb1d363c0c19f80b480a701fc7ce80b700a60a148678d73058a3dfa072c0df198e3dec032c2e71b3205bc67180e5034a06c468a8db501ee01fc1998381034605846c780550df61bf4181870b0dba35cc03282851d2e13bc4d740e59b3205bc671815303b2031c0728ca500f6087c68a80f703470ccc1c081611b1e1bf418186dd0345087e0c58db083471b146b9416f832a36c209cd0cf08ba0b346c7849f1acd048e06880cb194a3e94663409d830e338a039c4511e4d0096112802504a21c3c0b4816d0b6208b404e80f31bbe3a8c82a877303be1a9c054841104b6048c03990011316068c20f8423027208a4130816e8273089401282510e1e05a40b685b1045a027405480f30246377c75180731316068c211841f20aa1dcc0ef8139131640042888515110d04e6751898b0152068c271816902da4004208825b02de1aa487b813882df1f8466b8c971a92349c6aa8d4107b6087c0a3824680e7089411680f3004a0944387816902da16c404e81231d4602a43378073083e05bc0d18fa71d8217cc6ee8ceb1b920b2445e4073844a08b4079802504a21c3c0b4816d0b6202740918ea3015209740d1873500e61dea12ec25d044a1c3c0b482510ee6077c353822d01e6377c271818b04ca098c079826b0a160b92139c2c91ef109ae87b88531a810996112870f02d2062c11684e30d4e09ac079826484bb1a9c112822d01e60094128870f02d205b42d8809d024602a40e781a3083e0974139826584ce099428542738152073c0d184e304d71aa4132d0f7064d09760e780a90b6208943878169004a09440b6822d013a1a9c07981230346138c6ef877303be0974131c2290d5243dc13188fb06a222f2131c26311aa23ac465890d122e0c5415684eb0a3634046bb82f109bd098e411845b096a166c235890a84bb089411680f3004a0944387816902da16c404e8123039e02a412e81a284c30e3c3e7425d883e073c323826682471c3c0b48ea3015205b40c3818f02462dec03984351c4217cc323889e848f2044700422d8b0a089438781691d4609443b9802d046e1a9c054822d1c1e10f40c58b55076e093c6f78246849f172c15342478a160a9c2f18266845b3a8c1288773046e03bc2f282a682db0b0c0b68f14844b02a41288fb0844716ec2a485d90a6d084e35c85a681cf039c135420586661ca20fdc7770f3907de07d82ef024d07762e082050e2906ee25a85690e3615dc48a4179846205e20d6c47307e20fa430140ab8b5e094410182b51c4a41d4895842f015607c43d7418d9e2a382c7064185881a03161b9861b19a102361c78cc48117022c04680c4822b146c2a88578816b02d408a41799cf61e62051c179014627942a889e682f3278446189de822b208408a417384a6093a0b7c427083a0262049c09311e1052e1ac83651e7e)))) (q (q (ReplayFast.packedGroup 6 0x10628180410086084c38d807b21e20dcc54e8347016501ee03885030082010c109871b063202d403d8373016e0d1c25a8a8e816f249c4a58367130d01ee020850304260a84021871b016a01c403d8185096a2a3c1ad83471b2a25d4274897c8083010405b84b5068e0d244b740b7830a263a020c18500822a7c2558a908083010425881851f4101060c28040816b12cc1468258816712d44b540b19b56143c6d9409d8a2236ca021c04321e20dcc2598347010f059c3fd40839b4e143c6d740438baa010c03e850300e2387c03d81850cce11bc2cb8083010e088c54d84b51115021e25a8921068e26b2041c2590baa1fdc23785970b7617743c287830eb21c441b0877f0f022a7c1a3897680fb096470f80710baa010c03e808305420c64148836100321a346c1900f064d020e03e85d30baa010c2818e9301060d1c1a784b5201e27fa041c5d5008601f4038900f0b6616ec14888dd0c72177a03ec5d50086140c2e9807d1d26021c4a683450105021e2ea8043201e02061a78e9480fb01f432980811311020e8078e94810306141a38a9a80fb17540218185201e3a5403e807f868a253203ec5d30baa010c8078e95030a16b433583fd0132090c038829308160d1c4d8405580aa164c2cb8a5480ab01f403f84b5149e26a452b805514dd01fe4d18a4b14a6297c02ac51b00a901f653684b514b901ee27085a280e301c470f8a630962296a039c4b514dd01c670f806d8956017e25a8a6a8087010c02f8043030a0d2454e405187fa0142021c5030085019e10182b9012d0196054882680ab11bc1fc87da80a71c5c00340518b620262027c64f05223bbc0ee87750ada2212026d0650ed20f5a023c04b10bd010e35780b280832a4c25a8ab0806f16842e1866109e63b5c3d487a10e861d247018e1908963a74340817b050618143be4035924642041f680a912b63884033403385420062016c38d003100ae2e680a680330d340158d370032331c2888db5038e192200cc0191a2a00ac69b80371b6a07043244019808233f40158d37003200d401986fb0dde00b417380551b1e0564196403380860574056802b0082072c67e80fb1a6e04fc019801900fe032c0b18161097a0cc40238f9d0ea61b6c173870106f21a543fa820318920284162803505aa0b446b38097068e0132023c02b1a6e010467e80cb01f601fc0b0833102c612f40218033003200d421f80551b1e05641a38f95008d01367c48d7310de0852023c2d51ace0b4410182c519fa03ec0ae802b1a6e00d401686f30dda1c143668f8903f635cc65282fd0932083c10a802910de38b2021c02b1a6e00cc0208cfd02ba02b40e58043003200d47908800808704fc06582e706ea00b43a986ed087e0142020c033003204043ef806480670064020815d015a00ac6cc81c9050a014c6b94019808201fc0158d3719c603dc00c8cfd00661b7c1b486f71b6a05840e28b4c8067006467e8ce3005634dc0a28041219e0b14027802b006a36640f0828502aa0cac6b9401999c603dc0158d37028a01fc06580470db61bec058816100321bb43708345219d0066020824b0b8e0574056802b024a07241ac80f71a6e0514019807f0196010c390802d0ca20ac41a285d70dca00641c7871e803310fc0ff82011c9600641e983bf072e0f246d24047805634dc67186e30dde021c2558720808305740158d37015a311c62184590db61b6437186ef0df201340fe804719fa072409f8721005a0d64328804119c6021c867863b02c5010602080659b1e01560158064808300ac69b84590db61bbc0238cfd005a0b9c02680350082015416a811e808f00ac69b804f008e0134015805383c204043f94047809a00ac69b84590db61b8c6718145219e0b14023869f03c1013e0e280c6809b00ac69b8801005634dc03f8459009a35cc0278d670db6014c173870100aa0b147c4803b033236c202ac159006a0c92029c6d90df21b6c371802b00a634da027c02b1a6e116436c86f90db61b8c03f804f00a7338c0a280f7219e0d140b0404f805634dc02782d51001013e1738de119fa0bb46c781590e5d01360158d37009a0d64324404d805634dc22c86db0dde00b467e8d99008f07146da8037805612ba016c13f1f3d00ae0158cfd009a36d40da81ab1a2a06dc6cc8037005a35cc1778cc7050a050c25381f71b4a1bcc37887070dba28dc02a8875041636b4298905e805b01346da81ab1a2a00ac67e80fb036e366401a8143005a1bc417581271b1e0b9c107818305823aec05a402d806e00ac67e84a71b4a011c6db8143009a36d40d58d1501f606dc6cc81b5198e00d436e804f005a0fa46d68875169e359c0ef80531cf500b607d81b7035600b4107805385ce2c8c09386ed00a31be428284bd02c5013e663843f08a23e7443a8dac805b00b416083cd1d76083405a404787d614e201bc04d1b6a06ac68a802b19fa03ec0af86ed006e36b40da8cc70de21b7403f8875016211a40414037809a36d40db8d99036a331c01b804f008d00de01b80350dfd00de0158cfd009a36d40d58d1501f6057c3788739036a331c03f8045006a0f4c1f883ed07d2367c6d280370732020400c853110a2076c108404d80a234540c381d5009901460158cfd094a03ec0af86ed0d9a1be404e8ca500fa01b40b081b3198e0d1c3c4404d8352) (q (ReplayFast.packedGroup 6 0x4464055900f0cd207c429e81070e5a00d418282fd0d560fec0ca80690ad600740d6840100c2004c3cb8887071e1cfc0598d5280d3009c1fd85af084206540cc85cf0ca6403c00485d501ee0e943338f250a7611bc1f88824806b173c85f90450cad009e01a802721d60d32032c5d50522028a01ac027006a39fc4748008806b009c753818d001217543348035051622cc0c8862c806b009c753818d004e009408880090baa1ab431685090032062c7e8847304cd00ce2dd824b0229009e019802709c216d425a80a11d29009e032803300123d04309862700f200d401380b70c0e01a425a85d5090a1d6c47180e5068a2aa2072c5930baa0eb41b582091f8e32c41a288a4816f12d4050c3451549009e7a0861300ca00242ea8026806b1f0c03c4027806a009a03cc065006616d4034834c80cb00cc03c80090baa18b42708aa7068a28ca028c11d1069011e05080d9033500ce02380790012175405b80330c5a138c1a28a12806712f43338027801217542d784e3015200cc0288503216e019423b83b7004e067c0d08157142102de02380090baa059c5488667135a138c01985bb05222a34295806480a300242ea85af0cd2138c0548f35006618342e990b700ca3874028847b1be2414c05a81bd0366067a023c07900120fe42cb804708de02dc54a89b321de1e143a08417075a2aaa05bc009008e02dc25a883f107626c405884e9153d02de2378597152220b441889ff135a18bc18e90ef0f0e1d848668a9b0162139c39f829914960d640f640b18b2e11bc87787850eb20a442dd83f9002e3b0c2628249049a125424b8e68813715dc25a8aa8808f00242cb825b08de09642dd8291049643bc00b87850f0613ac3a08711008e106203cc0b1013601e45528a91001219fc2ea80b714fe138c31640b789da15dc554407980f2026e04d80b189c2002433f85d50c59026e00485b70b5e12d42da809b0a36164c2a8862b0282215c05887b50ede1db439d852d218e0b5a058c6631be9026e25a852f151901f67d387251ed101b671e89b68027039469c850f1a7900261a68b030012004a021c32103e605da009c04307450026581814500da00240098667201e19b203cc3451d29004e2da84ed1e3e0d7c34287b50ece1d7c02183f90f02271c359807c8013051403685b5160616bc04d866700262a44582800900f1004e2da83f909da3c7c02185af010e3afc09990771ade00241ac861b043a1d9c3d9874b0aea096425887cd0e3a1d847dc85c514b602c42a080130b922c0204dd10d010d01b658181450b5e026c25a84ab02ce2cd40998009092201b426b87cc81372c0c0a2804306be026c3a287cd096a12ac74e80b71669026e1af8b03028a026c0a38666801305a41288008828f12d42b88406828b044488c8575068a021a0a1c4e1222d02c61de8ce90892199c23284e30152431204dc4e321f901f657f85711679010e87580690d46010c3ec8ed50cce1f3403e866d0ff501f625a84ab114600fe01f8b3a80d31a1c270816b0a02184c26a40358c0e00d2019c0331fa602a427185af1fa21cd2019c0a909c63a94034895b0a9500863338033069a043c1ba807d0caa138c80785d505420084802900309163e4405881d503621af430a8f3480431754150837500fa050c32a84e3201e05144ad81e30136075c0a38021053220a46f081a5072a0b1c40589fe828f256c1ba865503ae06c447680210c0609f20a2c37509c616b42018f91016206c40f2814481630dd42ea8299072a156c058414586ea19542d686690d1e06c404c83ff057900ce2ea803282873a9c1a64033821e00ca0a0c6670baa19fc3568ed4827f0d1c548412b91c204ac78141398b96027a099c36f1d7d02d607180a680cf02d403340ab816a02aa012c0b5004904b605a817280bb02d402e4061816a0182095c0b5057504a605a817e824f02d423e4023816a008a092c0b510e5002605a8008824702d41e0411d816a1bfa08cc0b50de9044605a8572821702d43654101816a1b0207dc0b50d4d03de05a865e81eb02d42f740f3816a176a070c0b50b3d035e05a8566805f02d40174077816a01da068c0b50b5219ac10180d101ae1a4c34580dd09a243b47ab8e250a0e036423c849d01c20e8475740d781ae172c749834c81cb144428a8dc281bf144428a8dce81af03443468e2501a2035c34685a901be038605a825504ae3ccc87691031eae063c27c8fab0685037e2c784390ade06247ab40d7816a03443468f330ca618643358479090612041e780df01ae38942c7825709a643b47ab81871c4613e206fc0b5084a107c08583a904ae095425d802e81af034435180d70d1a0c1c1c184fe81a3037c2e585a90bee17ec1f880d11d760382068c5cb0b5217dc2fd83f1056a080c1b980d11c5a038674680b5056a0b7c16e823b02421362068c0b50b963d9c30c87a30c86034206fc2b50b963d9c06f870f20ea047206fc0b501be0ad410185a90b9619ac19c818101320ffc07086531c5a036424e40e1816a172c15a8f670d8202d42d490b521520b7411b829f09b201bc08c40df8b963d9c74d90ed22060346283866b01c209542e580f31de20ad408e40cb8b6e220a063c2951ab502de24490e8816b02d443184b110a902d625a84ab10d502ce484890b0aa2241203dc2a113d20062021c5030425) (ReplayFast.packedGroup 6 0x12742dc83a507e6047400e80a3072a005c25a84e7006a06e41ae80df1a85007640a8d52802f0e5403284b51d721e143ac8ec3080d004e01386690022041c22982b3000e00242ea85af0ab6403c019848500a63d840098017105637b200bc69315ae0c42009c669004e080c00e85af0012446400380530066403c2ea84850022041c0098047180a010c229855b0b72005c145900f0cce3ae43c387cd0eea13ac4158116802f211c07b808b074a03c41f980768027114c3bd850700261f3427584ef11fd004e2ea855b1b5201946f640118b5e00240138007003a403c0198053223202ac7b08669002242f42bf81f3002e0ddc2ea90171fca156c2428fd120b2047477b8013071e349441b865d021900d62888d4a802f42f40f98efd073e17542ad8485002e37e477d83f301aa014200bd0bd03e615fc10185d501220184153806b02620ba402a4011804e403c2d780090baa00cc2428053003a3d840088691006a005a008c5af004e3d841018421223202ac00485d5201e001c00e80550066121402986690132004402580170d4200e4024404b84de07cc2ea855b00d23f941bb804b009e01640328291124a37b202cc2c519f636a46d084a90aae0bb467082d51b0d013e13781f3058a012c027819503163d4418f872305222492027c26f0406011c412812d074a0352025c1af1f262092008c5af0cd2026401380090baa403c003803301f21ba47e8801121520eec09682dd0c460f3c1d44049804e403c00485d5090a0ba43cd90b1054e0964148803d86c2364201cc10902a21a9201ac5d5007a211c0f986e91fa242a40284017804e403c00485d500661214029801d223202ac00b88470dd242a402a83fb02620ba200bc027201e16bc00485d5006612140298007223202ac33480990d42022c2dc824309ce024c25b83891af2332413f80170ccd00ce01381e7003a001c88c80ab0b5e3d8480780090baa19a42e980590cce165c01a80990072090c2da866507f2012401990f9096e0e243f188f505221472019c6690b5e00242ea80271ec2001c2e98059201e079c88c801d006a012433380390b6a0fe404c859700a602ac12d8fe506ee156c1ca803308be37b40d985111aa500ce2ea83770cca012c05c81b3091a3f444a9867b09d2021c12c8aff00662c12025c5d5087e414c1f488af091a11cc858804a8093174c04c82030566041c70f8067009202d47f290a320a500d62e98203217a15fc20280e1006a0fec02380d90d4201840ad83750ef500e600485af004e403c33485d50ba60164333859700a6007400380ab1ec2026401c8067009e43e41a6404f8ba6080c2ea83591fca0ddc46d845f00e202e40de81b3008e066c09683a505a60a2c02780a321de39ac08940678ba6080c15981071c3e01247f288db08be425c78040398ba616bc33480990012009c210900f0baa01643338597087e014c00e8007040644640558f61055e019c311807900de01d41f480391c3e01240538fe520a500e62ea82430406040c02a832d05be063c0ca8039015a02f487c8359009e028c03285bb21de39ac144404f84b212d4255804f167d01e631185d50ba63c0445384e70a0606ec04940678cd20024013900f0baa096c05d8067044e123482684732162038c025c601009601e4148825880f3023465d405984a60162029c027201e014c00440598812026200ec027201e002400e805388de199a00ec00700121754013801d04d2412c0f485af084206440cb809503ce4464807866900a6001c00485d50ab6009c2d7900f0cd2019403c848500b2174c04c40798722354a02ccf61201e080c2ea8669090a036c07080bf0071014e2ea855b00a636ac69a8485013a174c226809880a71754051839503ea16ec25a85971d721e1c3c287330e8218dc20c8b46803b16bc0138421033200242ea801d0ffe398200ec5af004e10840cc82e305660b6c00485d5000e016480789530fde0eec1f08623014a0494334801122320b1412d905104e23f3c12183a9003a1a840cc81970cce1f7c23788d700d2014c6b080651ad901a66bd80651ae1014e13d829703a634ba00ec953012a139c33383cf0b2e11bc281809310da1632003c5af004e108400485d50ca6173c00390bf0a7e0fac8389063208a439a003c5cf0ca6009c88c85af084200242ea866900f23cc4003853d041e09bc11990e4800f009c2d78669001217548079119003a0a6403c81fd09ce194c21080ab020e123c02981cf032e09bc0f4866708de145c3b287630ede1c5c3ac8ec30b6a18dc551800713ad014e004801d004e19a43298107091e403c2d785d52232080c03c81fd0156028413781e90cce014c0cd82d500d1014e14c84e70b9e194c0ae808f0f9a0fdc0fc80530eba13042da4053896a101c260813d01361d7402989e08143009c80786690ca6041c24785af0012446400e829909ce10847b080950322066441786ab0cce0c0c2cb846f1bee43ec04940798ca6080c7e886e9046201dc73080eb008e01e40838f6f1e4901e6854817880c30b544a980f3033500d6101802f081e0fec02385031f4d00762e786530b5e009c21080090baa19a400e8035217e14fc1f5907120c6439a01ac03500c20b7416d81790c4606641694061a0b20674138403585fa05da00ec5af004e3d8400485d508423f942e786530a62))) (q (q (ReplayFast.packedGroup 6 0x1c25a8901008200fc5744011802a017c008866707f2199400a85a5096a274c4218b3e8023199c008801f002a008425a8347153d00861d18203056a38b4009802110dd007e2b8882106b2436c25a8e2680231f0c3338011003e2cec00ac007002612c42558009027e25b2009c0130cfe444c00a8331000e15d400f834b00fd005608880130cfe444c00a84ab1522007c4ff40159402007c54f4013874600541a6802320d2004c3518484802b00541a68501000e138400986a30542020c41e801f0fed00561a6850109c20052011c1430699007e1a28007069e1f4c00f8111068a234200fc4b5001100664ce8a17066a283200ac42102d644a2009c50102d609b2005c2b703ce07c416e8233023d00160398a5e80030ad4001800511c20d042ff866f1d96099c19d800110b100160018ecb000a17fc00580d109ca063c006c2b51d3e080c337833d06821c3c085858f00661a5404b400b8006001415a804b0bfe080c337800b00b6047c0c7833d06821c3c74b80390b02163c12b80330029002e005800f0699002e002818f1ead001615a82df0096000c10180050b961e2c005832d12a642d42d580530bea38b42b0400b856a0b7c0259075216a0cb2002c2b505c60014073819a800b000c0118267099a05a42844003856a19bc02a80030bfe001400580ef0096014406483410046133c20f84e480170014006800300aa0ad40058f031c4a0d0402387f5026e0b1446b8023003206441c887f119ae33d464b822b07ca011406987d48017000c00287f5001a01541f885e7004e004c16a87f5056a0b14011801907220e0c66b8cc31a8e04dc67a800b0dca1b4400f8c9701d206440249098803f033410d4013801a000c00287f504820fc402a82b505c641cc091812701d21434063803b00ae0162002c005001b000c15a902111b2014478183f1001a03b40958ae300260b72006c8d900a2000c78182510b0e1604810805500460fc4337816921b6003c8588123033610b4042400581da2844711804e80070154354800302d20ad4101833d06b20e8c8898f350cce051c004400380aa000c35481110a11000e03085e90bda17cc02a801f0882001475680270cf600a401885110006205c7218cf117ea32f45fc8d3f07ca129406687c11202240c78686c30cb6196400680ff01fa1b6c7688b61015d00c62f985ed00c2007c00284411d5a19ec01485111a5100a61c6838f19de237c23040278cde038c0144005856a007c16e844100c217b42f980550baa04a4013843f02d20cf483a83411d2e010c12b815103963f2c33d87d1007a0a342888d291a4634b469a8cef11be0bb40024027856a007c220806102d20d0474b8257209e1d3200fc34d0bda0154354806505aa17cc722815900c2008c33885e1056a0b14198812900d20d043878e9704ae2c2c0a8832d0332072c10c904f1f96009c3e588190062019c40e801f03a60744725872706ae14440f7406780ce07bc259406780ce1f42034c06500aa01840234067851a00f2032c0550d52018415a85f3004604ec33782031e6a04140cd8169069901862f485ed0bc2015415a82030d5219f40ca82df15c6408403e405980762282009c23b00250156876834c80a70ad4101809f01ea07c457681e680a30ad4077804b13a1013e0908440807b00f42788fa2809708f43bc400f856a0b741b783731ade003c0d987f5046e3e0a007c8d904aa0ad41b9836f1ade0b747ad83fb088204841b78135056a0b7402184410fea0654007404986420c8c03b4001899a239c0004047831e008a021c36f1cf500f639e89da8073033c1bf40358a1237ca019c4c901ad00ae10180cf0d5500a601580c2804f11e4827402182da12ea00ec1010049004e0ab8076802316740f583c4801300740b485b50012004c00e90751eae3a5c1ac908500221d9c3af84ed0d121e0401040098026080c00485a70745002600e8013001243b4593401d8026080c00e85a711fa16d427680270ebe1edc78f84fc804f16d4009900f0cce1e044774021938e38243e4401d801223da009c575000e0d3c2594009800e16d40098009002243b4198863d0f7e1ef405888a8801300242ef834f1449004e00485b50bbe2c6c0a08b170c820a4c2cc84ed08de032a004c0090baa004c00bc6ad00f5004e2da801312da005c0108011128624d408790e31241005e2da801312da154431585930cca11bc1fc810f124215642dd8787022a1d84121906d1d7a250a009c293047e16ec122801300420044550834f1d2a27d42a88cb48027164c28d866507f2423c75c4011a01e199a004c5b50b6e19fc2ea80090d5a1bac2a887b50eda32a476a8666801325b40a0800909ee2c12004c3f90b6e164c28d86651396091470382be800f009c2d780090baa3c2c2d780270842004430d800703e6324417181990f35001e01380110caa186c2d784211ec21a2c346800705be063c0ca8151039a0d32003c5af004e3d840088655223202ac00485d5201e0154003855b0cce11bc34690b112a63d44153848d003a028c032803c8023001c01385af0842004410b82b30086004c2af806d03320b8a009c0070cd2009c2d78011042e010c71e8107223202641d38029042100460038027223202ac80780090baa19a40298033090a156c00882b30086041c2478c0500260dd41888667025e) (ReplayFast.packedGroup 5 0x34002803306a624e44a08019043a3a9c3e24005801a0d441a980050012002c74a89391eaa1e843ab87810045002e01990ed001200140068353113a226c7aa87a10d922262004c005006600041a88353126243b444a4005800200cc1a8825121d60014004833f02ba22e40198029003e139c1a88e950c52003476b87a10eae3a1c4604009800a00cc87590f710a600cc00290eb00123c54155835906a2000445c8351006643dc45a83511d2a18a476b87a70ec21c7432282f320da12d40fe8541217e28e41a888c4801300cc1a8800521d6057400580090926009a004c3511d2a18a4000800880170d440028e95001a0eba004c7471171001601990eb21ee05b40148001001a0ad406e90751e66002c0ae83e701ea004409c8004800300cc01082b5004a09442d8816d003a1dcc0048ea50b0a07cc0f8802f000200a412780dd074236fa000c2510ee607cc00e85851d4a3ccc83b85b120ea19bc00a907908a61dec0008fd1054e03bc6df8e0f0f76063c0154003800600c2012c353096500861a88033004a0d4c46e40138ee200d2002c0331e6600a406e848f002600344348f6f10de00f401b80050c6200ec23f8693004100ee53387470ccd00de00680370076199c26387470c622bfa01ec01d01521e4a01dcb311666273c0268b2e806f003401b8905121222b40268906806f130c3af87ab1e6e244c72888f280330d4408d400d806603ec1a88037001a00fc01d803f001a00dc0198351003228ac87588bc8033003401b83510cea3c743d4876d0c6600cc01f8b41001a00dc08c81750216132c26480fb06a21e4434b809f007a11b400c85430ba2265a01fc00d006e00cc1a8835312821154448400d806e00cc08c817506a641d4006860e806f00cc07d8353006e199c08c81750216139c7ab83590992037431f86850f621adc83a85a11e3a03044b6403786a20d4c01b8891006e19fc0198175031900de01981750216139c07d835106a63a5c1b1803f006e0fd43d886b70cce09dc76b403f926224d448f8393125900f652290eb118d00ee50990eb117100de83a89f513e218cc01d803713ee01744f9403b8112394201cc8031ab100ce1a480868027004c1b88f0706e23d9434d816902ea448a018c8e1054a018a014c0c50699009e87588be80470d4c1a88936804300844408d08804322046f14007800e16f200fc0070d39005600386a88027001c3574011800e1392004c1711e29001e00a8007001225dc25a89628013004400a801300120d1c54540118022403c25a80808023005400880131125004600f80111d4e005416c401f803e199c00a82f7115615c200fc667002a)) (q (ReplayFast.packedGroup 3 0x302009c033001a00040028015001241dc008801280171104008818700710026002801506a23a543148ed70f42380c00483511d2a18a476b87a11c06003400584dd0c821c4c4cd400b86a23a543148ed70f42380c019800b0036332c1ac8018803700cc128832700360d641c28381067e35040c58dc88037002c1a88e950c523b5c3d08e0300330874466400b86a23a543148ed70f421d5c3c087a90e86106c1fc8e030f4e1d8438e80330cc205a47538ebf1e2a0c9c1ac82ab043a207c84e89fb1b92316468b864520da0bd4179801b0d8e150458783d10aae088425f8f1119ca3c340db81c70332074c2bd400986a2) (ReplayFast.packedGroup 2 0x70002199c00280150002003401980090026000c00580111eae00e46e4800f1ffa00b2001c353001a004c0198009056a00140018f5721b6057400b84dd0296006200bc7d10f5a3a1c3af87ab1dae18a44c882bf1251000e1ac8019002a12b44508ea711b2005c85880028033168426e897f0fa2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23889 : (runProg 6 (evenMask 217) (s23889,get4 s23889 0) p23889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h44 h46 h48 h64 h78 h87 h96 h106 h107 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u108 := (R u44 Z2242 44)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23889 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4266,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z928,(R Z5331 u107 107),Z928,Z928⟩,⟨(R u117 Z1905 117),Z6326,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z202 65),(R Z4712 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,Z5531,Z1137,Z1137⟩,⟨Z2068,(R Z6670 u64 64),Z2068,Z2068⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5026 u15 15) u107 107) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1374,(R (R Z5756 u106 106) u107 107),Z1374,Z1374⟩,⟨Z2443,Z7245,Z2443,Z2443⟩,Z3491⟩,⟨⟨Z644,Z5171,Z644,Z644⟩,⟨(R u32 (R u30 Z1607 30) 32),Z6006,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R u117 Z2741 117),(R Z7631 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4312,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R (R Z5373 u106 106) u107 107),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1954,Z6406,Z1954,Z1954⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z254 u14 14),(R Z4920 u15 15),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5557 u107 107),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u44 Z2151 44),Z6826,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3263⟩,⟨⟨(R u78 Z478 78),(R (R Z5063 u87 87) u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1422,(R Z5782 u106 106),Z1422,Z1422⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7410 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3585⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5208 u87 87),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u65 Z1694 65),(R Z6086 u46 46),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2761 53),Z7667,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3873⟩⟩,⟨⟨⟨Z88,Z4414,Z88,Z88⟩,⟨(R u68 Z1016 68),Z5411,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1982,Z6486,Z1982,Z1982⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z330 u87 87),(R Z4944 u15 15),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u121 Z1279 121),(R (R Z5669 u106 106) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2316 u46 46),(R Z6942 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3352⟩,⟨⟨(R u4 Z554 4),Z5087,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1498 u94 94),(R (R Z5811 u107 107) u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2666,(R Z7443 u64 64),Z2666,Z2666⟩,Z3672⟩,⟨⟨Z747,(R Z5263 u87 87),Z747,Z747⟩,⟨Z1782,Z6162,Z1782,Z1782⟩,⟨(R u53 Z2819 53),(R Z7719 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4085 u15 15) u107 107)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4579 u106 106) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u30 Z1090 30),(R Z5468 u106 106),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2028,Z6590,Z2028,Z2028⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z366 68),(R Z4998 u15 15),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1338,(R (R Z5714 u106 106) u124 124),Z1338,Z1338⟩,⟨(R u78 Z2384 78),Z7112,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3413⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5146,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1558 32),(R Z5866 u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2716 u114 114) u124 124),Z7506,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3756⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5300 u87 87) u114 114) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 (R u4 Z1836 4) 44),Z6238,(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨Z2893,(R Z7822 u64 64),Z2893,Z2893⟩,(R Z4196 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4282,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z941,(R Z5353 u106 106),Z941,Z941⟩,⟨(R u117 Z1913 117),(R Z6346 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z212 65),(R Z4728 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1153,(R Z5539 u124 124),Z1153,Z1153⟩,⟨(R Z2080 u112 112),Z6702,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3237⟩,⟨⟨(R u65 Z424 65),(R Z5032 u15 15),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R (R Z5760 u106 106) u107 107),Z1389,Z1389⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z7287 u46 46),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z3500⟩,⟨⟨(R u78 Z680 78),(R Z5184 u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1612 32),(R Z6026 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2747 117),(R Z7639 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4366,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R (R Z5379 u106 106) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1963,Z6426,Z1963,Z1963⟩,(R u57 Z2947 57)⟩,⟨⟨(R u78 Z274 78),(R (R (R Z4927 u15 15) u87 87) u106 106),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1234 u96 96),(R (R Z5574 u114 114) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2207,(R Z6838 u64 64),Z2207,Z2207⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R Z515 u15 15),(R (R Z5070 u87 87) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5786 u106 106) u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2576,Z7423,Z2576,Z2576⟩,Z3603⟩,⟨⟨Z734,(R (R Z5219 u87 87) u124 124),Z734,Z734⟩,⟨Z1706,Z6102,Z1706,Z1706⟩,⟨(R u117 Z2782 117),Z7675,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4478 u107 107),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1036 53),Z5417,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1998,(R Z6492 u64 64),Z1998,Z1998⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z335 4),(R (R Z4949 u15 15) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u30 Z1300 30),(R Z5684 u124 124),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2322,Z7003,Z2322,Z2322⟩,Z3359⟩,⟨⟨(R u44 (R u4 Z561 4) 44),(R Z5106 u107 107),(R u44 (R u4 Z561 4) 44),(R u44 (R u4 Z561 4) 44)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5829 u124 124),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2671,(R Z7467 u64 64),Z2671,Z2671⟩,Z3684⟩,⟨⟨Z752,(R (R (R Z5271 u87 87) u106 106) u114 114),Z752,Z752⟩,⟨(R Z1813 u107 107),Z6178,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2833 117),(R (R Z7729 u46 46) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4134⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4610 u107 107) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1108,(R Z5476 u107 107),Z1108,Z1108⟩,⟨(R u48 Z2032 48),(R Z6614 u46 46),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z373 68),(R (R Z5009 u15 15) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1346,(R (R Z5722 u107 107) u124 124),Z1346,Z1346⟩,⟨(R u48 Z2402 48),(R Z7162 u64 64),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3420⟩,⟨⟨(R u78 Z628 78),(R Z5152 u106 106),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1566,(R Z5872 u124 124),Z1566,Z1566⟩,⟨(R u53 Z2722 53),Z7514,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3763⟩,⟨⟨Z864,(R Z5309 u87 87),Z864,Z864⟩,⟨(R u68 Z1851 68),Z6270,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2899,(R Z7837 u46 46),Z2899,Z2899⟩,(R (R Z4219 u87 87) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4295,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z966 u87 87),(R Z5360 u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1924,Z6370,Z1924,Z1924⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z219 65),(R Z4905 u15 15),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1191 32),(R (R Z5548 u106 106) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2089 57),(R Z6763 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3246⟩,⟨⟨(R u65 Z431 65),(R (R Z5042 u15 15) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R Z5767 u106 106),Z1393,Z1393⟩,⟨(R u48 (R u44 Z2461 44) 48),(R Z7306 u64 64),(R u48 (R u44 Z2461 44) 48),(R u48 (R u44 Z2461 44) 48)⟩,Z3536⟩,⟨⟨(R u78 Z687 78),(R Z5191 u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z6042,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u117 Z2752 117),Z7654,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4383 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5389 u107 107),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1968,(R Z6446 u64 64),Z1968,Z1968⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4934 u15 15) u87 87) u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1248 57),(R Z5584 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 (R u44 Z2248 44) 48),(R Z6882 u64 64),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,Z3318⟩,⟨⟨Z540,Z5076,Z540,Z540⟩,⟨Z1447,(R Z5791 u107 107),Z1447,Z1447⟩,⟨Z2613,(R Z7430 u46 46),Z2613,Z2613⟩,Z3635⟩,⟨⟨Z738,(R (R Z5232 u87 87) u124 124),Z738,Z738⟩,⟨Z1735,Z6122,Z1735,Z1735⟩,⟨(R u117 Z2789 117),(R (R Z7684 u46 46) u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4536,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),Z5430,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2008,Z6510,Z2008,Z2008⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z345 4),(R (R Z4957 u15 15) u107 107),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1317,Z5698,Z1317,Z1317⟩,⟨Z2334,(R Z7035 u64 64),Z2334,Z2334⟩,Z3376⟩,⟨⟨(R u68 Z574 68),Z5114,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R (R Z5854 u114 114) u124 124),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2677,Z7476,Z2677,Z2677⟩,Z3696⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R (R Z5280 u87 87) u107 107),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R Z1817 u107 107),Z6202,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2844 117),Z7785,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4676 u114 114),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1124 u94 94),(R Z5498 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u48 Z2045 48),Z6630,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3158⟩,⟨⟨Z384,(R (R Z5013 u15 15) u106 106),Z384,Z384⟩,⟨Z1361,(R Z5741 u114 114),Z1361,Z1361⟩,⟨(R u48 Z2407 48),Z7191,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3427⟩,⟨⟨(R u78 Z633 78),(R Z5156 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1592,Z5970,Z1592,Z1592⟩,⟨(R u53 Z2728 53),Z7572,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3782⟩,⟨⟨Z895,Z5315,Z895,Z895⟩,⟨(R u68 Z1863 68),Z6298,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2904,(R Z7842 u64 64),Z2904,Z2904⟩,(R (R Z4242 u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4303 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,Z5368,Z970,Z970⟩,⟨(R Z1948 u46 46),Z6390,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z249 u14 14),(R (R Z4912 u15 15) u107 107),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1205,(R (R Z5553 u107 107) u114 114),Z1205,Z1205⟩,⟨(R u121 Z2126 121),Z6798,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3258⟩,⟨⟨(R Z462 u14 14),(R (R Z5046 u15 15) u114 114),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 Z1401 32),(R (R Z5777 u106 106) u114 114),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2507,Z7385,Z2507,Z2507⟩,Z3550⟩,⟨⟨(R u78 Z696 78),(R (R Z5198 u87 87) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u1 Z1663 1),Z6066,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2757 53),(R Z7659 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4406,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5405 u114 114) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1974,Z6466,Z1974,Z1974⟩,(R u57 Z2955 57)⟩,⟨⟨Z316,(R Z4940 u15 15),Z316,Z316⟩,⟨(R u121 Z1271 121),(R (R Z5663 u106 106) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 (R u44 Z2261 44) 48),Z6933,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,Z3337⟩,⟨⟨(R Z545 u107 107),Z5080,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1487,(R (R Z5802 u107 107) u114 114),Z1487,Z1487⟩,⟨Z2649,Z7438,Z2649,Z2649⟩,Z3647⟩,⟨⟨Z742,(R (R Z5258 u87 87) u106 106),Z742,Z742⟩,⟨(R (R Z1763 u106 106) u114 114),Z6142,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u53 Z2809 53),Z7699,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4566 u106 106) u114 114),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1070 u87 87),(R Z5461 u124 124),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2021,(R Z6529 u64 64),Z2021,Z2021⟩,(R u44 Z3060 44)⟩,⟨⟨(R u4 Z352 4),(R (R Z4976 u15 15) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1330,(R Z5705 u124 124),Z1330,Z1330⟩,⟨Z2346,Z7083,Z2346,Z2346⟩,Z3384⟩,⟨⟨(R u68 Z586 68),Z5137,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1553,(R (R Z5860 u114 114) u124 124),Z1553,Z1553⟩,⟨Z2691,(R (R Z7485 u46 46) u64 64),Z2691,Z2691⟩,Z3735⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5289 u87 87) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1828 4),Z6222,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2880 u64 64),Z7806,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4182⟩⟩,⟨⟨⟨Z175,(R Z4692 u114 114),Z175,Z175⟩,⟨(R Z1128 u94 94),(R Z5507 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2059,(R Z6650 u64 64),Z2059,Z2059⟩,(R Z3207 u94 94)⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5018 u15 15) u106 106) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1368,(R Z5747 u124 124),Z1368,Z1368⟩,⟨Z2415,Z7221,Z2415,Z2415⟩,Z3443⟩,⟨⟨Z638,(R Z5163 u107 107),Z638,Z638⟩,⟨(R (R Z1601 u87 87) u96 96),Z5986,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u53 Z2736 53),Z7599,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3799⟩,⟨⟨(R Z914 u114 114),(R Z5324 u124 124),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u53 Z1879 53),Z6307,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2908,(R Z4252 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4274 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,Z5338,Z932,Z932⟩,⟨(R u117 Z1907 117),(R Z6334 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z206 65),Z4714,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1143,(R Z5533 u107 107),Z1143,Z1143⟩,⟨Z2072,(R Z6690 u46 46),Z2072,Z2072⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z5028 u15 15) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R (R Z5757 u106 106) u107 107),Z1375,Z1375⟩,⟨Z2447,Z7259,Z2447,Z2447⟩,Z3493⟩,⟨⟨Z645,(R (R Z5180 u114 114) u124 124),Z645,Z645⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z6014 u46 46),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u117 Z2742 117),Z7634,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4314,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R Z5374 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1955,Z6414,Z1955,Z1955⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z256 78),(R (R Z4922 u15 15) u87 87),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R Z1231 u87 87),(R Z5560 u114 114),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u44 Z2194 44),Z6827,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3292⟩,⟨⟨(R Z490 u106 106),(R (R Z5064 u87 87) u107 107),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1423,(R (R Z5783 u106 106) u124 124),Z1423,Z1423⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7411,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3591⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5212 u87 87) u106 106),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u65 Z1698 65),Z6090,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2762 53),Z7671,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4418,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R Z5412 u124 124),Z1023,Z1023⟩,⟨Z1984,(R Z6489 u64 64),Z1984,Z1984⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z332 u87 87),(R (R Z4946 u15 15) u114 114),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u121 Z1280 121),(R Z5670 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2318 u46 46),(R Z6945 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3353⟩,⟨⟨(R u44 (R u4 Z555 4) 44),(R Z5092 u106 106),(R u44 (R u4 Z555 4) 44),(R u44 (R u4 Z555 4) 44)⟩,⟨Z1499,(R (R Z5814 u107 107) u124 124),Z1499,Z1499⟩,⟨Z2667,Z7455,Z2667,Z2667⟩,Z3675⟩,⟨⟨Z749,(R Z5264 u87 87),Z749,Z749⟩,⟨Z1787,(R Z6166 u64 64),Z1787,Z1787⟩,⟨(R u53 Z2820 53),Z7720,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4122 u87 87)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4580 u106 106) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u30 Z1093 30),(R (R Z5470 u106 106) u124 124),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2029,Z6594,Z2029,Z2029⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z367 68),(R (R Z4999 u15 15) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1339 u94 94),(R Z5715 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u78 Z2394 78),(R Z7117 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3415⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5148 u106 106) u107 107),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1560 32),(R Z5867 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2717 u124 124),Z7509,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3759⟩,⟨⟨(R u65 Z845 65),(R (R Z5302 u87 87) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),Z6250,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2894,(R Z7827 u46 46),Z2894,Z2894⟩,(R Z4198 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4290 u114 114),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z942,(R Z5354 u107 107),Z942,Z942⟩,⟨(R u117 Z1914 117),Z6350,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z213 65),Z4730,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,(R (R Z5542 u106 106) u107 107),Z1182,Z1182⟩,⟨(R Z2081 u112 112),(R Z6706 u64 64),(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3243⟩,⟨⟨(R u65 Z427 65),(R (R Z5033 u15 15) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R (R Z5762 u106 106) u114 114),Z1390,Z1390⟩,⟨(R Z2451 u112 112),(R (R Z7289 u46 46) u64 64),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3501⟩,⟨⟨(R u78 Z682 78),Z5186,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1614 32),Z6030,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2748 117),Z7640,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4368,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R Z5381 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1964,(R Z6434 u46 46),Z1964,Z1964⟩,(R u57 Z2948 57)⟩,⟨⟨Z277,(R (R (R Z4928 u15 15) u87 87) u107 107),Z277,Z277⟩,⟨Z1235,(R Z5576 u114 114),Z1235,Z1235⟩,⟨(R u48 (R u44 Z2243 44) 48),(R Z6862 u64 64),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z517,(R Z5072 u87 87),Z517,Z517⟩,⟨(R Z1444 u124 124),(R (R Z5787 u106 106) u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2581,Z7426,Z2581,Z2581⟩,Z3613⟩,⟨⟨Z735,(R Z5221 u87 87),Z735,Z735⟩,⟨Z1712,Z6110,Z1712,Z1712⟩,⟨(R u117 Z2783 117),Z7676,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4480 u107 107),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5421 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2001,Z6497,Z2001,Z2001⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z339 4),(R Z4950 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1302,(R Z5693 u114 114),Z1302,Z1302⟩,⟨Z2323,(R Z7015 u64 64),Z2323,Z2323⟩,Z3372⟩,⟨⟨(R u4 Z563 4),Z5111,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u30 Z1505 30),(R Z5832 u124 124),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2672,Z7468,Z2672,Z2672⟩,Z3686⟩,⟨⟨Z753,(R (R (R Z5274 u87 87) u106 106) u124 124),Z753,Z753⟩,⟨Z1814,Z6182,Z1814,Z1814⟩,⟨(R u117 Z2834 117),(R Z7731 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z4147⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4612 u107 107) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1114,(R (R Z5478 u107 107) u124 124),Z1114,Z1114⟩,⟨Z2033,Z6618,Z2033,Z2033⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z377 68),(R Z5010 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1347,(R Z5724 u107 107),Z1347,Z1347⟩,⟨(R u48 Z2403 48),(R (R Z7169 u46 46) u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3422⟩,⟨⟨(R u78 Z629 78),(R Z5153 u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1568,Z5954,Z1568,Z1568⟩,⟨(R u53 Z2724 53),(R Z7521 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3776⟩,⟨⟨Z882,(R (R Z5310 u87 87) u124 124),Z882,Z882⟩,⟨(R u68 Z1854 68),(R Z6278 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2901,(R (R Z7839 u46 46) u64 64),Z2901,Z2901⟩,(R (R Z4220 u87 87) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4296,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z967,Z5362,Z967,Z967⟩,⟨Z1937,Z6374,Z1937,Z1937⟩,(R u121 Z2933 121)⟩,⟨⟨Z225,(R Z4907 u15 15),Z225,Z225⟩,⟨(R u32 Z1197 32),(R Z5549 u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2095 57),Z6781,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3247⟩,⟨⟨Z436,(R (R Z5043 u15 15) u114 114),Z436,Z436⟩,⟨Z1394,(R (R Z5774 u106 106) u114 114),Z1394,Z1394⟩,⟨(R u48 Z2463 48),Z7341,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3538⟩,⟨⟨(R u78 Z689 78),Z5192,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1623 32),Z6050,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2754 53),(R Z7656 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4386 u107 107),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),Z5396,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1971,Z6450,Z1971,Z1971⟩,(R u57 Z2952 57)⟩,⟨⟨Z304,(R (R Z4936 u15 15) u87 87),Z304,Z304⟩,⟨(R u121 Z1265 121),(R Z5585 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u48 (R u44 Z2249 44) 48),(R Z6883 u64 64),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,Z3319⟩,⟨⟨(R Z541 u107 107),Z5077,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u30 Z1450 30),(R Z5792 u107 107),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2623,Z7431,Z2623,Z2623⟩,Z3641⟩,⟨⟨Z739,(R Z5234 u87 87),Z739,Z739⟩,⟨Z1736,Z6126,Z1736,Z1736⟩,⟨Z2806,Z7685,Z2806,Z2806⟩,Z3883⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4554 u106 106) u107 107),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),(R Z5444 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2010,(R Z6518 u46 46),Z2010,Z2010⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z346 4),(R (R Z4963 u15 15) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1322,(R Z5699 u124 124),Z1322,Z1322⟩,⟨Z2342,Z7038,Z2342,Z2342⟩,Z3378⟩,⟨⟨(R u68 Z577 68),Z5127,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5856 u114 114),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2681,Z7477,Z2681,Z2681⟩,Z3726⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R (R (R Z5282 u87 87) u107 107) u124 124),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1818,Z6206,Z1818,Z1818⟩,⟨(R u117 Z2846 117),(R Z7791 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z4174⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4678 u114 114),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1125,(R Z5500 u124 124),Z1125,Z1125⟩,⟨(R u48 Z2050 48),(R Z6638 u46 46),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z387,(R (R (R Z5015 u15 15) u106 106) u114 114),Z387,Z387⟩,⟨Z1363,(R Z5742 u114 114),Z1363,Z1363⟩,⟨(R u48 Z2409 48),(R Z7198 u46 46),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3428⟩,⟨⟨(R u78 Z634 78),(R Z5157 u107 107),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1595,Z5974,Z1595,Z1595⟩,⟨(R u53 Z2729 53),(R Z7577 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3784⟩,⟨⟨Z901,Z5316,Z901,Z901⟩,⟨(R Z1865 u108 108),Z6302,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2905,(R (R Z7850 u46 46) u64 64),Z2905,Z2905⟩,(R (R Z4243 u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4306,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),Z5369,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1949 u46 46),Z6394,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z250 u14 14),(R Z4913 u15 15),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1221,(R Z5554 u107 107),Z1221,Z1221⟩,⟨(R u121 Z2128 121),Z6803,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3259⟩,⟨⟨Z464,(R (R Z5048 u15 15) u124 124),Z464,Z464⟩,⟨Z1404,(R (R Z5778 u106 106) u114 114),Z1404,Z1404⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7394 u46 46) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3574⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5200 u87 87),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u1 Z1668 1),Z6070,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2758 53),Z7660,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4409 u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5407 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1975,Z6470,Z1975,Z1975⟩,(R u57 Z2956 57)⟩,⟨⟨Z322,(R Z4941 u15 15),Z322,Z322⟩,⟨(R u121 Z1274 121),(R Z5664 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2266 44),Z6934,(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3339⟩,⟨⟨Z546,Z5084,Z546,Z546⟩,⟨(R Z1495 u94 94),(R (R (R Z5804 u107 107) u114 114) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2660,(R Z7440 u46 46),Z2660,Z2660⟩,Z3649⟩,⟨⟨Z744,(R (R Z5259 u87 87) u107 107),Z744,Z744⟩,⟨(R (R Z1764 u106 106) u114 114),Z6146,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u53 Z2810 53),(R Z7701 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4058 u15 15)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4568 u106 106) u114 114),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1076,(R (R Z5464 u106 106) u107 107),Z1076,Z1076⟩,⟨Z2024,(R Z6530 u64 64),Z2024,Z2024⟩,(R u44 Z3066 44)⟩,⟨⟨(R u4 Z353 4),(R Z4977 u15 15),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1335 u94 94),(R Z5706 u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2347,(R Z7094 u64 64),Z2347,Z2347⟩,Z3385⟩,⟨⟨(R u68 Z589 68),(R Z5138 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1554 32),(R (R Z5861 u114 114) u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z7487 u64 64),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,Z3737⟩,⟨⟨Z811,(R Z5291 u87 87),Z811,Z811⟩,⟨(R u4 Z1831 4),Z6226,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2881 u64 64),(R Z7807 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4706,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1132,Z5508,Z1132,Z1132⟩,⟨Z2060,(R Z6658 u46 46),Z2060,Z2060⟩,(R Z3208 u94 94)⟩,⟨⟨(R u1 Z398 1),(R (R Z5019 u15 15) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,(R Z5750 u124 124),Z1369,Z1369⟩,⟨Z2418,Z7232,Z2418,Z2418⟩,Z3445⟩,⟨⟨Z639,(R Z5164 u107 107),Z639,Z639⟩,⟨(R Z1602 u96 96),Z5994,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u117 Z2737 117),Z7621,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3801⟩,⟨⟨(R Z915 u114 114),Z5326,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u53 Z1885 53),Z6314,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2909,Z4254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4275 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z935,Z5339,Z935,Z935⟩,⟨(R u117 Z1909 117),Z6338,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z207 65),(R Z4722 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1146,Z5534,Z1146,Z1146⟩,⟨(R Z2077 u112 112),(R Z6694 u46 46),(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z5030 u15 15) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,(R (R (R Z5758 u106 106) u107 107) u124 124),Z1384,Z1384⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z7274 u46 46),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,Z3495⟩,⟨⟨Z651,(R Z5182 u114 114),Z651,Z651⟩,⟨(R u32 (R u30 Z1609 30) 32),Z6018,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u117 Z2744 117),Z7635,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4346 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R (R Z5376 u106 106) u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1961,Z6418,Z1961,Z1961⟩,(R u121 Z2945 121)⟩,⟨⟨(R u78 Z262 78),(R (R Z4923 u15 15) u87 87),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5563 u124 124),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u44 Z2196 44),(R Z6828 u64 64),(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨Z493,(R Z5065 u87 87),Z493,Z493⟩,⟨(R Z1441 u96 96),(R Z5784 u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2572,Z7417,Z2572,Z2572⟩,Z3593⟩,⟨⟨Z732,(R (R Z5213 u87 87) u107 107),Z732,Z732⟩,⟨(R u65 Z1700 65),Z6094,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2763 53),(R Z7672 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4420,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),Z5414,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1986,(R Z6490 u64 64),Z1986,Z1986⟩,(R u57 Z3003 57)⟩,⟨⟨(R Z333 u87 87),(R Z4947 u15 15),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1288,(R Z5671 u106 106),Z1288,Z1288⟩,⟨(R Z2319 u46 46),Z6971,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3355⟩,⟨⟨(R u4 Z557 4),(R Z5099 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R Z5815 u107 107) u124 124),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2668,(R Z7457 u46 46),Z2668,Z2668⟩,Z3677⟩,⟨⟨Z750,(R (R Z5265 u87 87) u124 124),Z750,Z750⟩,⟨Z1788,Z6170,Z1788,Z1788⟩,⟨(R u53 Z2821 53),(R Z7722 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4126⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4600 u107 107) u114 114),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1103,(R Z5472 u106 106),Z1103,Z1103⟩,⟨Z2030,Z6602,Z2030,Z2030⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z371 68),(R Z5004 u15 15),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1340 u94 94),(R Z5717 u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7127 u64 64),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3417⟩,⟨⟨(R u78 Z626 78),(R Z5149 u106 106),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u32 Z1562 32),Z5868,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2718 u114 114) u124 124),Z7510,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,Z3761⟩,⟨⟨(R u65 Z849 65),(R Z5303 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 (R u4 Z1838 4) 44),Z6262,(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨Z2895,(R (R Z7829 u46 46) u64 64),Z2895,Z2895⟩,(R (R Z4214 u87 87) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4291 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R Z5357 u114 114),Z958,Z958⟩,⟨(R u117 Z1917 117),Z6354,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z214 65),Z4732,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1184 32),(R (R Z5545 u106 106) u114 114),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2082 u112 112),(R Z6710 u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3244⟩,⟨⟨(R u65 Z428 65),(R Z5034 u15 15),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,(R (R Z5765 u106 106) u124 124),Z1391,Z1391⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z7291 u64 64),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3503⟩,⟨⟨(R u78 Z683 78),Z5189,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z6034,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R u117 Z2749 117),Z7641,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4381 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R Z5382 u107 107),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1965,Z6438,Z1965,Z1965⟩,(R u57 Z2949 57)⟩,⟨⟨Z281,(R (R Z4929 u15 15) u87 87),Z281,Z281⟩,⟨(R u57 Z1239 57),(R Z5578 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2245 44),Z6871,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R Z518 u15 15),Z5073,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5788 u106 106),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2582,Z7427,Z2582,Z2582⟩,Z3619⟩,⟨⟨Z736,(R (R Z5225 u87 87) u106 106),Z736,Z736⟩,⟨Z1729,Z6114,Z1729,Z1729⟩,⟨(R u117 Z2787 117),(R Z7677 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4496,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1039 53),(R Z5422 u107 107),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2005,Z6498,Z2005,Z2005⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z340 4),(R Z4951 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u30 Z1305 30),(R (R Z5695 u114 114) u124 124),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2325,(R Z7026 u64 64),Z2325,Z2325⟩,Z3373⟩,⟨⟨(R u44 (R u4 Z564 4) 44),(R Z5112 u124 124),(R u44 (R u4 Z564 4) 44),(R u44 (R u4 Z564 4) 44)⟩,⟨(R u30 Z1509 30),(R Z5835 u124 124),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2673,(R Z7473 u64 64),Z2673,Z2673⟩,Z3689⟩,⟨⟨Z754,(R (R Z5276 u87 87) u106 106),Z754,Z754⟩,⟨(R Z1815 u107 107),Z6186,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2835 117),(R Z7732 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩,(R Z4149 u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4614 u107 107),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1115,(R Z5485 u124 124),Z1115,Z1115⟩,⟨(R u48 Z2038 48),Z6622,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z378 68),(R Z5011 u15 15),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1349,(R Z5729 u124 124),Z1349,Z1349⟩,⟨(R u48 Z2404 48),(R Z7171 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3424⟩,⟨⟨(R u78 Z631 78),(R (R Z5154 u106 106) u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1571,Z5958,Z1571,Z1571⟩,⟨(R u53 Z2725 53),Z7555,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3778⟩,⟨⟨Z885,(R (R Z5311 u87 87) u124 124),Z885,Z885⟩,⟨(R u68 Z1857 68),Z6286,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2902,Z7840,Z2902,Z2902⟩,(R Z4222 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4298,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z968 u87 87),(R Z5364 u107 107),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1943,Z6378,Z1943,Z1943⟩,(R u121 Z2934 121)⟩,⟨⟨Z228,(R Z4909 u15 15),Z228,Z228⟩,⟨(R u32 Z1200 32),(R Z5550 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2100 57),Z6782,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3256⟩,⟨⟨Z440,(R (R (R Z5044 u15 15) u114 114) u124 124),Z440,Z440⟩,⟨(R u32 Z1395 32),(R (R Z5775 u106 106) u114 114),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u48 (R u44 Z2472 44) 48),(R Z7342 u64 64),(R u48 (R u44 Z2472 44) 48),(R u48 (R u44 Z2472 44) 48)⟩,Z3539⟩,⟨⟨(R u78 Z691 78),(R Z5193 u87 87),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6054,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2755 53),Z7657,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4390,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5403 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1972,Z6458,Z1972,Z1972⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z306 u15 15),(R Z4937 u15 15),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1268 121),Z5586,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 (R u44 Z2254 44) 48),(R Z6900 u64 64),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,Z3323⟩,⟨⟨(R Z543 u107 107),(R Z5078 u106 106),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1473,(R (R Z5793 u107 107) u124 124),Z1473,Z1473⟩,⟨Z2634,Z7432,Z2634,Z2634⟩,Z3642⟩,⟨⟨Z740,(R (R Z5249 u87 87) u107 107),Z740,Z740⟩,⟨(R Z1760 u106 106),Z6134,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2807 53),(R Z7686 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4556 u106 106) u107 107),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R Z5448 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2012,Z6522,Z2012,Z2012⟩,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z347 4),(R Z4964 u15 15),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1328,Z5701,Z1328,Z1328⟩,⟨Z2344,(R Z7067 u64 64),Z2344,Z2344⟩,Z3380⟩,⟨⟨(R u68 Z580 68),(R Z5128 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u30 Z1518 30),(R (R Z5857 u114 114) u124 124),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2684,(R Z7478 u64 64),Z2684,Z2684⟩,Z3729⟩,⟨⟨(R u78 Z785 78),(R (R Z5284 u87 87) u107 107),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u4 Z1822 4),Z6210,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2859,(R (R Z7793 u46 46) u64 64),Z2859,Z2859⟩,Z4175⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4686 u114 114),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1126 u94 94),Z5502,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2053,Z6642,Z2053,Z2053⟩,Z3205⟩,⟨⟨(R u1 Z389 1),(R (R Z5016 u15 15) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1364,(R Z5744 u124 124),Z1364,Z1364⟩,⟨Z2412,(R Z7201 u64 64),Z2412,Z2412⟩,Z3430⟩,⟨⟨(R u78 Z635 78),(R Z5161 u107 107),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1598,Z5978,Z1598,Z1598⟩,⟨(R u53 Z2731 53),Z7582,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3787⟩,⟨⟨Z911,(R Z5317 u106 106),Z911,Z911⟩,⟨Z1871,Z6305,Z1871,Z1871⟩,⟨Z2906,(R Z7852 u64 64),Z2906,Z2906⟩,(R (R Z4244 u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4310,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z5370 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1951,(R Z6398 u64 64),Z1951,Z1951⟩,(R u121 Z2939 121)⟩,⟨⟨Z251,(R (R Z4918 u15 15) u124 124),Z251,Z251⟩,⟨Z1224,(R Z5555 u107 107),Z1224,Z1224⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6805 u64 64),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3260⟩,⟨⟨(R Z466 u14 14),(R (R Z5055 u15 15) u124 124),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 Z1407 32),(R Z5779 u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7396 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3575⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5202 u87 87) u114 114),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1689 65),Z6074,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2759 53),Z7665,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4410 u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),Z5408,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1976,(R Z6478 u46 46),Z1976,Z1976⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z328 u87 87),(R (R Z4942 u15 15) u106 106),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u121 Z1276 121),(R (R Z5666 u106 106) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,Z6935,Z2295,Z2295⟩,Z3341⟩,⟨⟨(R u4 Z548 4),(R Z5085 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1496 u94 94),(R (R Z5806 u107 107) u114 114),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2661,Z7441,Z2661,Z2661⟩,Z3651⟩,⟨⟨Z745,(R Z5260 u87 87),Z745,Z745⟩,⟨Z1765,(R Z6154 u46 46),Z1765,Z1765⟩,⟨(R u53 Z2817 53),(R Z7704 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4081 u15 15) u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4572 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u30 Z1087 30),(R Z5465 u106 106),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2026,Z6570,Z2026,Z2026⟩,(R u44 Z3072 44)⟩,⟨⟨(R u68 Z361 68),(R Z4991 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1336 u94 94),(R (R Z5708 u106 106) u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2382,(R Z7106 u64 64),Z2382,Z2382⟩,Z3386⟩,⟨⟨Z599,(R Z5142 u114 114),Z599,Z599⟩,⟨(R u32 Z1555 32),(R Z5862 u114 114),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z7488 u64 64),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z3738⟩,⟨⟨(R u1 Z814 1),(R (R Z5298 u87 87) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 (R u4 Z1833 4) 44),(R Z6230 u64 64),(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨(R Z2883 u64 64),(R (R Z7814 u46 46) u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4708,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1134,(R Z5523 u107 107),Z1134,Z1134⟩,⟨Z2062,Z6662,Z2062,Z2062⟩,(R Z3209 u94 94)⟩,⟨⟨(R u1 Z401 1),(R (R Z5020 u15 15) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1372,(R (R Z5753 u106 106) u107 107),Z1372,Z1372⟩,⟨Z2441,(R Z7237 u64 64),Z2441,Z2441⟩,Z3446⟩,⟨⟨Z640,Z5168,Z640,Z640⟩,⟨(R (R Z1603 u87 87) u96 96),Z5998,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u117 Z2738 117),(R Z7622 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3803⟩,⟨⟨Z917,Z5329,Z917,Z917⟩,⟨(R u117 Z1900 117),Z6318,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2910,Z4256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4278 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z938,Z5352,Z938,Z938⟩,⟨(R u117 Z1911 117),Z6342,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z208 65),(R Z4726 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1151,(R Z5536 u114 114),Z1151,Z1151⟩,⟨(R Z2078 u112 112),(R (R Z6698 u46 46) u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z5031 u15 15),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,(R (R Z5759 u106 106) u107 107),Z1388,Z1388⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7282 u64 64),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3498⟩,⟨⟨(R u78 Z679 78),Z5183,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1611 32),Z6022,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2745 117),Z7637,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4358 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R Z5377 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1962,Z6422,Z1962,Z1962⟩,Z2946⟩,⟨⟨(R u78 Z263 78),(R (R Z4926 u15 15) u87 87),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5565,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u44 Z2198 44),Z6831,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R Z514 u15 15),(R Z5069 u87 87),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5785 u106 106),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2574,(R Z7422 u64 64),Z2574,Z2574⟩,Z3602⟩,⟨⟨Z733,(R Z5218 u87 87),Z733,Z733⟩,⟨(R u65 Z1703 65),(R Z6098 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2781 117),(R Z7674 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4474 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5416 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1995,(R Z6491 u64 64),Z1995,Z1995⟩,(R u57 Z3010 57)⟩,⟨⟨Z334,(R Z4948 u15 15),Z334,Z334⟩,⟨(R u30 Z1299 30),(R (R Z5677 u107 107) u124 124),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2320 u46 46),(R Z6981 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3357⟩,⟨⟨(R u4 Z560 4),Z5101,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R (R Z5825 u114 114) u124 124),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2670,(R Z7460 u64 64),Z2670,Z2670⟩,Z3682⟩,⟨⟨Z751,(R (R (R Z5268 u87 87) u106 106) u107 107),Z751,Z751⟩,⟨Z1789,Z6174,Z1789,Z1789⟩,⟨(R u53 Z2822 53),(R Z7727 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4130⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4604 u107 107),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1105,(R Z5473 u107 107),Z1105,Z1105⟩,⟨Z2031,Z6606,Z2031,Z2031⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z372 68),(R Z5008 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1341,(R Z5720 u107 107),Z1341,Z1341⟩,⟨Z2401,Z7160,Z2401,Z2401⟩,Z3418⟩,⟨⟨(R u78 Z627 78),(R (R Z5151 u106 106) u114 114),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1564,(R Z5869 u124 124),Z1564,Z1564⟩,⟨(R u53 Z2721 53),(R Z7511 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3762⟩,⟨⟨Z859,(R (R Z5304 u87 87) u124 124),Z859,Z859⟩,⟨(R u68 Z1848 68),Z6266,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2897,(R Z7831 u64 64),Z2897,Z2897⟩,(R (R Z4218 u87 87) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4292 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z964 u87 87),Z5359,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1919,Z6358,Z1919,Z1919⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z218 65),(R (R Z4904 u15 15) u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1186,(R Z5547 u106 106),Z1186,Z1186⟩,⟨Z2083,(R Z6747 u64 64),Z2083,Z2083⟩,Z3245⟩,⟨⟨(R u65 Z430 65),(R Z5035 u15 15),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,(R Z5766 u106 106),Z1392,Z1392⟩,⟨(R u48 (R u44 Z2459 44) 48),(R Z7303 u46 46),(R u48 (R u44 Z2459 44) 48),(R u48 (R u44 Z2459 44) 48)⟩,Z3505⟩,⟨⟨(R u78 Z685 78),(R Z5190 u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z6038,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R u117 Z2751 117),(R Z7642 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4382 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R (R Z5387 u107 107) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1966,Z6442,Z1966,Z1966⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z302 u15 15),(R (R Z4932 u15 15) u87 87),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1242 57),(R Z5581 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 (R u44 Z2247 44) 48),(R Z6873 u64 64),(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨Z531,Z5074,Z531,Z531⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5790 u107 107) u114 114),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2585,Z7428,Z2585,Z2585⟩,Z3632⟩,⟨⟨Z737,(R (R Z5226 u87 87) u107 107),Z737,Z737⟩,⟨Z1734,Z6118,Z1734,Z1734⟩,⟨(R u117 Z2788 117),(R Z7682 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4502 u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5428 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2007,Z6502,Z2007,Z2007⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z341 4),(R Z4952 u15 15),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1316,(R Z5697 u114 114),Z1316,Z1316⟩,⟨Z2330,(R (R Z7033 u46 46) u64 64),Z2330,Z2330⟩,Z3375⟩,⟨⟨(R u44 (R u4 Z566 4) 44),Z5113,(R u44 (R u4 Z566 4) 44),(R u44 (R u4 Z566 4) 44)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5853 u114 114),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2675,(R Z7475 u46 46),Z2675,Z2675⟩,Z3691⟩,⟨⟨Z758,(R (R Z5277 u87 87) u107 107),Z758,Z758⟩,⟨(R Z1816 u107 107),Z6190,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2843 117),Z7784,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4150 u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4634,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1123 u94 94),(R (R Z5496 u114 114) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u48 Z2044 48),(R Z6626 u64 64),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5012 u15 15) u106 106) u107 107),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1358,Z5731,Z1358,Z1358⟩,⟨(R u48 Z2406 48),Z7190,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3425⟩,⟨⟨(R u78 Z632 78),(R Z5155 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1591,Z5962,Z1591,Z1591⟩,⟨(R u53 Z2726 53),(R Z7565 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3780⟩,⟨⟨Z887,(R Z5312 u87 87),Z887,Z887⟩,⟨(R u68 Z1860 68),Z6294,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2903,(R Z7841 u64 64),Z2903,Z2903⟩,(R Z4238 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4302 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z969 u87 87),(R Z5367 u114 114),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1945 u46 46),(R Z6386 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2936 121)⟩,⟨⟨Z244,(R Z4910 u15 15),Z244,Z244⟩,⟨(R u32 Z1202 32),(R Z5551 u107 107),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2102 57),(R Z6792 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3257⟩,⟨⟨(R Z461 u14 14),(R (R Z5045 u15 15) u114 114),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1398,(R (R (R Z5776 u106 106) u114 114) u124 124),Z1398,Z1398⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R Z7352 u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,Z3540⟩,⟨⟨(R u78 Z693 78),(R Z5197 u87 87),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1659,Z6058,Z1659,Z1659⟩,⟨(R u53 Z2756 53),Z7658,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4398 u114 114),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5404 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1973,Z6462,Z1973,Z1973⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z307 u15 15),(R Z4938 u15 15),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u121 Z1270 121),(R Z5660 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 (R u44 Z2259 44) 48),Z6902,(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,Z3331⟩,⟨⟨(R Z544 u107 107),(R Z5079 u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1485,(R Z5795 u107 107),Z1485,Z1485⟩,⟨Z2635,(R Z7433 u64 64),Z2635,Z2635⟩,Z3644⟩,⟨⟨Z741,(R (R Z5255 u87 87) u124 124),Z741,Z741⟩,⟨(R (R Z1762 u106 106) u114 114),Z6138,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u53 Z2808 53),(R Z7687 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4565 u106 106) u114 114),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R Z5451 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2013,Z6526,Z2013,Z2013⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z351 4),(R Z4965 u15 15),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1329,(R Z5702 u124 124),Z1329,Z1329⟩,⟨Z2345,(R Z7081 u64 64),Z2345,Z2345⟩,Z3382⟩,⟨⟨(R u68 Z583 68),(R Z5135 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u30 (R Z1525 u14 14) 30),(R Z5859 u114 114),(R u30 (R Z1525 u14 14) 30),(R u30 (R Z1525 u14 14) 30)⟩,⟨Z2689,(R Z7483 u46 46),Z2689,Z2689⟩,Z3733⟩,⟨⟨(R u78 Z786 78),(R (R Z5286 u87 87) u114 114),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1825 4),(R Z6218 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2878,(R Z7804 u46 46),Z2878,Z2878⟩,(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4690 u114 114),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1127 u94 94),Z5505,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2057,Z6646,Z2057,Z2057⟩,(R Z3206 u94 94)⟩,⟨⟨(R u1 Z392 1),(R (R Z5017 u15 15) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1367,Z5745,Z1367,Z1367⟩,⟨Z2413,Z7220,Z2413,Z2413⟩,Z3441⟩,⟨⟨Z637,(R (R Z5162 u107 107) u124 124),Z637,Z637⟩,⟨(R (R Z1600 u87 87) u96 96),Z5982,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u53 Z2735 53),Z7585,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3793⟩,⟨⟨(R Z913 u114 114),Z5323,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u53 Z1874 53),Z6306,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2907,(R Z4250 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4311,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),Z5371,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1952,Z6402,Z1952,Z1952⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z253 u14 14),(R Z4919 u15 15),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5556 u107 107) u124 124),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2145,Z6818,Z2145,Z2145⟩,Z3261⟩,⟨⟨(R u78 Z472 78),(R Z5057 u87 87),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1418,(R (R Z5780 u106 106) u124 124),Z1418,Z1418⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7399,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3577⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5204 u87 87),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1692 65),Z6078,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2760 53),(R Z7666 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4411 u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5409 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1977,Z6482,Z1977,Z1977⟩,Z2999⟩,⟨⟨Z329,(R (R Z4943 u15 15) u107 107),Z329,Z329⟩,⟨(R u121 Z1277 121),(R Z5667 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2308,Z6940,Z2308,Z2308⟩,Z3351⟩,⟨⟨(R u4 Z551 4),Z5086,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1497 u94 94),(R (R Z5808 u107 107) u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2665,Z7442,Z2665,Z2665⟩,Z3671⟩,⟨⟨Z746,(R (R Z5262 u87 87) u114 114),Z746,Z746⟩,⟨Z1770,Z6158,Z1770,Z1770⟩,⟨(R u53 Z2818 53),(R Z7711 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4083 u15 15) u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4574 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1088,(R (R Z5467 u106 106) u114 114),Z1088,Z1088⟩,⟨Z2027,Z6578,Z2027,Z2027⟩,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z365 68),(R (R Z4993 u15 15) u107 107),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1337 u94 94),(R Z5712 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u78 Z2383 78),Z7107,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3412⟩,⟨⟨Z619,Z5143,Z619,Z619⟩,⟨(R u32 Z1557 32),Z5865,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2715 u114 114),Z7501,(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3739⟩,⟨⟨(R u65 Z840 65),(R (R Z5299 u87 87) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),Z6234,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2885 u64 64),(R Z7817 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z4194 u87 87)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4710 u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,(R Z5529 u124 124),Z1135,Z1135⟩,⟨Z2066,Z6666,Z2066,Z2066⟩,Z3211⟩,⟨⟨(R u1 Z402 1),(R (R Z5021 u15 15) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1373,(R (R (R Z5755 u106 106) u107 107) u114 114),Z1373,Z1373⟩,⟨Z2442,Z7242,Z2442,Z2442⟩,Z3489⟩,⟨⟨Z641,(R Z5169 u124 124),Z641,Z641⟩,⟨(R (R Z1604 u87 87) u96 96),Z6002,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u117 Z2740 117),(R (R Z7629 u46 46) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3806⟩,⟨⟨Z922,(R Z5330 u106 106),Z922,Z922⟩,⟨(R u117 Z1903 117),Z6322,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2911,Z4258⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23889 ok23889)
