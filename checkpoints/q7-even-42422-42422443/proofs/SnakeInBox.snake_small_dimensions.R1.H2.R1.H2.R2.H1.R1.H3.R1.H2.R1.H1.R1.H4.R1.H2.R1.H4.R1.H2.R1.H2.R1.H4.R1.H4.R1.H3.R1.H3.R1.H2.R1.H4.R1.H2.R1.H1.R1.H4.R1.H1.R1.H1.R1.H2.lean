import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s24702 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9060728886) (lf 155653) (lf 155653)) (node (lf 1035923583082487942) (lf 8053850166) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758980235) (lf 124809468690492) (lf 13758980235) (lf 13758980235)) (node (lf 811059) (lf 1044956072177893432) (lf 811059) (lf 811059))) (node (node (lf 1646745) (lf 125353251962980) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 112158642536524) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5973368853) (lf 7969669057857863204878) (lf 5973368853) (lf 5973368853)) (lf 3195149)) (node (node (lf 10182836929063844724740) (lf 1026915280557473836) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098979476296204436) (lf 1022399588180606988) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510338135) (lf 8191075027137100775446) (lf 6510338135) (lf 6510338135)) (lf 3490125)) (node (node (lf 6375612443) (lf 837768495193604148) (lf 6375612443) (lf 6375612443)) (node (lf 1515681) (lf 1022439171539320858) (lf 1515681) (lf 1515681)) (node (lf 128108541542600) (lf 8191210140623480274976) (lf 128108541542600) (lf 128108541542600)) (lf 3408255))) (node (node (node (lf 1335431) (lf 1035940073541779532) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 8486421110491804434490) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301381) (lf 1022435876628267088) (lf 121510062301381) (lf 121510062301381)) (node (lf 16443547829) (lf 990906279982137406) (lf 16443547829) (lf 16443547829))) (node (node (lf 9887797105876965343236) (lf 9060679792) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959783715618958) (lf 1026938369496318038) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610110881991) (lf 7010555459613533536270) (lf 122610110881991) (lf 122610110881991)) (lf 3244321)) (node (node (lf 3825410071) (lf 810743598894448686) (lf 3825410071) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 1022398488803180558) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1585320401054597152) (lf 990900779739562006) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440987)) (node (node (lf 10551960982613844508694) (lf 981883682330198068) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1026930679425286276) (lf 124809335013408) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1007659) (lf 7010591500505180471332) (lf 1007659) (lf 1007659)) (lf 1026915281966759980))) (node (node (node (lf 1613957) (lf 119853210615815) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 981886981804605498) (lf 11611234443) (lf 11611234443)) (node (lf 14966939791) (lf 990879888347234316) (lf 14966939791) (lf 14966939791)) (node (lf 1693419988264484952) (lf 1044957174105440350) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1140973581) (lf 8486313016404165951532) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 8486529214475047567450) (lf 3959857203) (lf 3959857203)) (node (lf 6510288921) (lf 6789122476433113088020) (lf 6510288921) (lf 6510288921)) (lf 3211569)) (node (node (lf 14564139161) (lf 8043699246124900122670) (lf 14564139161) (lf 14564139161)) (node (lf 105015911211163) (lf 1022407285298987028) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108474179749) (lf 8191210137324945391642) (lf 128108474179749) (lf 128108474179749)) (lf 3424615)) (node (node (lf 12013887651) (lf 98964503199796) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 1022431475763118118) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194637) (lf 999920074561929252) (lf 7584194637) (lf 7584194637)) (lf 95666572230702))) (node (node (node (lf 335897) (lf 126450683084805) (lf 335897) (lf 335897)) (node (lf 97318390292621) (lf 8043744298613848326220) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432137) (lf 7674701295563557027852) (lf 14027432137) (lf 14027432137)) (lf 3162371)) (node (node (lf 14027071633) (lf 918828889500385324) (lf 14027071633) (lf 14027071633)) (node (lf 31339638464533) (lf 126452293746784) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610245066907) (lf 999920073488187412) (lf 122610245066907) (lf 122610245066907)) (lf 3506491)) (node (node (lf 10403094669) (lf 1035923579323858990) (lf 10403094669) (lf 10403094669)) (node (lf 69823216705583) (lf 972859989528608790) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870068535266394278) (lf 8191147090228696973344) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424627)) (node (node (lf 30239724216359) (lf 981902372551442486) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270279) (lf 1022421581366280248) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 8560118009296671146032) (lf 7449927727) (lf 7449927727)) (lf 98964099989509)))) (node (node (node (node (lf 286727) (lf 102261024309255) (lf 286727) (lf 286727)) (node (lf 3288670247) (lf 125352379449398) (lf 3288670247) (lf 3288670247)) (node (lf 14698504387) (lf 1022431477373730878) (lf 14698504387) (lf 14698504387)) (node (lf 2007267) (lf 120959030247484) (lf 2007267) (lf 2007267))) (node (node (lf 1812045835) (lf 125353252077668) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510375) (lf 1026932873683042380) (lf 97318524510375) (lf 97318524510375)) (node (lf 186922882973716) (lf 7010456380421731205134) (lf 186922882973716) (lf 186922882973716)) (lf 3211535)) (node (node (lf 1237015) (lf 1035922480349102124) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 1022408384273760268) (lf 34638441930791) (lf 34638441930791)) (node (lf 8523604059) (lf 7010555464011580047382) (lf 8523604059) (lf 8523604059)) (lf 3391829)) (node (node (lf 4228128783) (lf 8412634130898297126964) (lf 4228128783) (lf 4228128783)) (node (lf 13356277955) (lf 792721501991600160) (lf 13356277955) (lf 13356277955)) (node (lf 128108541313192) (lf 990910676015448096) (lf 128108541313192) (lf 128108541313192)) (lf 3539327))) (node (node (node (lf 1597579) (lf 112159246762060) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 8043744288718243676218) (lf 12416589993) (lf 12416589993)) (node (lf 130306155323533) (lf 1022439175700070488) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147479) (lf 8560262132181328658494) (lf 8121147479) (lf 8121147479))) (node (node (lf 11611021453) (lf 8926511224) (lf 11611021453) (lf 11611021453)) (node (lf 11215841098488869093392) (lf 8486529212276024311894) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976533143) (lf 7674674275065304383502) (lf 122609976533143) (lf 122609976533143)) (lf 3195173)) (node (node (lf 5972893717) (lf 981880382318624814) (lf 5972893717) (lf 5972893717)) (node (lf 12416622745) (lf 1022407284896333838) (lf 12416622745) (lf 12416622745)) (node (lf 811075) (lf 8191327228716233981974) (lf 811075) (lf 811075)) (lf 3318163)) (node (node (lf 1297089471455625232) (lf 98963563479092) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630687899719) (lf 1022413883442593828) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941731) (lf 990893084097576996) (lf 1941731) (lf 1941731)) (lf 94566926385196))) (node (node (node (lf 319495) (lf 1035947767908483077) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 102262635233338) (lf 12550758539) (lf 12550758539)) (node (lf 999913480043151502) (lf 7674584201973245181964) (lf 999913480043151502) (lf 999913480043151502)) (lf 1693419987324829752)) (node (node (lf 2214731789) (lf 963864884029079596) (lf 2214731789) (lf 2214731789)) (node (lf 3959840787) (lf 1035947768579670106) (lf 3959840787) (lf 3959840787)) (node (lf 119311374549144) (lf 738671706776043540) (lf 119311374549144) (lf 119311374549144)) (lf 3424565)) (node (node (lf 6107389979) (lf 963865984212058158) (lf 6107389979) (lf 6107389979)) (node (lf 102816283967642) (lf 124804502355988) (lf 102816283967642) (lf 102816283967642)) (node (lf 9003056068993060733092) (lf 6789140497428692369440) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391851)) (node (node (lf 88253503491431971867082756) (lf 1026922976333217846) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 124806381404208) (lf 4899528773) (lf 4899528773)) (node (lf 7315497005) (lf 8560081975002093977638) (lf 7315497005) (lf 7315497005)) (lf 837768495663366196))) (node (node (node (lf 1187975) (lf 9060614240) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907620) (lf 963882478497087564) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 712787) (lf 8560172032700990390284) (lf 712787) (lf 712787)) (lf 3326211)) (node (node (lf 1543675923) (lf 963864884700430380) (lf 1543675923) (lf 1543675923)) (node (lf 11363446580124630417428) (lf 1035953266137808996) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 999920078253801626) (lf 7674539171474529533974) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277117)) (node (node (lf 14832378005) (lf 95665968316462) (lf 14832378005) (lf 14832378005)) (node (lf 8523341879) (lf 1022405086678351898) (lf 8523341879) (lf 8523341879)) (node (lf 1908841) (lf 7305739403486046912544) (lf 1908841) (lf 1908841)) (lf 3252619)) (node (node (lf 56628003266595) (lf 117655261069366) (lf 56628003266595) (lf 56628003266595)) (node (lf 15638012101) (lf 1022435875017654328) (lf 15638012101) (lf 15638012101)) (node (lf 1958063) (lf 990896383437815856) (lf 1958063) (lf 1958063)) (lf 98964973010996)))) (node (node (node (node (lf 286739) (lf 102263507894330) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 126452293746742) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 1044959920871243838) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 120960238354492) (lf 2023635) (lf 2023635))) (node (node (lf 13624254603) (lf 126452897808486) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221903) (lf 112158240014412) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 7010483402019495477262) (lf 1761367) (lf 1761367)) (lf 3277077)) (node (node (lf 84023517546404981246148614) (lf 94566456688684) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 1022421578413490188) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332690018385) (lf 7969822184643240591382) (lf 53332690018385) (lf 53332690018385)) (lf 3539285)) (node (node (lf 4228079639) (lf 918833288486420532) (lf 4228079639) (lf 4228079639)) (node (lf 14161600707) (lf 87967574491168) (lf 14161600707) (lf 14161600707)) (node (lf 893003) (lf 1044956070567280672) (lf 893003) (lf 893003)) (lf 810742499852582956))) (node (node (node (lf 7158066364012550996100) (lf 1035945570965700694) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 963872582355566650) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 1044959923018727518) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800631) (lf 990906280519008326) (lf 8523800631) (lf 8523800631))) (node (node (lf 1171471) (lf 783720899605282860) (lf 1171471) (lf 1171471)) (node (lf 11879702701) (lf 117655798153302) (lf 11879702701) (lf 11879702701)) (node (lf 9076770979996205891734) (lf 990896381156114446) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162407)) (node (node (lf 10268893333) (lf 95665565122606) (lf 10268893333) (lf 10268893333)) (node (lf 33539064487963) (lf 1022424877082640398) (lf 33539064487963) (lf 33539064487963)) (node (lf 1859779) (lf 6789122479731647971354) (lf 1859779) (lf 1859779)) (lf 3514795)) (node (node (lf 2617548835) (lf 1026919678603984948) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1022431475628900388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958091) (lf 7674701308757696561188) (lf 1958091) (lf 1958091)) (lf 94567060717612))) (node (node (node (lf 1368199) (lf 119855828041818) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 1026922977675739194) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071978770662473870) (lf 6789194529629104635916) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2007261)) (node (node (lf 5436088337) (lf 94566456148012) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 119855224062042) (lf 12550824099) (lf 12550824099)) (node (lf 14564262040) (lf 8560027921910960783380) (lf 14564262040) (lf 14564262040)) (lf 3424567)) (node (node (lf 14698111123) (lf 981880384734838830) (lf 14698111123) (lf 14698111123)) (node (lf 173726931304500) (lf 1022435872601735188) (lf 173726931304500) (lf 173726931304500)) (node (lf 108203214782563847118798918) (lf 990882088712699936) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375473)) (node (node (lf 99517413531813) (lf 963882476215304246) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416069) (lf 972874283179769904) (lf 5436416069) (lf 5436416069)) (node (lf 1941709) (lf 7674701309857208188966) (lf 1941709) (lf 1941709)) (lf 981883683739484212))) (node (node (node (lf 1187973) (lf 9060679776) (lf 1187973) (lf 1187973)) (node (lf 1062946280693858444) (lf 8486484170782192386124) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 999920072951316492) (lf 6107619411) (lf 6107619411)) (lf 3514795)) (node (node (lf 10134659219) (lf 8412697176895033917484) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 125352782266468) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853197) (lf 6125039690877872898070) (lf 14832853197) (lf 14832853197)) (lf 3162439)) (node (node (lf 990879889287708812) (lf 98963563135028) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12819308721) (lf 1022418280818081818) (lf 12819308721) (lf 12819308721)) (node (lf 66528037642341) (lf 972865486348320800) (lf 66528037642341) (lf 66528037642341)) (lf 3449251)) (node (node (lf 88859811084653856798556166) (lf 1026940568519524406) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 104460248924220) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510992432) (lf 882806686598266936) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 9060483126)))) (node (node (node (node (lf 1138821) (lf 112159246516300) (lf 1138821) (lf 1138821)) (node (lf 7046897705) (lf 7896125300132025040954) (lf 7046897705) (lf 7046897705)) (node (lf 12249124496039062568972) (lf 124809335308356) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1728691) (lf 122060555403324) (lf 1728691) (lf 1728691))) (node (node (lf 11476885643) (lf 126452897923174) (lf 11476885643) (lf 11476885643)) (node (lf 105015105872015) (lf 8412697199984778100822) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511432038939215151174) (lf 8191075022739054264334) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277079)) (node (node (lf 117657878806662) (lf 810743596881182766) (lf 117657878806662) (lf 117657878806662)) (node (lf 31339772813337) (lf 1022435872064864268) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585320401457315920) (lf 7674701301061115166742) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473751)) (node (node (lf 6375858203) (lf 963869284357554228) (lf 6375858203) (lf 6375858203)) (node (lf 6778626117) (lf 1022425977802244128) (lf 6778626117) (lf 6778626117)) (node (lf 909387) (lf 7969786163542802956324) (lf 909387) (lf 909387)) (lf 918828890909671468))) (node (node (node (lf 565253) (lf 117656804851798) (lf 565253) (lf 565253)) (node (lf 3959775243) (lf 8412697184591615311930) (lf 3959775243) (lf 3959775243)) (node (lf 14027382927) (lf 6051207673089068548108) (lf 14027382927) (lf 14027382927)) (node (lf 16577781975) (lf 1044956073788506192) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745239183) (lf 7527082324569524437036) (lf 11745239183) (lf 11745239183)) (node (lf 11879686289) (lf 1035947767908532314) (lf 11879686289) (lf 11879686289)) (node (lf 8120901719) (lf 1044956069359321102) (lf 8120901719) (lf 8120901719)) (lf 3359023)) (node (node (lf 12416393365) (lf 8412553062806469427246) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 124809334865934) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13134568226422340206660) (lf 8191075029336124031002) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3457381)) (node (node (lf 11476967587) (lf 1035926878395613236) (lf 11476967587) (lf 11476967587)) (node (lf 118210990497987) (lf 1022413883576811558) (lf 118210990497987) (lf 118210990497987)) (node (lf 1663147) (lf 8560172045895129923620) (lf 1663147) (lf 1663147)) (lf 95666437881902))) (node (node (node (lf 204807) (lf 119855693938778) (lf 204807) (lf 204807)) (node (lf 33538124849165) (lf 1035930177333149754) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192721) (lf 7231952416195958210572) (lf 62128917192721) (lf 62128917192721)) (lf 14093884496544902529086)) (node (node (lf 11879456911) (lf 837764096744439852) (lf 11879456911) (lf 11879456911)) (node (lf 31339638579237) (lf 125352379449440) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765696389844703002650) (lf 936830091722719252) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3309881)) (node (node (lf 981886983751221386) (lf 95665565466670) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638576148527) (lf 1022408384944848918) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407277777063) (lf 7231916398394055458848) (lf 131407277777063) (lf 131407277777063)) (lf 3482023)) (node (node (lf 8412526037914533249156) (lf 1035940071326974006) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 1022439173015715888) (lf 7047094345) (lf 7047094345)) (node (lf 7584211047) (lf 8191327237512327004198) (lf 7584211047) (lf 7584211047)) (lf 1026919680013271092))) (node (node (node (lf 1253521) (lf 9060728928) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 1026932871938179148) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 6124994650483552600078) (lf 14430134419) (lf 14430134419)) (lf 3227913)) (node (node (lf 12013723795) (lf 1026915279752134700) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319140) (lf 8456700016) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690034775) (lf 7305631311597431685142) (lf 53332690034775) (lf 53332690034775)) (lf 3342663)) (node (node (lf 120957017686156) (lf 837768493180338228) (lf 120957017686156) (lf 120957017686156)) (node (lf 1564849) (lf 1022425977399590938) (lf 1564849) (lf 1564849)) (node (lf 66528037642281) (lf 7305766425083811184672) (lf 66528037642281) (lf 66528037642281)) (lf 3219847)) (node (node (lf 127005338427555) (lf 119855223881782) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107521035) (lf 124808529051708) (lf 6107521035) (lf 6107521035)) (node (lf 974947) (lf 7674701319752812838968) (lf 974947) (lf 974947)) (lf 8926396470))))) (node (node (node (node (node (lf 548869) (lf 918836587625283642) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 8456503350) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663171) (lf 127558583386172) (lf 1663171) (lf 1663171)) (node (lf 679987) (lf 882809985133166652) (lf 679987) (lf 679987))) (node (node (lf 1646761) (lf 125353386180708) (lf 1646761) (lf 1646761)) (node (lf 91277957880799342247591950) (lf 8486529206778466173004) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5570600981) (lf 990874390923231246) (lf 5570600981) (lf 5570600981)) (lf 3244301)) (node (node (lf 12147925139) (lf 1026915281094344748) (lf 12147925139) (lf 12147925139)) (node (lf 34638441930803) (lf 1022401787203895308) (lf 34638441930803) (lf 34638441930803)) (node (lf 8523620447) (lf 7969732112650693017622) (lf 8523620447) (lf 8523620447)) (lf 3244369)) (node (node (lf 2214780943) (lf 7896125296833490157620) (lf 2214780943) (lf 2214780943)) (node (lf 1450145) (lf 1044959918455324698) (lf 1450145) (lf 1450145)) (node (lf 128108541542568) (lf 8560145022098342395936) (lf 128108541542568) (lf 128108541542568)) (lf 3441023))) (node (node (node (lf 1597575) (lf 112159246647372) (lf 1597575) (lf 1597575)) (node (lf 11879653541) (lf 918836586081779770) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323589) (lf 1022439175163199568) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023543) (lf 8560226103384309628990) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017446539126980612) (lf 8926511216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 117655261151318) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653084887) (lf 7674638246268285353998) (lf 135804653084887) (lf 135804653084887)) (lf 3277089)) (node (node (lf 5972893719) (lf 837765192095285294) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289750265880) (lf 1022399588314824718) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1859683) (lf 7969930271034297679894) (lf 1859683) (lf 1859683)) (lf 3473755)) (node (node (lf 10551960982613844508686) (lf 981883682867068980) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1026932878448541828) (lf 1022439171941974048) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 614443) (lf 7231952429390097743908) (lf 614443) (lf 614443)) (lf 1026915282100977708))) (node (node (node (lf 1105927) (lf 119855827910746) (lf 1105927) (lf 1105927)) (node (lf 11745452195) (lf 1026922976333529146) (lf 11745452195) (lf 11745452195)) (node (lf 14966907023) (lf 6789140486433576091660) (lf 14966907023) (lf 14966907023)) (lf 1693419988264484920)) (node (node (lf 2214731791) (lf 810742498443296812) (lf 2214731791) (lf 2214731791)) (node (lf 3557187619) (lf 1026940569324912730) (lf 3557187619) (lf 3557187619)) (node (lf 8120901705) (lf 720657308266528788) (lf 8120901705) (lf 8120901705)) (lf 3244337)) (node (node (lf 1269787) (lf 918829987938271278) (lf 1269787) (lf 1269787)) (node (lf 104466155454634) (lf 1022408384810631188) (lf 104466155454634) (lf 104466155454634)) (node (lf 9003074085041039229124) (lf 8191327230915257237530) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457383)) (node (node (lf 8338730055520019054755) (lf 918836583665713206) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503909063) (lf 972868785621631014) (lf 15503909063) (lf 15503909063)) (node (lf 7584194605) (lf 1044956070835716132) (lf 7584194605) (lf 7584194605)) (lf 95666438078510))) (node (node (node (lf 598041) (lf 126450683084807) (lf 598041) (lf 598041)) (node (lf 97318390243469) (lf 963882476886474828) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 7969849200743446724620) (lf 14027432081) (lf 14027432081)) (lf 3227907)) (node (node (lf 14027202705) (lf 918828890037256236) (lf 14027202705) (lf 14027202705)) (node (lf 33538661720085) (lf 8053981280) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610245001371) (lf 5903651740395191353366) (lf 122610245001371) (lf 122610245001371)) (lf 3522875)) (node (node (lf 14832328853) (lf 1035923580263383086) (lf 14832328853) (lf 14832328853)) (node (lf 8523341883) (lf 1022435872735952918) (lf 8523341883) (lf 8523341883)) (node (lf 8781695141208057757862) (lf 8560081971703559094304) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473779)) (node (node (lf 56628003282983) (lf 117654187327542) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638012103) (lf 1022424879901212728) (lf 15638012103) (lf 15638012103)) (node (lf 8523735087) (lf 882802288551755824) (lf 8523735087) (lf 8523735087)) (lf 98964972961844)))) (node (node (node (node (lf 548871) (lf 1026922978548154426) (lf 548871) (lf 548871)) (node (lf 3825541159) (lf 125352782102582) (lf 3825541159) (lf 3825541159)) (node (lf 14698504331) (lf 972881979761164350) (lf 14698504331) (lf 14698504331)) (node (lf 2007251) (lf 120959432949820) (lf 2007251) (lf 2007251))) (node (node (lf 2885787659) (lf 125353386295396) (lf 2885787659) (lf 2885787659)) (node (lf 97318524510351) (lf 1035940071998275660) (lf 97318524510351) (lf 97318524510351)) (node (lf 1531272257321074708) (lf 990876589946519566) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 3178773)) (node (node (lf 5838675991) (lf 1035922480751755308) (lf 5838675991) (lf 5838675991)) (node (lf 34638441930775) (lf 1022413881831981068) (lf 34638441930775) (lf 34638441930775)) (node (lf 8523604055) (lf 990888685111476246) (lf 8523604055) (lf 8523604055)) (lf 3424597)) (node (node (lf 6375612431) (lf 8486421107193269551156) (lf 6375612431) (lf 6375612431)) (node (lf 13624713411) (lf 1022413883174158368) (lf 13624713411) (lf 13624713411)) (node (lf 128108407095464) (lf 8191327234213792120864) (lf 128108407095464) (lf 128108407095464)) (lf 126452897726469))) (node (node (node (lf 1335443) (lf 981902375571374166) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 963872581281824826) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132676) (lf 1044959922616074328) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147447) (lf 999920076306759742) (lf 8121147447) (lf 8121147447))) (node (node (lf 13758505101) (lf 9060728952) (lf 13758505101) (lf 13758505101)) (node (lf 91882494582086001678942224) (lf 1026938370838528086) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804653068439) (lf 7969822180245194080270) (lf 135804653068439) (lf 135804653068439)) (lf 3227941)) (node (node (lf 3825475609) (lf 95663954509870) (lf 3825475609) (lf 3825475609)) (node (lf 101716906541208) (lf 1022408384407977998) (lf 101716906541208) (lf 101716906541208)) (node (lf 811043) (lf 8560262110191096102934) (lf 811043) (lf 811043)) (lf 3375457)) (node (node (lf 1319065) (lf 98964100350004) (lf 1319065) (lf 1319065)) (node (lf 56630687883331) (lf 1022418281489170468) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941707) (lf 882795691481989156) (lf 1941707) (lf 1941707)) (lf 94565516541959))) (node (node (node (lf 581639) (lf 119854284357637) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 102263037886522) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1071971074081079438) (lf 7969732107153134878732) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 1040507)) (node (node (lf 3288473613) (lf 981879282806997036) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 1035947769116541018) (lf 12550840499) (lf 12550840499)) (node (lf 14564376728) (lf 7231862348601457147924) (lf 14564376728) (lf 14564376728)) (lf 3522869)) (node (node (lf 50031738707987) (lf 963865985822670894) (lf 50031738707987) (lf 50031738707987)) (node (lf 855786745484361882) (lf 1022421578950361108) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9003074083391570215076) (lf 738678303845810208) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457387)) (node (node (lf 88255274414891845003001860) (lf 102262098051126) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416071) (lf 855780692867924016) (lf 5436416071) (lf 5436416071)) (node (lf 1941733) (lf 7674674288259443916838) (lf 1941733) (lf 1941733)) (lf 918833288956182580))) (node (node (node (lf 1253511) (lf 8053850117) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 963882478899740748) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 745555) (lf 990900779068473356) (lf 745555) (lf 745555)) (lf 3416479)) (node (node (lf 1812111379) (lf 963864886311043116) (lf 1812111379) (lf 1812111379)) (node (lf 11363464594523139899412) (lf 1035953267077333092) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 990912328639266970) (lf 990876590483390486) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309885)) (node (node (lf 14832377997) (lf 981883680853508148) (lf 14832377997) (lf 14832377997)) (node (lf 8523341871) (lf 1022407285701640218) (lf 8523341871) (lf 8523341871)) (node (lf 62129454243941) (lf 7969822190140798730272) (lf 62129454243941) (lf 62129454243941)) (lf 3375481)) (node (node (lf 56628540137507) (lf 117655797940278) (lf 56628540137507) (lf 56628540137507)) (node (lf 14564335817) (lf 120958627897400) (lf 14564335817) (lf 14564335817)) (node (lf 62129856913489) (lf 990906279042613296) (lf 62129856913489) (lf 62129856913489)) (lf 6442893317)))) (node (node (node (node (lf 548883) (lf 963882479503720524) (lf 548883) (lf 548883)) (node (lf 7046766629) (lf 8053981238) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386436) (lf 1022425980218163268) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023603) (lf 999913472794427452) (lf 2023603) (lf 2023603))) (node (node (lf 10403045515) (lf 126451891093509) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904807) (lf 112158642667596) (lf 105015105904807) (lf 105015105904807)) (node (lf 52232775721031) (lf 7674566188674247294990) (lf 52232775721031) (lf 52232775721031)) (lf 3293461)) (node (node (lf 83573018345606) (lf 810743594062610478) (lf 83573018345606) (lf 83573018345606)) (node (lf 93696104730989123407855638) (lf 1022424876948422668) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332690018337) (lf 990893083158052886) (lf 53332690018337) (lf 53332690018337)) (lf 3359063)) (node (node (lf 6375563287) (lf 8043744285419708792884) (lf 6375563287) (lf 6375563287)) (node (lf 8338874188302428700867) (lf 124805307662368) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 892971) (lf 6789194542823244169252) (lf 892971) (lf 892971)) (lf 810742494416699399))) (node (node (node (lf 106501) (lf 1035945571099918422) (lf 106501) (lf 106501)) (node (lf 3959791659) (lf 963872582892437562) (lf 3959791659) (lf 3959791659)) (node (lf 14027415695) (lf 5903597691702104670220) (lf 14027415695) (lf 14027415695)) (node (lf 7986798679) (lf 8191327255104513048646) (lf 7986798679) (lf 7986798679))) (node (node (lf 3154255887) (lf 783720901618548780) (lf 3154255887) (lf 3154255887)) (node (lf 11879702697) (lf 117656200806486) (lf 11879702697) (lf 11879702697)) (node (lf 9076798001593970114710) (lf 990906276760911886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227943)) (node (node (lf 10805780631) (lf 95665967775790) (lf 10805780631) (lf 10805780631)) (node (lf 32439015923739) (lf 1022425976594284558) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859747) (lf 7010483408616565243930) (lf 1859747) (lf 1859747)) (lf 3375461)) (node (node (lf 2885984291) (lf 1026919679140855860) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504451858438) (lf 1022435873675477028) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1958059) (lf 7969849213937586257956) (lf 1958059) (lf 1958059)) (lf 810743599364210734))) (node (node (node (lf 1630343) (lf 119854821228549) (lf 1630343) (lf 1630343)) (node (lf 33538393350181) (lf 1026922978078392378) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712209) (lf 7969786150348663422988) (lf 1712209) (lf 1712209)) (lf 1941725)) (node (node (lf 5436219409) (lf 7527109346167288709164) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 119855224127578) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 7231952420594004721684) (lf 1794139) (lf 1794139)) (lf 3211577)) (node (node (lf 12550627467) (lf 1026916379263762478) (lf 12550627467) (lf 12550627467)) (node (lf 173726931304492) (lf 1044959918052671508) (lf 173726931304492) (lf 173726931304492)) (node (lf 108203214782563847118798886) (lf 7010510433512864399392) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408241)) (node (node (lf 125906229502117) (lf 981896874993221686) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286981) (lf 1022435874480783408) (lf 5973286981) (lf 5973286981)) (node (lf 1941677) (lf 7969849215037097885734) (lf 1941677) (lf 1941677)) (lf 98964972765236))) (node (node (node (lf 1253509) (lf 8456503301) (lf 1253509) (lf 1253509)) (node (lf 1433647) (lf 981896876469731404) (lf 1433647) (lf 1433647)) (node (lf 5839151171) (lf 1044956069225103372) (lf 5839151171) (lf 5839151171)) (lf 3383707)) (node (node (lf 10403094675) (lf 981879284283686956) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 126451891175526) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810651) (lf 6493974572352735019030) (lf 1810651) (lf 1810651)) (lf 3211591)) (node (node (lf 120957017735316) (lf 98964100005940) (lf 120957017735316) (lf 120957017735316)) (node (lf 12819308705) (lf 124804905009178) (lf 12819308705) (lf 12819308705)) (node (lf 62129454227497) (lf 120957016965152) (lf 62129454227497) (lf 62129454227497)) (lf 3473785)) (node (node (lf 88859811120682653817520134) (lf 1035947767908483126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107537483) (lf 124807320944700) (lf 6107537483) (lf 6107537483)) (node (lf 13577312605488510795824) (lf 936849882932019256) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 125353251864630)))) (node (node (node (node (lf 1335429) (lf 1026932874152804428) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 8043699252721969889338) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531337228) (lf 1022439174357893188) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1108019663920054450) (lf 7674728344649111994430) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7453250302387237781643) (lf 8053981189) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 981902374027870294) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151126) (lf 6789140487533087719438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326231)) (node (node (lf 1253401) (lf 8412526041208705155118) (lf 1253401) (lf 1253401)) (node (lf 66524279136309) (lf 124809334849548) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585320401457315872) (lf 7969849206241004863510) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3490135)) (node (node (lf 4228046863) (lf 963869284760207412) (lf 4228046863) (lf 4228046863)) (node (lf 125907840311491) (lf 1022431475360464928) (lf 125907840311491) (lf 125907840311491)) (node (lf 909355) (lf 8191147092427720228900) (lf 909355) (lf 909355)) (lf 963864884028997637))) (node (node (node (lf 1155205) (lf 117656804900950) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 8486484160886587736122) (lf 11745468587) (lf 11745468587)) (node (lf 16040845521) (lf 6051252709085342334988) (lf 16040845521) (lf 16040845521)) (node (lf 16577773782) (lf 999920078051590232) (lf 16577773782) (lf 16577773782))) (node (node (lf 11745222795) (lf 7896017206044386557996) (lf 11745222795) (lf 11745222795)) (node (lf 797232803100295312) (lf 119854284406874) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 66526963769431) (lf 5903633724897170210836) (lf 66526963769431) (lf 66526963769431)) (lf 3408175)) (node (node (lf 14563877013) (lf 837765195719196718) (lf 14563877013) (lf 14563877013)) (node (lf 94905178115550791936065562) (lf 1044959917650018318) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 13134568226422340206628) (lf 6789140494130157486106) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3506533)) (node (node (lf 12013838499) (lf 1035926878798266420) (lf 12013838499) (lf 12013838499)) (node (lf 15503794375) (lf 1022418281623388198) (lf 15503794375) (lf 15503794375)) (node (lf 1071986468854513834) (lf 7969930278730879074340) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 95666572099630))) (node (node (node (lf 204817) (lf 119855828156506) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651620) (lf 102262635364410) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396644407632368042000) (lf 882782497342455820) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 14093884496544902398014)) (node (node (lf 14026940559) (lf 837764097147093036) (lf 14026940559) (lf 14026940559)) (node (lf 31339638579221) (lf 125352782102624) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765696389844702937114) (lf 1044916484390223892) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3359035)) (node (node (lf 10805797013) (lf 95665968119854) (lf 10805797013) (lf 10805797013)) (node (lf 4228341815) (lf 1022413882503069718) (lf 4228341815) (lf 4228341815)) (node (lf 135805324288167) (lf 7674638256163890004000) (lf 135805324288167) (lf 135805324288167)) (lf 3506545)) (node (node (lf 8412526040113556504708) (lf 112157702848566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047159881) (lf 1044959919931719728) (lf 7047159881) (lf 7047159881)) (node (lf 8523751535) (lf 828759092486406192) (lf 8523751535) (lf 8523751535)) (lf 1035926877187244037))) (node (node (node (lf 1384593) (lf 1035953265466703877) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 1035940071327137868) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569923) (lf 6493929531958414721038) (lf 14698569923) (lf 14698569923)) (lf 3260681)) (node (node (lf 14161207443) (lf 94565516967980) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319124) (lf 124807724097604) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825498701915) (lf 7674566193072293806102) (lf 69825498701915) (lf 69825498701915)) (lf 3375437)) (node (node (lf 2214813719) (lf 8412553066105004310580) (lf 2214813719) (lf 2214813719)) (node (lf 1564833) (lf 1022431474957811738) (lf 1564833) (lf 1564833)) (node (lf 108807751456828358694338600) (lf 7674701306558673305632) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3416479)) (node (node (lf 783718705347707014) (lf 125351037239350) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1679563) (lf 118753900298300) (lf 1679563) (lf 1679563)) (node (lf 974931) (lf 990899682509619256) (lf 974931) (lf 974931)) (lf 8926462006))))) (node (node (node (node (node (lf 90119) (lf 963872580610506757) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 1035953265466703926) (lf 1384489) (lf 1384489)) (node (lf 1794251) (lf 1022424880303865918) (lf 1794251) (lf 1794251)) (node (lf 13651140118577370775602) (lf 936853181466918972) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 7379454317793767374980) (lf 125353252028516) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 1026932872743518284) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5973254165) (lf 8191029986742780477454) (lf 5973254165) (lf 5973254165)) (lf 3260685)) (node (node (lf 12147957909) (lf 1026915281496997932) (lf 12147957909) (lf 12147957909)) (node (lf 31339772796967) (lf 1022405085738827788) (lf 31339772796967) (lf 31339772796967)) (node (lf 69825364451415) (lf 7305658333195195957270) (lf 69825364451415) (lf 69825364451415)) (lf 3260753)) (node (node (lf 4228128791) (lf 8043699249423435006004) (lf 4228128791) (lf 4228128791)) (node (lf 104465954111648) (lf 1022407286104293408) (lf 104465954111648) (lf 104465954111648)) (node (lf 1049465172316979368) (lf 990899680899006496) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473791))) (node (node (node (lf 1204363) (lf 112159112495180) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 918836586618650682) (lf 12416524453) (lf 12416524453)) (node (lf 114912724033677) (lf 1044959922079203408) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523817079) (lf 990910678028714046) (lf 8523817079) (lf 8523817079))) (node (node (lf 9887797121270329483268) (lf 9060728944) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450033) (lf 117655798022230) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 990888684574605326) (lf 122610110881943) (lf 122610110881943)) (lf 3391779)) (node (node (lf 2214797333) (lf 918829986595913774) (lf 2214797333) (lf 2214797333)) (node (lf 11511308765289616048152) (lf 1022401787338113038) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 827491) (lf 990906277297782806) (lf 827491) (lf 827491)) (lf 3490139)) (node (node (lf 1318945) (lf 981883683269722164) (lf 1318945) (lf 1318945)) (node (lf 1026932878649892996) (lf 1044959918857977888) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 109412288176133264657432618) (lf 7674674287159932289060) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 1035922479140667397))) (node (node (node (lf 122887) (lf 1026940570734198874) (lf 122887) (lf 122887)) (node (lf 12550791339) (lf 1035930175722487866) (lf 12550791339) (lf 12550791339)) (node (lf 16040845455) (lf 738667308729532428) (lf 16040845455) (lf 16040845455)) (lf 1693419988264353848)) (node (node (lf 3288473615) (lf 810742498980167724) (lf 3288473615) (lf 3288473615)) (node (lf 3557187603) (lf 1026940569861783642) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769369) (lf 7010483405318030360596) (lf 66526963769369) (lf 66526963769369)) (lf 3260721)) (node (node (lf 3959644179) (lf 918829989548884014) (lf 3959644179) (lf 3959644179)) (node (lf 104466155454618) (lf 1022413882368851988) (lf 104466155454618) (lf 104466155454618)) (node (lf 9003074085041039229092) (lf 999920073890840602) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309929)) (node (node (lf 1351717) (lf 981886979388424246) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 1044959919260631078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693645) (lf 6789194543922755797030) (lf 7315693645) (lf 7315693645)) (lf 95666438127662))) (node (node (node (lf 598057) (lf 126452897726560) (lf 598057) (lf 598057)) (node (lf 130304007577741) (lf 8412679180088710447180) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912656949392) (lf 7674728317161321299980) (lf 114912656949392) (lf 114912656949392)) (lf 3260675)) (node (node (lf 7674638256168252850316) (lf 918828890439909420) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363464596172608782372) (lf 8456634464) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 999920078253867210) (lf 6789095455934860443670) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195197)) (node (node (lf 14832328845) (lf 95665565597742) (lf 14832328845) (lf 14832328845)) (node (lf 4228309039) (lf 124809334931478) (lf 4228309039) (lf 4228309039)) (node (lf 9076843046387410583718) (lf 828750296393383968) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506547)) (node (node (lf 56628540153895) (lf 1026938369496236086) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 1022431476971077688) (lf 14027399365) (lf 14027399365)) (node (lf 1958119) (lf 1044931877553012784) (lf 1958119) (lf 1958119)) (lf 98964099989511)))) (node (node (node (node (lf 155659) (lf 102263507779642) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 126451354222646) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 1022435875420307518) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 1044942872669356092) (lf 2007219) (lf 2007219))) (node (node (lf 9597722763) (lf 126451354222597) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 1035940072535146572) (lf 97318524477583) (lf 97318524477583)) (node (lf 186922480205844) (lf 8191048001141289992206) (lf 186922480205844) (lf 186922480205844)) (lf 3195157)) (node (node (lf 5838659603) (lf 94566053969964) (lf 5838659603) (lf 5838659603)) (node (lf 31339772698647) (lf 1022418279878557708) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967070935) (lf 8191147084731138834454) (lf 14967070935) (lf 14967070935)) (lf 3473749)) (node (node (lf 6375858209) (lf 918833287546896436) (lf 6375858209) (lf 6375858209)) (node (lf 14161584323) (lf 828750299010629664) (lf 14161584323) (lf 14161584323)) (node (lf 909421) (lf 8560262115688654241824) (lf 909421) (lf 909421)) (lf 9060728837))) (node (node (node (lf 1597587) (lf 117656804655190) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 8412679170193105797178) (lf 15637881001) (lf 15637881001)) (node (lf 8707800064226900869260) (lf 122060555444318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523800679) (lf 8191327254005001420868) (lf 8523800679) (lf 8523800679))) (node (node (lf 13758734477) (lf 783720896786710572) (lf 13758734477) (lf 13758734477)) (node (lf 11216124826914795094032) (lf 1026938371241181270) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061571270) (lf 990893082621181966) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260709)) (node (node (lf 5972959257) (lf 1026916379263418414) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 1022413881966198798) (lf 1531963) (lf 1531963)) (node (lf 1876195) (lf 999920073622405142) (lf 1876195) (lf 1876195)) (lf 3440993)) (node (node (lf 1319057) (lf 98964503003188) (lf 1319057) (lf 1319057)) (node (lf 12027664485213765386246) (lf 124805576097828) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1941675) (lf 936838887815741476) (lf 1941675) (lf 1941675)) (lf 94566926450732))) (node (node (node (lf 1171591) (lf 119855693824090) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 8486529196882861523002) (lf 1417261) (lf 1417261)) (node (lf 1071978771065159822) (lf 8191093036038052151308) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1007707)) (node (node (lf 5435957261) (lf 1026915279751790636) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 1035947769519194202) (lf 12148170915) (lf 12148170915)) (node (lf 119311374549144) (lf 7674584206371291693076) (lf 119311374549144) (lf 119311374549144)) (lf 3359031)) (node (node (lf 50031738707979) (lf 981880382721572910) (lf 50031738707979) (lf 50031738707979)) (node (lf 33539064504365) (lf 1022424877485293588) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 7010501426313609642016) (lf 1892455) (lf 1892455)) (lf 3506539)) (node (node (lf 99517413499043) (lf 102262634922038) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286983) (lf 1022424879364341808) (lf 5973286983) (lf 5973286983)) (node (lf 15906676941) (lf 8560118003799113007142) (lf 15906676941) (lf 15906676941)) (lf 918833289090400308))) (node (node (node (lf 1384583) (lf 8926462048) (lf 1384583) (lf 1384583)) (node (lf 1062946280693907596) (lf 981896875395989580) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 680003) (lf 990910674673270796) (lf 680003) (lf 680003)) (lf 3449251)) (node (node (lf 3422724115) (lf 963864886713696300) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740197) (lf 125352379547748) (lf 101716973740197) (lf 101716973740197)) (node (lf 999919527894007962) (lf 8191048005539336503318) (lf 999919527894007962) (lf 999919527894007962)) (lf 3350935)) (node (node (lf 14832279693) (lf 98962489393204) (lf 14832279693) (lf 14832279693)) (node (lf 12819325103) (lf 1022408385213284378) (lf 12819325103) (lf 12819325103)) (node (lf 66527500755045) (lf 8191183119025716002848) (lf 66527500755045) (lf 66527500755045)) (lf 3408249)) (node (node (lf 56628540203047) (lf 117656200593462) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077641) (lf 120958628094008) (lf 15638077641) (lf 15638077641)) (node (lf 62129454063665) (lf 990910677089189936) (lf 62129454063665) (lf 62129454063665)) (lf 8926265398)))) (node (node (node (node (lf 548899) (lf 981896878013235276) (lf 548899) (lf 548899)) (node (lf 3825606697) (lf 8456634422) (lf 3825606697) (lf 3825606697)) (node (lf 12248998395249496195084) (lf 1022431477776384068) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1859795) (lf 120960775290940) (lf 1859795) (lf 1859795))) (node (node (lf 11476787339) (lf 126452763656294) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 112158642733132) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106488855) (lf 7969714093854136991758) (lf 48934106488855) (lf 48934106488855)) (lf 3162391)) (node (node (lf 963853893275631750) (lf 6862999539014284247086) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730988573316399126) (lf 1022425976460066828) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332689952801) (lf 8191183113528157863958) (lf 53332689952801) (lf 53332689952801)) (lf 3408215)) (node (node (lf 4228079631) (lf 963869282746941492) (lf 4228079631) (lf 4228079631)) (node (lf 1613893) (lf 1022421579755667488) (lf 1613893) (lf 1613893)) (node (lf 909411) (lf 792723698397610020) (lf 909411) (lf 909411)) (lf 94566925910060))) (node (node (node (lf 172037) (lf 117656804786262) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 963872583295090746) (lf 3959808043) (lf 3959808043)) (node (lf 14966988999) (lf 6493893502061884063756) (lf 14966988999) (lf 14966988999)) (node (lf 7986798647) (lf 990910679236673616) (lf 7986798647) (lf 7986798647))) (node (node (lf 3154239499) (lf 810742494550982700) (lf 3154239499) (lf 3154239499)) (node (lf 11879702673) (lf 117656200872022) (lf 11879702673) (lf 11879702673)) (node (lf 1777753) (lf 8191327224318187470862) (lf 1777753) (lf 1777753)) (lf 3309863)) (node (node (lf 12416393367) (lf 8043618181331607306286) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665770) (lf 1022431474152505358) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876069) (lf 7674566195271317061658) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 87650737709102135901454371) (lf 1026919679543509044) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12027736550504384708614) (lf 1022439172210409508) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1859787) (lf 990896382632509476) (lf 1859787) (lf 1859787)) (lf 95666437537838))) (node (node (node (lf 57349) (lf 119854821228551) (lf 57349) (lf 57349)) (node (lf 26941055082509) (lf 1035930176393625658) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 8191147079233580695564) (lf 62128917192781) (lf 62128917192781)) (lf 16376496348)) (node (node (lf 9731956877) (lf 8412553061706957799468) (lf 9731956877) (lf 9731956877)) (node (lf 837768498751226002) (lf 1035953265466703968) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232909840411) (lf 7674674278363839266836) (lf 52232909840411) (lf 52232909840411)) (lf 3227961)) (node (node (lf 14698111115) (lf 1035923578652721198) (lf 14698111115) (lf 14698111115)) (node (lf 173726931255340) (lf 1022401787874983958) (lf 173726931255340) (lf 173726931255340)) (node (lf 108203214782563297027211302) (lf 792721499374354464) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3441009)) (node (node (lf 6641602578041397330052) (lf 112156629106742) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028805) (lf 124809335144496) (lf 7047028805) (lf 7047028805)) (node (lf 15906480301) (lf 990896382766727206) (lf 15906480301) (lf 15906480301)) (lf 98962489376775))) (node (node (node (lf 1384581) (lf 8926511200) (lf 1384581) (lf 1384581)) (node (lf 34637904994347) (lf 981896877006602316) (lf 34637904994347) (lf 34637904994347)) (node (lf 14698602707) (lf 5682272792713718054926) (lf 14698602707) (lf 14698602707)) (lf 3178761)) (node (node (lf 14161191059) (lf 981879284820557868) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 126452293828710) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810637) (lf 6789122477532624715798) (lf 1810637) (lf 1810637)) (lf 3260743)) (node (node (lf 120957017735308) (lf 98964502659124) (lf 120957017735308) (lf 120957017735308)) (node (lf 1564857) (lf 1022421579353014298) (lf 1564857) (lf 1564857)) (node (lf 66527500738633) (lf 999887084515196960) (lf 66527500738633) (lf 66527500738633)) (lf 3506553)) (node (node (lf 96218610196643) (lf 119854284357686) (lf 96218610196643) (lf 96218610196643)) (node (lf 5167996939) (lf 124807723647036) (lf 5167996939) (lf 5167996939)) (node (lf 13577312605488242360368) (lf 972878680487854136) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 126450682740741)))) (node (node (node (node (lf 1138823) (lf 1026932874287022156) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 918836585008037946) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 1044959921273897028) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 7969876249829001691198) (lf 2007269) (lf 2007269))) (node (node (lf 1155085) (lf 8926462064) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 981902374564741206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038389123694614) (lf 7969732108252646506510) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3490079)) (node (node (lf 1677910037) (lf 810743597954924590) (lf 1677910037) (lf 1677910037)) (node (lf 66524279136297) (lf 1022439170599796748) (lf 66524279136297) (lf 66524279136297)) (node (lf 1585320401457250336) (lf 990896381692985366) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359067)) (node (node (lf 6375530511) (lf 981883681256456244) (lf 6375530511) (lf 6375530511)) (node (lf 918844288368394372) (lf 972865487086747680) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811083) (lf 8560081973902582349860) (lf 811083) (lf 811083)) (lf 981879285692973100))) (node (node (node (lf 1220741) (lf 119853210615813) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 981886980865081402) (lf 11611234467) (lf 11611234467)) (node (lf 14966988943) (lf 6493974566855176880140) (lf 14966988943) (lf 14966988943)) (node (lf 66528440295481) (lf 1044956074325377112) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 783705509597364358) (lf 810742497369554988) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466419) (lf 119854821277786) (lf 1466419) (lf 1466419)) (node (lf 6510288969) (lf 6789077440436839301140) (lf 6510288969) (lf 6510288969)) (lf 3440943)) (node (node (lf 12416458905) (lf 837765196256067630) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 1022399588717477908) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 13134550210374361710628) (lf 8191183115727181119514) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3359079)) (node (node (lf 11476983971) (lf 98964100481076) (lf 11476983971) (lf 11476983971)) (node (lf 14430036163) (lf 124805710315558) (lf 14430036163) (lf 14430036163)) (node (lf 1941613) (lf 990910676283883556) (lf 1941613) (lf 1941613)) (lf 1026916381478387758))) (node (node (node (lf 335889) (lf 125351037239303) (lf 335889) (lf 335889)) (node (lf 90673421184014633310388236) (lf 102263038017594) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12396716465226405969936) (lf 936825693676208140) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 14093884496544365527102)) (node (node (lf 11879456909) (lf 918828888426643500) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286629) (lf 126451354222688) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765696388194831515674) (lf 7969849205141493235732) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3391803)) (node (node (lf 10805797005) (lf 1026916380605972526) (lf 10805797005) (lf 10805797005)) (node (lf 69823216705591) (lf 1022424877619511318) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608413863) (lf 7969786161343779700768) (lf 128108608413863) (lf 128108608413863)) (lf 3359091)) (node (node (lf 8412526040113757855876) (lf 112158239719478) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512069) (lf 124806918275128) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 7231952435987167510576) (lf 7584210991) (lf 7584210991)) (lf 98964972896308))) (node (node (node (lf 1646737) (lf 1035953267547095140) (lf 1646737) (lf 1646737)) (node (lf 25841409253391) (lf 112157703012428) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698569875) (lf 7010438366023221690382) (lf 14698569875) (lf 14698569875)) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 94566053838892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 1022395190134030348) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510338139) (lf 7969714098252183502870) (lf 6510338139) (lf 6510338139)) (lf 3440973)) (node (node (lf 2214813711) (lf 837768494254080052) (lf 2214813711) (lf 2214813711)) (node (lf 12416589985) (lf 1022435873004388378) (lf 12416589985) (lf 12416589985)) (node (lf 108807751488355205487591464) (lf 7969849211738563002400) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359103)) (node (node (lf 8486285992611741450374) (lf 126450683084854) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980291) (lf 124809065988156) (lf 13758980291) (lf 13758980291)) (node (lf 974899) (lf 8191327247407931654200) (lf 974899) (lf 974899)) (lf 8053506055))))) (node (node (node (node (node (lf 155655) (lf 102261024309253) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 125351842578486) (lf 2751782949) (lf 2751782949)) (node (lf 1663115) (lf 891817186468347966) (lf 1663115) (lf 1663115)) (node (lf 2023669) (lf 972881979022753852) (lf 2023669) (lf 2023669))) (node (node (lf 1006739467) (lf 125353386246244) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 1026932873280389196) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 186922882973764) (lf 5903651735997144842254) (lf 186922882973764) (lf 186922882973764)) (lf 3293453)) (node (node (lf 810731505810817156) (lf 1035922479812231212) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772796951) (lf 1022407284762116108) (lf 31339772796951) (lf 31339772796951)) (node (lf 6376087639) (lf 7674593214670058078230) (lf 6376087639) (lf 6376087639)) (lf 3375445)) (node (node (lf 6375612439) (lf 918833286473154612) (lf 6375612439) (lf 6375612439)) (node (lf 4765294659) (lf 1022408385615937568) (lf 4765294659) (lf 4765294659)) (node (lf 1049465172316979368) (lf 990906277968871456) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3506559))) (node (node (node (lf 1335435) (lf 112159246712908) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 918836587021303866) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301325) (lf 120960775381080) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147495) (lf 8191327250706466537534) (lf 8121147495) (lf 8121147495))) (node (node (lf 11610988683) (lf 8456699909) (lf 11610988683) (lf 11610988683)) (node (lf 62125695688749) (lf 117656200675414) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441649815) (lf 8191147080333092323342) (lf 119311441649815) (lf 119311441649815)) (lf 3178789)) (node (node (lf 3825410069) (lf 963865983540707374) (lf 3825410069) (lf 3825410069)) (node (lf 12416622761) (lf 1022405085873045518) (lf 12416622761) (lf 12416622761)) (node (lf 843875) (lf 990910675344359446) (lf 843875) (lf 843875)) (lf 3539291)) (node (node (lf 6509830161) (lf 1026919677798645812) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 1022408385884373028) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 7969822192339821985828) (lf 1958125) (lf 1958125)) (lf 94565516541957))) (node (node (node (lf 188423) (lf 1026940570868416602) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 102262098362426) (lf 12550758563) (lf 12550758563)) (node (lf 1071978771065159878) (lf 7305649320498383061004) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 13872496543862660726840)) (node (node (lf 5435957263) (lf 810742499382820908) (lf 5435957263) (lf 5435957263)) (node (lf 3959873587) (lf 1026940570264436826) (lf 3959873587) (lf 3959873587)) (node (lf 14564376776) (lf 6493992585651732906004) (lf 14564376776) (lf 14564376776)) (lf 3309873)) (node (node (lf 3959644171) (lf 918829989951537198) (lf 3959644171) (lf 3959644171)) (node (lf 104466155389082) (lf 1022418280415428628) (lf 104466155389082) (lf 104466155389082)) (node (lf 8707908163813707907236) (lf 6493992592248802672672) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359083)) (node (node (lf 55528894341157) (lf 102261024309302) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 828759095103651888) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 990888686185218086) (lf 7315693613) (lf 7315693613)) (lf 95666572345390))) (node (node (node (lf 79791760605869320014184452) (lf 7516979207) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 792728653582860428) (lf 963882477960216652) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 990899679556829196) (lf 1728595) (lf 1728595)) (lf 3293443)) (node (node (lf 1204243) (lf 8043744281021662281772) (lf 1204243) (lf 1204243)) (node (lf 11363464596172608782356) (lf 8456700000) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 999920078253867162) (lf 7010456384819777716246) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244349)) (node (node (lf 10805747853) (lf 95665968250926) (lf 10805747853) (lf 10805747853)) (node (lf 69823216672815) (lf 1044959918186889238) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870067985174806694) (lf 7010591498306157215776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539315)) (node (node (lf 30239724199971) (lf 1035945568885194806) (lf 30239724199971) (lf 30239724199971)) (node (lf 14564270277) (lf 972878681226281016) (lf 14564270277) (lf 14564270277)) (node (lf 16040911023) (lf 7969849220534656024624) (lf 16040911023) (lf 16040911023)) (lf 98965107179572)))) (node (node (node (node (lf 286731) (lf 102263507845178) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 126451891093558) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921869) (lf 1022439173955239998) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 972891874627551292) (lf 2023651) (lf 2023651))) (node (node (lf 10403029131) (lf 126452763590758) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155279) (lf 1035940072937799756) (lf 105015240155279) (lf 105015240155279)) (node (lf 186922882859028) (lf 6493974567954688507918) (lf 186922882859028) (lf 186922882859028)) (lf 3227925)) (node (node (lf 5838921751) (lf 94566456623148) (lf 5838921751) (lf 5838921751)) (node (lf 34638307581975) (lf 124803965485068) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967062742) (lf 7674674279463350894614) (lf 14967062742) (lf 14967062742)) (lf 3490133)) (node (node (lf 1812127759) (lf 918833288083767348) (lf 1812127759) (lf 1812127759)) (node (lf 13624729795) (lf 1022418281220735008) (lf 13624729795) (lf 13624729795)) (node (lf 893027) (lf 999920074293493792) (lf 893027) (lf 893027)) (lf 783720902088310828))) (node (node (node (lf 1597603) (lf 1026938371845161046) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 8486466146488078221370) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 124809469722718) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523800663) (lf 999920076709412932) (lf 8523800663) (lf 8523800663))) (node (node (lf 7527046280383705464964) (lf 6862972516317008347180) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914660876304) (lf 1035945570093285462) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061571222) (lf 7969849201842958352398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3309861)) (node (node (lf 5973155865) (lf 95665028251694) (lf 5973155865) (lf 5973155865)) (node (lf 34638710399003) (lf 1022418280012775438) (lf 34638710399003) (lf 34638710399003)) (node (lf 1892579) (lf 1044956069896192022) (lf 1892579) (lf 1892579)) (lf 3490145)) (node (node (lf 1335331) (lf 8486529193584326639668) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 1022424878559035428) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1958115) (lf 972867685371576356) (lf 1958115) (lf 1958115)) (lf 94566926499884))) (node (node (node (lf 1237127) (lf 119854284357639) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 1026922977138868282) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071978771065127054) (lf 990883186882166796) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 1007675)) (node (node (lf 3288604689) (lf 94566053494828) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 119854821408858) (lf 12148170899) (lf 12148170899)) (node (lf 119311374549144) (lf 7969732111551181389844) (lf 119311374549144) (lf 119311374549144)) (lf 3408183)) (node (node (lf 12550627475) (lf 981880384332185646) (lf 12550627475) (lf 12550627475)) (node (lf 1423171021246464044) (lf 1022431474555158548) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 57731273252903) (lf 7969732118148251156512) (lf 57731273252903) (lf 57731273252903)) (lf 3285391)) (node (node (lf 125906229436579) (lf 102263037575222) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028807) (lf 1022431476434206768) (lf 7047028807) (lf 7047028807)) (node (lf 15906676909) (lf 972868784883204134) (lf 15906676909) (lf 15906676909)) (lf 963869282075574277))) (node (node (node (lf 1646727) (lf 8053850119) (lf 1646727) (lf 1646727)) (node (lf 1062944631225090188) (lf 8412697194487219961932) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 679955) (lf 8191327223218675843084) (lf 679955) (lf 679955)) (lf 3482023)) (node (node (lf 5570207763) (lf 981879283209945132) (lf 5570207763) (lf 5570207763)) (node (lf 101716973740181) (lf 125352782200932) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832853197) (lf 6051252714582900473878) (lf 14832853197) (lf 14832853197)) (lf 3547567)) (node (node (lf 87971266199692) (lf 1026919677798301748) (lf 87971266199692) (lf 87971266199692)) (node (lf 12819316910) (lf 1022413882771505178) (lf 12819316910) (lf 12819316910)) (node (lf 66528037642343) (lf 936836688792485920) (lf 66528037642343) (lf 66528037642343)) (lf 3424633)) (node (node (lf 88858040197222780681601030) (lf 119853210615862) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 1044959920468590648) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488510992464) (lf 999920075367235632) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 6442893319)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159112298572) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 8456699958) (lf 7046832169) (lf 7046832169)) (node (lf 12249124497688531386380) (lf 1022435875822960708) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859763) (lf 999917870841004092) (lf 1859763) (lf 1859763))) (node (node (lf 13624270987) (lf 126452293746693) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904783) (lf 981902372954128470) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232641372183) (lf 990879888481452046) (lf 52232641372183) (lf 52232641372183)) (lf 3211543)) (node (node (lf 117657945956486) (lf 7896017207143898185774) (lf 117657945956486) (lf 117657945956486)) (node (lf 1515577) (lf 1022431474018287628) (lf 1515577) (lf 1515577)) (node (lf 53332287299617) (lf 972859988790181910) (lf 53332287299617) (lf 53332287299617)) (lf 3424599)) (node (node (lf 6375563279) (lf 963869283820683316) (lf 6375563279) (lf 6375563279)) (node (lf 6778593349) (lf 1022424878290599968) (lf 6778593349) (lf 6778593349)) (node (lf 1007727) (lf 7010555471708161441828) (lf 1007727) (lf 1007727)) (lf 837764097616855084))) (node (node (node (lf 303109) (lf 117656670634070) (lf 303109) (lf 303109)) (node (lf 3959775267) (lf 981886979791339578) (lf 3959775267) (lf 3959775267)) (node (lf 16040730823) (lf 990873291277369356) (lf 16040730823) (lf 16040730823)) (node (lf 7986667575) (lf 999920077514719312) (lf 7986667575) (lf 7986667575))) (node (node (lf 9961448974183116652550) (lf 6862999537914772619308) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879686313) (lf 1026940568519573594) (lf 11879686313) (lf 11879686313)) (node (lf 6510288983) (lf 999920073085534222) (lf 6510288983) (lf 6510288983)) (lf 3457325)) (node (node (lf 14563877015) (lf 837765194645454894) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665754) (lf 1022435872199081998) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 57731139018789) (lf 990879889286758426) (lf 57731139018789) (lf 57731139018789)) (lf 3424613)) (node (node (lf 11208532131) (lf 1035926877858742324) (lf 11208532131) (lf 11208532131)) (node (lf 13490512067) (lf 1044959919126413348) (lf 13490512067) (lf 13490512067)) (node (lf 1859755) (lf 7674728330355460833316) (lf 1859755) (lf 1859755)) (lf 837765197128482862))) (node (node (node (lf 139271) (lf 119855828107354) (lf 139271) (lf 139271)) (node (lf 33538393350157) (lf 1035930176930496570) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192777) (lf 8560081960708442816524) (lf 62128917192777) (lf 62128917192777)) (lf 14093884496544902529118)) (node (node (lf 10805715087) (lf 837764096207568940) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 125351842578528) (lf 1482805) (lf 1482805)) (node (lf 12765696389844703002698) (lf 8560117993903508357140) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3277113)) (node (node (lf 14698373275) (lf 95665028595758) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 1022405086409916438) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 7010555469509138186272) (lf 131407277777095) (lf 131407277777095)) (lf 3457393)) (node (node (lf 8412490009117514285188) (lf 1026932871938015286) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973352521) (lf 999895880944042032) (lf 5973352521) (lf 5973352521)) (node (lf 1957999) (lf 990906278371524646) (lf 1957999) (lf 1957999)) (lf 1026919677798285317))) (node (node (node (lf 1646725) (lf 8456503303) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 981896877409255500) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134467) (lf 5903633721598635327502) (lf 14430134467) (lf 14430134467)) (lf 3211529)) (node (node (lf 10403111059) (lf 981879285223211052) (lf 10403111059) (lf 10403111059)) (node (lf 828761849185206420) (lf 126452293894246) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1826911) (lf 7010483406417541988374) (lf 1826911) (lf 1826911)) (lf 3293511)) (node (node (lf 120956615032972) (lf 7527109350565335220276) (lf 120956615032972) (lf 120956615032972)) (node (lf 12819243169) (lf 1022424877887946778) (lf 12819243169) (lf 12819243169)) (node (lf 66527500738601) (lf 7231979448788838760480) (lf 66527500738601) (lf 66527500738601)) (lf 3187075)) (node (node (lf 127004935774371) (lf 119854821228598) (lf 127004935774371) (lf 127004935774371)) (node (lf 6107521091) (lf 114355853721660) (lf 6107521091) (lf 6107521091)) (node (lf 13577312604388730732592) (lf 1044936275599523896) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 126452897726518)))) (node (node (node (node (lf 1204359) (lf 1035940071326973957) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 8412634134196832010298) (lf 12416524455) (lf 12416524455)) (node (lf 121509793849541) (lf 1044959921408114758) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007221) (lf 990899682912272446) (lf 2007221) (lf 2007221))) (node (node (lf 9887652990688889487364) (lf 8053981191) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715651726) (lf 981902374967394390) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122610110882003) (lf 990883187016384526) (lf 122610110882003) (lf 122610110882003)) (lf 3211553)) (node (node (lf 2214797335) (lf 810743598491795502) (lf 2214797335) (lf 2214797335)) (node (lf 66524279136281) (lf 1044959917515800588) (lf 66524279136281) (lf 66524279136281)) (node (lf 12986944728738332016672) (lf 8191210135125922136086) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3391835)) (node (node (lf 6375858199) (lf 8412697181293080428596) (lf 6375858199) (lf 6375858199)) (node (lf 8412634141899923931268) (lf 1022435873407041568) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811051) (lf 828752495416639524) (lf 811051) (lf 811051)) (lf 1026915279751708677))) (node (node (node (lf 1351813) (lf 119855693693018) (lf 1351813) (lf 1351813)) (node (lf 12550774955) (lf 981886981401952314) (lf 12550774955) (lf 12550774955)) (node (lf 16040730767) (lf 7010483400919983849484) (lf 16040730767) (lf 16040730767)) (node (lf 66527500640313) (lf 8560289168072744091736) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1187857) (lf 8412526040109193527340) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 119855223930970) (lf 3691421747) (lf 3691421747)) (node (lf 8120967257) (lf 6051252713483388846100) (lf 8120967257) (lf 8120967257)) (lf 3457327)) (node (node (lf 14563942553) (lf 837765196658720814) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276699) (lf 1022405086275698708) (lf 105015911276699) (lf 105015911276699)) (node (lf 13134568224772871192612) (lf 7674701303260138422298) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3408231)) (node (node (lf 12013854883) (lf 98964503134260) (lf 12013854883) (lf 12013854883)) (node (lf 15503777987) (lf 1022424878693253158) (lf 15503777987) (lf 15503777987)) (node (lf 7584194661) (lf 8191327236412815376420) (lf 7584194661) (lf 7584194661)) (lf 95666438012974))) (node (node (node (lf 598033) (lf 125353386082400) (lf 598033) (lf 598033)) (node (lf 90673421238057828838834188) (lf 102263038083130) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396716473473078722576) (lf 1044912086343712780) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 115457101795695841518534718)) (node (node (lf 14026940557) (lf 8412634126500250615852) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286613) (lf 126451891093600) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825607806998102042) (lf 8191327227616722354196) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3440955)) (node (node (lf 14832378011) (lf 1026916381008625710) (lf 14832378011) (lf 14832378011)) (node (lf 4228341807) (lf 1022431474689376278) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394310) (lf 990888685782564896) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391859)) (node (node (lf 1368103) (lf 112158642372662) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 855785090914435128) (lf 14027399367) (lf 14027399367)) (node (lf 8523735143) (lf 990893084902883376) (lf 8523735143) (lf 8523735143)) (lf 98963563118599))) (node (node (node (lf 1384601) (lf 1035953267681312868) (lf 1384601) (lf 1384601)) (node (lf 34637770711055) (lf 112158239883340) (lf 34637770711055) (lf 34637770711055)) (node (lf 5973368901) (lf 7305586271203111387150) (lf 5973368901) (lf 5973368901)) (lf 3326217)) (node (node (lf 1220629) (lf 94566456492076) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 1022398488668962828) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701911) (lf 990879889018322966) (lf 69825498701911) (lf 69825498701911)) (lf 3457357)) (node (node (lf 4228128795) (lf 837768494790950964) (lf 4228128795) (lf 4228128795)) (node (lf 1515697) (lf 124809334964250) (lf 1515697) (lf 1515697)) (node (lf 128108608659657) (lf 990896382364074016) (lf 128108608659657) (lf 128108608659657)) (lf 3383707)) (node (node (lf 1035920284480454790) (lf 7516979254) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698520779) (lf 14764761148) (lf 14698520779) (lf 14698520779)) (node (lf 811091) (lf 999920075904106552) (lf 811091) (lf 811091)) (lf 8926511158))))))
set_option maxRecDepth 524288 in
private def p24702 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b3e32b8e799cf21c7a761c5d304d1093e3c0866b0e92170c2d2877d0ce61d4439985f1049e14ea760c56b0aa51d0676787828dff3a144b9466d8a6214cc01842838eb21bfa0fbc741050626e429781f70cda08fc12288c51d863b04311862f0abe0f0c4cc4ec183be3b02761c91f054e176c0ef856906d61ae2336c52f0bb6192c0fb81df1daa3b0c1a182bd0c2625cc31883690cb21df43c186730cda1d4436885f1062a15a476b4ec38bb60a944b98369068625cc3188347028606fc30c8613057a14bc32581f703be1f9c32c87830f0e19b433886d10d3a0c5418881091d860c5c2af8385044206940fd829f0162043c0d1899909ee12ca76bcec30abd3b562de85c10b760fec4c74ec38786043c4cc4da18432084c6d047419d861d0272bce510ea11ae62e18ec50be21ae43bf87508e830a0c4dc8e570e813b462ea8e968e830d5c76987850cde1afc29781f70e82231411f8ecb8ba616ea3a0c3570bb61d0272bc3571da23b4a3a0c1df1d8a3b2a141c62d1cae0d5c76987830cda1d041414ed38bb6155632586588507395c1ab862d0a4e176c32581df0aa615542b583a7136619641418ed18f020fc4202866b13461c7c2848e54850707dc75b88c50b860d5c2ed864b0cb21df43c286730cde1d4435f82831d970db448f4e578c5a15342ed864b03be1f9c76582bd0c26186472b82d300fe020c4b9811306d23b4433687830cb13b4629386d10e820c542aa810f074e2664766c4d109613b2e31681df06863b062ed864b045e08fc12288c5123e0a9c1b58ec10cb13b26296861d0b961512141c1f703be3adc4628231054e17cc14184530162112a75bc52d0b9e3a5a0fbc1f70fce17942f4820283ef26f40df8eb703ea247c4b98ecb03ee26e431a821b04423acc4d985250bae077c7648ecd0aa61af4767c7710e813b2e1ab83591d953b3675b85d70b66169c0ef8ec51d362312762c231054e0a0275bcec51d6d3b2e763897e9d9315a42b58eb313653b1e2d983429cb339642d24ec584e61f9c2f282009d8718c44b94ec19d560a0275fc5a50e461d643a54ebd815a09ba75dc2c706693ae611a82c706793ade2f4891e9d6716bc2d38eb29d6b11d427246578c96195a759c61d0a893ac626b84171d5f1c743bf86fa9d5b1d6435f4eab8d7e1d643c24ea981e2041a753c32300ce1b5c33dc74f0cf50c0601f821b036e076217bc2f70c1a0c02752c2cb0685128e30986190959127e24f84a30c353a8e01e813901093a860db81d703aa188417d4e9f836e075a74ecd79079e360a74dc21d043609a2149c29306823a660de824a9d2f08fc2dd4e958bca3a4e1fd85ba9d23014410f80849d1f08541904cc382c2330a746c07d00f601a40ff802f07893a2e1f685888d531de43544e89843601440db81fe8de31ddc3784e87847e09bc0b283489d0b192c31883690cbd3a0e3b087710dbd3a062f484508db71dfc36d4e7f8c960b1c318833d141a196273ecaf30a3139ee3bf872a9cf319ac3c045838b0613b273bc5d304d9164e29285c70b2539d616582fe8a8714b42a14e6d868a0d1c3068e698b5a1952730c5d107fe195430584ea9c9b052419e4af39ca21caa198c33115e5068608781a09c9711d42868ae9880a1392564c4750a1a10142764a0d8f021b763bd86dc911f0b0419a433195ea39b41988a55141a26dc165861f159216b41a183491c9a223a564c6551c9613cc5644a0d95ea140c312864b1cc1223e0ab8ac88b27071c29f433195ea140c312864b06c6196c3c0866b0dba0cc42c9814306720cdc11982c1120e26dc2e9861f1cd219522c9caf50a06189432583630cb61e0433586dd0b26283419b4593911e052456484f31ce619542d585cb0ba213ac5748a8b08f60e8c1cc8e0a86632bd428186250c960d8c32d87810cd61d7c2c981430662052456484f31ce619542d585cb09d62ba423385250c0939ce3058e71880a13aa2c9caf50a06189432583630cb61e0433586dd0efa19cc3998e691ce626dc160834d067a241c11785930b3e08d42e989610caa0ac430e826d04d22ba405681c51ce22a2a734c7810cd61c7c27a84f3151639a45644e738c3e2bd432586550ba6241c119833d141b0b1c5064e71873214fa737c1a50a3d39b61b48a0c9cd70fa42c44e63847e0d1a726caf50c96140c1ab86250cb61e0433586dd0e3e398c4b08e4d1c962952726c149046a393426c4e6786361912731caf50a06189432583570cb61e04335871f0dba0db452a814909b613642d18e4d8c060cf2725cadd15ea140c7258e4d06da398c1a481431ccd39a61f984da9ccf2bd428186250c960d5c32d87811c9f19ac38f8e4e9cc72bd428186251c9639341ab89610b5a08fc4838e63136e187c32a8e6509ea2a2a732c64b0cb61e04335871f07e6172472e85ff09ad398e57a85030c4a192c1ab8e618cb61df4339876b141a397e18d8e5e9c9b39341a14e4b95ea189432582cb1c9628344db877d063619cc3b58e5f897e191272ec64b0bc608c432c8e5b8b4a1e0472cc77b0e91395e16881fe9cab1934729c46b09ad39463bf877c9c9b0d140a1864d1c9a393e23584d89c9b09144b0871f0cd61e0457a85e30cae18945794e4b941a18c41b4865a9c9318c4392865b1c8f19c43c34e4589d618641a44e4389d6160e23d847d006116062c080830b05) (q (ReplayFast.packedGroup 6 0x5a333c667002d198e33180169d830e642e28419013a09bc0e2853e8e3f17642938ec0867314241b18149066e180c32583390b4617f42cd865f0f021dec38f84de866b193c19a433d8c9e0cf219bc64f066d0cee327833a8cbf192c32f44db8c9a136a26fc64d09bd135e32684d689b3193426c44dd8c9a137229dc5250a7514f6292853c8a7f149429f43e78a620f9a77ec04f1e2d3bc62ea8efc9dc314b47704ea9807a3aa2761c23f1d853a7e0278ef08527086c74f409981320a4a745c22d1d1507ee02881fa83fb01440fe41ff80a207fa101c05104050f1602983c48403014410041d7807e075a730c4ef1cc1070e29981c2872714c41c945678a5e159a08ac04f022904660278118822f013c08b40bd809a02f2057c03b015d041e01e81068227013c08945458a5a15122a4c52d0a91159629785648ac714bc2b145618a5e15822afc52f0abd075601f81d483bb00fc0ee41d9807e07620edc03f03b50e7e020839e873b01041ce43a380820e8a1d0c04107410e9602083a48a8f14b42a3454b8a5a152a010c03f00413b7e0288ede9e6f0dac2858f2e8cc3198400b4097817a025404b85ba87230f1429883910c353cd62db8249048e186c799c47708f200c2798c5b70b6a026c3364eab82f205cc04780ae850f3aac1434f2f8bc218b432f426b8a6616dc0ec826a9e5b361429b8d5087cf0f841f38392804301b401081d89e5734dc67f818f192d3ca672887329e4f149c2f0863503da154a753c1271d4d1ade3ac86b6911f08d44474f258a0a195a791c03d007e39d23b0c77108ce1d82741ce830c093c860e38bac9e3f081c5e24f1b9e36019a78ec0671e36029238ec71d0efe1cac28c4eaf9d5e104a39cc7590e7115462ef85508cf31da433c806688bf117c381c70300cd1a563bb86948ebf1dec3af86048d1b1de43464f1b8d0219da78cc6a103513c5e09b81128da31dc43684f158ee21d863b086049e2718b42ef844d089613dc1d3865f0e821542340c7790d013c4607080849e1f13ec54c4847872a121a422c847108a0212786c70709111c0e33c87690e051aae3b486aa9e17036c0424eff8282021277ac3390dc6137a75ac4051d693bb61a084eb0b7611f423d82411dd308f40184ebb85a60b442004e7b8c9a0b1c0a48e4d09b21b8e37186ef0e4d382e327835d0e5d1df673d871c8e2f1dc438b474b8dde1b8a3a1c7590e851bfe327835d1d75197632782c706b60cd20fbc9bd138207dc37f8509134507de4e085db03ee25fc325874b06c619723a5c74b0ba2263a3a5c7850eb21d2c4e085db0dfe268c0fb897f0c9616f41f985cb0ba626cc46285250466169237fc9c10ba623144de85db0b9626cc2e8898f0ca616f42d583991c1626ac22a8ee90efe1df437f84f709fe139423a89989dd3149439986fb0a7e096420d4e0b9366263c1cc87e31c160e941f28e1108aa26aa771c3f31da93b6623884f909ad3b56327814909fa136a729c1571e05393e1b489729c9318b42ef8656868316d430a84ea849f10142dd41f78682247c122864b1dd207dc12783470692183432a84f509e6263c4d183f31dea394a335c5e90b75093e1a0891f048a3b540ab89a303ee192c774860d0caa25cc1b48e491e1507de1a0891f048a169c2d485ab0ba2174c2e5898f137a23144d9874913460fcc72781430a4a07dc2ed864b1dd225cc7428781049e19ac2b4856b0e3e3bfa727c3411e06247a3a4c15709e639121a0c3411dda0d040a1864b1dd2393c1b585e30c963ba43c0865c8d7f0fec215466f87d202121a0cf0d1dd20dac2f1864b0cba1e0433587491db2268c78786550c1218341a485b3047e231432585e31dd20dac32e87850cde1afc1a0850f137a3b1477189729e1f16f42e885d30b96263c46289b307e608c429285a49e1b3ba41b585e30c9619743c0866b0e3e3b644d18f0b88d6135c1f984f5131d3b663f187e709e6390e72183491c8a0b441698ed88cf719ec0334e438b72091c1248e428dab1da436a46d98e521b62784c471093515762ae85869e0f176c32b4f058e96169276bc61905a20b4c76b84ec9e0709141b683469e0309142dd4e5587e63952775ceeb0e2d3bee2ea8efa9dff137c4dc84710ac218e44cc4efd847e3bee056826c9df31dfc38e4ef78c9619721a0c341134613cc0ab84e709d2182c779c5ab0ca90d06774864d0682263c1f98e531dd21c7c3358781137a3bcc4e085db0cb93bd638f866b0f020d5c77489c10e5e25ca1a0cee90fc6174427a86551c32183430e83411cda0d2411f8247118a076c6e0825306f237ba1a0c4f50ba211ac32a860d1dd230bc326814309b21c7c335878106820fec77b43419dd209141a0891f1dea38aa77bcee9068616ec1ab85d70cba2702397c6310cb519c6338872e9deb0d944b94ef392e60da44e04ef181ee0462777c4b70935132e18b82a50709131e263808109953ba677489c09ddb055c4d146738e3a19cc3a885f28cb3178c325863106ce1962775c7710f05101e203840300613ba628189aa9dcf192c31685df0cb13b8e0ef81ed1dc626e2772c52f0bca3b8e1e186390acd3b86110821b0a893b7e297853303f91d1e33987470b49391e2d282810e921dec35d47258e4a391c7424edd8ce21c9276dc77b0e3d3b662058ed7881200c2200c40107fa00c276ac36d0685) (ReplayFast.packedGroup 6 0x135a7d1cfa30ca619447df45fd8e4e3b743a587870bf93efe27a8fbf0e423b7438587370f0e3f427dfc46b1caa3efc26c4fa39faa19443a48fab1fae13d42358fcd0f061cdc385864d09ae0fcc5488a7d1f4612fc4c684890c8a0b2c07f831705f53f5e72a84f515253f563908edd0e161cdc3c386530ca23f467e887489fa7179431c83c30abd3f467d58fcd15ca2be423584bf09ea121c3208a93072a15a41cc854315dd3f3e0e3853a9f9b0da43974fcb857e3c527e4c7810dba1da22fec3631dee196c2cd85fd06793f1e3138f149f8b0d7c11a87689e1305ec7844fc3847609b27e0c23b0b750cee0a4833a9f7f05245114fbd873214fa7ddc1d305fd3ee60e98e869e6b0b2c79a8ea49f6f114c2254f3d8c423cf27dacf3506913ece31085429f63167426b4faf88d613627d6c08d006125862f189609f2b0db47ca4fab8c6218ac57c449b821e12e424d4fa985960d22392c1490ee213642cd87249f4711ac31882bf1f423e8c26b4fa783a615127d2ce6306f23bc27d1c5990b3a3d447424fa18c621c8476e8f150f0e165474247418e823c9a7cfc6390ac13e7629386351e293e6e16583449f3309241a34f978ad2158276ac35b058e052419e85a31da93e561228ea49f270c6c7c8c7370c893e3e05685d51f1b08ec158826c9f171b9c34781009f13046474f80f906893d96041807f09a13d767ad849a9ddf043c31b8eb588d23bba616c10f1e1127a61ec845c866f0b1c19b4971843e08023a4c9710e9227fc27e89f509e627a24b8c74912e2276c4ff8c2d13ea284c25f84f31d6930b672a8edd0f0e284c50a86251eba165432b49718e9217444b883ff09de1394305865492e328544ff874913ea11ac32585d11426189425f84f5185a195430f8f6512e13e1e03c84649f0b0b2c17d4f839a52060c65a4eb59c763ad426349e98a023ad44f44f818d1a19d27bfc1d30b9e152a7b4c07909a124be1ff8f6a8e931d247b489ff0c3a281c2928a13097e187c4b88651142a1894325860b09ee24bc28d84050a1a13ac4f484c71d3e11a46938703030a1e0c32d4f2f8ba619523a4ca1513fe3da427b8a130c4a12fc27986550b5616b42e585d10e92281c4ed89cb07320d8c32d850d0f0627a43858f2e925f189432584f70e5a1cac72886570cb616542f1835706c624bc4e582450a1a3a944f4897108d21c0a7bec62f096e196c579851a9ef708fc1a14f7987fe13c42754f778596186a7b4c9ff1ed227d432684f70c3e18745098971140e11ac25f8525142a18947b2c7030e421e0c7b247038e161cdc78a848905b6191222ec70308b93dd60a18f029ed313dc28789ff13ea3dcc4ed83f3142a395476e87871c920cc431c83c30bca157c2b48a13097e3da27b9c5d109ea19527b8c23f1d493d76312864b08d639543908edd1e2a1e1c15e8f5d0cb53dbe1c6839c9edb0db479c4f6b8baa02b42174f698c4a19043b6876b0eea3b6c728867109b6196c0bf851a9dd73bac24d4f679ca23d9626b85990cad3d8e76e84d89ebb0d5c1b1836b13963ce44974ee18abe15942d385e71dc23d740fd4f618bce157a7afc1571c853d760db85449eb71c6c3524f59844207ea7abcedb09ad3d5604b844a8e271c4c3b54f538c960d8c160865f1ea31d7c3c04f4f862e0be278ec5cb1e393d361cc8eb09e97024c05e4f4981ee04d40894f47847e0d227a2c7370e410a8614f82a1048607fa7a1c6c70ced34ae6c68d2b030a38a27a0c6770d8e0ab279fc56d1cff171473f4eb19d62395279ec1d305f13cee3c08edb1ca93ce612283429e6f0e6425b8f2f88d2121a78ec61d0a850ad615a82b301093c5e1f987589e270b0419e4f058a723bd62438ed98e1e1cea762c4bf0a313af61f984d69d730ae415b80849d63121c38587209d4312fc32042af8cee1b1c1574e7f873214e273dc2350679126638b8498998702cc66144498b621122726c3890789330e3308668911f12e4320477f8c963c4a3bdc0331e391de63278ef48eef19347584097809a025a135c52d04d51dc61ad8e7a8d730a9c35c476f807e3a823b4c64f1c991d9e1ae8e7e8ecb192c79b47638c963cba3aec64f111d154629385508eb3193476c47578bba3b123a7c5d51d791cf61ac8eb88e5f192c397473582ba330a29cc5250a71040601a8100839700dc0e541c9806e0722051c0330145027e019809e814300cc05040a580660292088c047022102de02280b683e301240f841f3809207ca0f7c04903dd0ebe02583ae8763012c1d843ad80960eb21dac04b07690ece02583b28cb7192c32d45538a4e154a0dac77b03691c263bd87088e631dec39a467d8efe19f2389c77f0e791c163bf87128d9b1dfc36646658e9e1992356c74f0d591a163a786848d8b1d3c36246f58e9e1c12377c74f0de9198e3b486628d671da4359468f8ed21a3a365c6ef0d951c6e398871a8e1f1cc438747018e621c0234ec7310d391d363ac8f048e8b1d643ab47378ee21dba364c7710d911c2e3b8870a8df31dc439b46ed8dda1be2394c7290e891bae39486ea8d8f1ca436346b58e521ad2357c7290d5d1b963bc86e48cc31ddc33046b18eee1ac2302c7670c091a963b286048cff1d8c302467d8eba18122d2c74d0b4906d635281b480cf19fc03346778cfa019a33ac67700cd19a633a8066802f19a400b46658cca))) (q (ReplayFast.packedGroup 6 0xf5416b81010d2219ec02481ff1779008630b852d0a66182418b82fb03b20084180808300fe081433684d101ce0abc5a48bf5090a2ff2157c12b062e3e0486290b3201e0aba862c3550dce1b543478325020218fc5a84f81825642945ed8c1d16a62f1461580cf05be040402483d31f01430e06a808d0179430601f803b04dd42fe09290b11f173e2c1aa50bd8cf618fc36b8324a177300c30b852d0a66182416b82f906aa3fb43748b1f0d0a42e606490b78112027a85ac52d0a66401a857c13b09a10abe852852f0a5a160409790af009242d45a78b53168a0f6406985ed055d42d616f848517e942ce5f48bfd05be2d426c1c52d0a5e2ac46c18aaaa13b42744dc50b1a1622d2416e8b40a1630b7c1708baca15f2ef416f8b42a15b2fe428b8bfc974f084c1068ba6a1570f641ea8c14a15303240688b16a14f19e433a8683001b1a3400650a5806a00e45a650a38b5e16d422350a185e64232827cc250a2e30aa614d04f0be10aae2f682aa97732ee45ed820917892ee610b820d17712176024885d178912861f084a09847308c5cf8ba30a222e6a611cc291842144c6114c298a2e1454614501d8b7e407284fcb4b090a301284ec56b1379423629685332119426e29b8b96a133183c30a84b1086a12ba84bc52d0a66089c0ec4f058b8a0e647825095972e12145cf509389f211c426c50918a5a14c41d0426b80e201ec06f80e304d5423e3948676894314bc29884a107890aae13c82aaa1170c345ab4867807a422a212c3e501be10942324863975614dc5f1485d8a5a14bc42e88630ad6219a807c0df201d3d0e7a182a8a11b08940ec508b81e6023c33650898c3a1952843c15502a200c2842c5db0c4a15527d3c6211f4d420e28284fb1455420651484ff146d15761f1855ca0ff169c2d6829e899b04dc25383e109991576110855ca0fb0e241d0507b843e07fa754c1311d5141e60db81d4a0ef184c306854307123b8283ac2d1048e0d0a7acc5671eb2157a839c54b044e150a838c5cd0736152a837c5d504dd035e06b8f4a9daf186476b45838b72091c12485829f233e443c1506d8c621552835c3ff09c941a611281dca0cf18e479a50658ed61912831c77d1d89418682785eea0bf04d408b4ed789da102c76b505d878618e42564f258c5e3c9278cc6791e31416e2b886409d2b14bc74a50598e961e242aa5057a05614ea82ac0cb0552027c34086c0a0a740ac32043358aaa166c19a42e78d921cdc78a82e70903120432250518c86413e39b87548667167c199875ea09b1d3433f504b8e721c8a824c419208f1c0439d504585b619f2821c3e90749410615f867ca07f0e54209503d8bb6170481dc4550bdd40e61198334a06f06dc0fd501d8bb618942b8901d0aa906861b481a09e9f1e143c187390e6e14ec32181c51e9d40d630982f8a047408c3c2503383a6173c13450318e621d4a7ffcfff0f0540be2b8853b2056190a816c5710a7140ae398876ca0530b3c08182faa04f09c413681cd048200c2812c56b0a71408e3a285f0a043395c32b501f82860cf27d3c5cf1f4d407672b85eea0370cc456e501988ca036c22840fb81f603e430d4e9d87f617a474e501785a2091c1a4501582020c8436c86929d27153c0f846b187420e742e68e9283df1ac40f782730179404e17981068d8f18842a5444f8dda1a6a224c449089d0aae33b86c7055540460718464a01f109c232492f89e224ba806c4bf096e23aa74ec5d51f81360e2b58aae9af30f3c33c4d778b5616e41344d678ba6354e30f86549a9b107421485ba992304c407881128d1304a40748495022119be1fd842e88431d0c33f40b781aa400a032c1bb03b1018e031805f00ca072435786930d0e0036080800d013d028e341809e802b028c6be8015078e1342051c3cd1af2014c1e98d7707ae35ec1ed8d83002a017c21c8c91084210342128463187e19bc0438221044e08ac6a98d4d1aae09e412a80b70d12028a210c3cd1af20f4c6bb83c707120e7200ac0151afa0f4c6bb83d71af60f1c03c8465084235fa00ac015098d331618681b103e51a263408688802b04dc67b813b198a03a40a08d6700fe40446bb900f1af6005474e84a1087236040ce8c90802b12440318065078e40342c4858b1af2153429a85411a9a0b84080868b0d221bc435683b5002a072a807c07f078e0f2c1ec900ea02301fc1e383d50792403e6c18d79201b0f0c2c440b7810e02da805c5f90c0240262aa8a0d0669401e11181d89fc3101c7f05005844a075a337c0410cdd004e33d80670d321bb408880130759117e1eb851701a2117a801c08d015d400624387090ed93ffe39b86429c1f385c70785151ae13ff627f8505156d3fee326864b15a53fe633e876a9fef03140618d5a9feb03440638c8e9fe700d401c8037199537ae6f685171bd539361ee8e4c9fe31cdc3c14fef836207227f6c26303ad3fae5a982e3176d3fa6328861d074210aa787caad1e1e2a827d1c4f31f453f9e77b8af30a393f9630683489fc711a42444fa39f462b4427a8a730ca2194c55d8acf0e92189425f8fcd0f061c2c39b86410c8a15a418b831b13420b2c17d80ff091e0e541cc854315853f862f285ba9fbf063c6484fdd88d2126a7edc5c51f793f661f984189faf189432d4fd5896e12fc5584fd181ee04527dfc5fb0b32) (q (ReplayFast.packedGroup 6 0x14c1c8477787e61dda805c63120b1004e09780128b43420c84041a18a160682199c5a106653f762ca900a9d6318dc7ee47258a121c923b7c46b1d611ae62ee86b88437086c3b74b4b8bb641b2099c04f02652d260938b488ab30f545a544cd84421562103c20709993a4e1068e929f4713dc7d14eed8a063f320dac52b036910762e68eec81ab035420e42ed844a0bb26bcc1311af1400e11690029fdf081c7f7426b8b5209aa816c5bf2059404e09c90129fdb088c7f64ff7818e3fda7fac0d31fe9154631685508e7b193c39e5037843640da83ec3dd20f93dfe3108f7e852700fc149505986ba416437f4e5b8a4e396c7734f11859e3c42838c4011d76053c1a44eed89ea4222774c0ad0a5a0ffc77684310b7605440aa839b1dd11d3e31081d30e9e41c4120823d00620b3c08182fea1b713cc85d50d987de134277fc2291dfd435e2f38562a1ab088c0ea50d387da1a66115858a8cd31d7c367831086470f5c0698668802718fc19140038c721592000c04b092a004c00180010d3204427d9c1d51f66075a868c5e90895433e06c8f4aa19b16cc2dc8450a197038c11582ba9e230b34018413382663c42864c4f51aa5431e0a9814f0cd9431606c8096a17f177414247478a4e17643a350bb8b964222859cf7b0ba6183432a50b19d4a187c73450ab8e7214fa812c5bf20492bce7838af30a3d026e120809a9c9b11247268f8107f6179422650a5873a3e041c58446a14715b41925095a11e15ea050c0870182028283cc5e70b753c7e0448f1e84e304fc268426784ce16b4138444f8222113c1d845598ab21622801c14106553e2e0b6826c9f030e241ee839c9e3f033420880a09d370f2c1d64d83845a02126bcc0f102292fce0258d788033006400e8084801b1a040064be187da1192176c2ed03b12f76116858685eb041c17782f50c352ef62f28560826f0fac09b84a509912df610d907896e701ec04180af00520e725a5c3870a9e0eba20ec42920050e361f5846485230e341d1428b85160a442dd409181be107404880ae969303ac17081008cef01241e7854f0cee2d0e35a81f2966b01fc04183a1005a041a015c02f00560e840408106963303dc77e46ef845a08942a240038dde19ec00183ac90c7187c30e81d88e7f12545b347318a761cc439f46e9962e145c58c4685981a145c60444ad9856144c6184493812619b21a9cb7d0a2e2dea179d0b117562f741718b46814b030c59a4061967e04a45cf40218ba6182432a860f0c2a16dc296852f0a62093427a83a300420d4c3428b9700c2058c0b68b6904de09b45828581216a02240528ba505e6027c5cd8b8f0182404459383eb07be10f45cf8b99174612b431f84931b050186010868517260d4c2e986090caa13d459f86e900c20b5c17182df170a42345c746e98a5a14c41d18b970b6e09340b2826d160a02945cd901107d64252052c411019a0292030c0210d0a14b429780610b022e92030c68502de008459f8b6901d614b42e986090caa13d429883a3172e2e4c30b824d06aa2a2c37386e9135e1a3c36282ff05f604041318b4906ea018402d8b8b170e2e5413b82a88d0b174c30486550b6e05ac1c1826c86a700842e986090caa16dc12686870dd60d4c431826f04da42d41c182d70d09218e0b2816b16d10d4e341868f0042174c304865510c605ac0b68b93167e03ac1a98b8f05be049c080435397261a1c375824d06ea0d4c1978b9490c72d0c34386eb00422c141c0886296871a1c37585d30b6e0274136837f10c7174c2db826d04de42d416b86090c2e008432a824d05f605a4342c3551725008629685d30c12195427a8531074616dc860852f0a660934010858110c609bc11190b51686058c17981030d0a300c5b98bf5161e2f7401c83d5019242e409582190d0619e40248043177a3cc414681fc8d0b174c2db886304de008485a86090caa088c5a182f302c60b5c297852d0b0214cc1268b4b05620de41aa81fd0dce1ba436a868517e642e45b88b7517c22db25f9cb0d16222c245f0c12b04320c241904b4ba1762e0a5a1c6170c120dfc17d4a8b8a5e2a2c1cc8a91168315ac5464a8b8ae215b41cc8a8a90c714bc29685d30c1200842c0865509ea14c41d1861702ca05b41318f4710c62d024d7c52d0a5e26bc4d9856f1361218e304861705fe14b42978533049a0dfc15882b706f207f45a88b4317ba2fbc5b88bab10c62f84171832f12f52d0e09290b117e62d0c5d68b4b16d52fce5de8b6d169703ac85f4b439fde1aa435586d30dce0c841aa830917e52d06304861705fe14bc29685810a620e8c2998b4116a62d3429b837f05620adc1bc8b4703fa2d2c8588b43061225ba5dcc0fd0cd92e9e8558c1d07a230925a8cba71e3e2eda266c2e31fdd008629685d30c12195427a8531074616dc860852f049a09b41348165014e05b45a4858100410abe096812516a1008601082af177213347c08bef16a6089474d44cd823604b408f812516a22cf426884c7099a0fac25290a29f0342947c08b47169a2d0c5a2908d07aa012406782d70cf21b9c1aa4f819d36020c03f822509a22f8c2428be89d3714b429981d905ae3a6c7c580eb01d22d5274dc04f0cda039c7c54b498b6e14bc2998e9b03fd0abe852852f0a66300c5e48bdd16e62d245fa8217019e0894846812501d6) (ReplayFast.packedGroup 6 0x17441ff8e610caa050c30584e506c613dc32d87810dba40e419e88fb046a3e3c4ab48dd8b86170446e51a99e2a454e39084d6a27315c429286250c961e143c187390e6e44e478a44cba10a1e0c39b87850e8a176c312838509960c5c55c903f21c544961b19084a09b192c29385df2099412631491529db317041f9846b21fe3b64824814322493d5630f861d135a2b6c2e38ae5054e17742b88f550be11b6e36d873297130a9c5c451538a4a15c48a951a78f021b7481c449989321e0a8d2c56d111d468e23585fca34313c4725466583521994351519f8b6609b2835c4f120d546761cd8392a33716cc77d5199898e2a5c25c8a97157e143c28583631c4d465e1588384850f0a1c2aa44cb8ade44a426585f0a1df13c4877519594f215c453e51938b7e1d322c4c1d521ee16228c8c6090a5a0a4c17c518f9576154c55c518d82ae3d1a8c5c23b049d46263c1872ea30f13cc6b351858c3a15128c1c87910ea00c28c0c3e5088d45fe0ab8ac8a2fb00fc01e82fea2f713cc7255179862e0e6437c870b1f7a39fc0e2863f05ee03fc2475177878618e42f28f589aaf0f0c7ac4d099e76196a650cd571a12060c65051758c723ed2723c5270bc207b47234f458a0e43e47a28e549d9f3b3c72a51738732269a2fec1490a1217f426c51718a162a5a8b7cedd1ca945b62778654a2d73c5476d8fb0a2cf192c8b351698bc6155219ac6df0669459e7ee86051e2a1d2c19ac78306693f762cf8fdca2cb055c730516382ae3e6a8b0c9791f96271a8afc6e31f5d45761f283a4a2b70524885515987823d628abc9010ada241a88ad115086141063159040a2ab18a48a9cff9111d3f062e980211f81454615285f6a29f12fc890857122961ce42fd87730c81127e24f84c69f2f11ac7cb514d808200fc2a5439d8a5a0e727bbd03f15710e767bb82cb08ee3ed41ce8153039e3cca800d0010c89452e1cc8ef52241452615281c51d851df63be8e54a28f17c481fc5691fa5211e2b4903e8c931c2c39b86490c8a15a42fd88470a853d362358f4ca23b11a488e442f87fe10ba7e3c5271f8d451625c9143911e450684f8486a27f16d430d513d9e22186a89dc1c51f7905c601d803d02e1427e2b483950a85303684f8c0ca273190423f902ca26f0144029856685cf18ac173513587e6105a173c2bf05cd44ce47a8acb03da1d5a898c18102fa135c2d18284a25f442c0c08e548aa717642b786270aa544b60758100a25700d401c848ca25315bc3138642a24f0e541f8809d0861449607f809d02dd17ae1cc852507e6170439c82830e9a39fc2f584128e8f1d1c3a8504781fe12227ecd0471fb143ce29290f2a247121c387c70f0d493eee2348ff921f13dfe23a861a8c4318847bf8fa703a63eec79e86ef07d2099c0548ea2849f17a41275121873240b2864c5d12191223e314888ea0930e64824902c9db30e648168ed90919447e8169031a06217ba881c46b02923e5e88d910a985316fc2b88c2920dd1d3e7bf91030e9e08f47c08f5885033ab43a282810be2077c7cb46af8d5e199a875c2cd21d5447625c8488a237193c39087271e2a1d2c2cf833ca2331d2c7e251038e9e440a75fc3f31d7d43ae11e90eaa22b16ac2dc826ea20714b42e78f7f2206445288bc24303f2070a363c03f0076099a207c40f0be50e76363839d0a8944567bf8fa7073b0fa41ce4fbb8c423eea884c39922113f2e3158fca8cd3149c33440dd81ba02ba75fcebf2215444e0e6826e9adb33f40ce8c949a77325c67f819d1b1d34c66988d6d032633d264dcd3b02fa326a888c18b18f543d60f690f49daf09141a345838b063b5c1a4466983da19a2887c7450be544161cc9105221711ac885510d8e720a0c760502f8b7e40ba885c3f309b944262df8571205a40c42f851078cfa1cca882d04b0a7d440e1c585baa2030e2c1d150ff8b7e15c4235839907e614e482584dc9cd339a41a450fd8bba17c25ebc17901ba3aaa5c4cead0b861774118874d217e2e240c58bd6a07f40fc2a150fba0be43dc1ce50f98c5212e4322509587b242521e0c053078200c20fec21f03f93d568188fce9d6f17a414d4bed8b6616dc2dc8f5497d72fb45f5867c8aaf15bc575438f8c32184c83b854121f2155c1c78eb6a1f33d642d88392a0e73e042a183e316f93bf62518efd096516262c485449d670e745bed0730b12150a266cb7d099a3aca87bd05f01060fa40ea8544a1eb189c2ec856f0aa61c4c32150f38eda43c6326846b0ebd39ae2a28e6b0a95417e2a5907303a93d5e79284710a0a3d5c3c050358c0e40d2273c7390e8a14ec12985f08263417c08b813105f511f623d908709ce13a423e840b006111ee23d840909c943be1ff80ad21db175421850eb839a070a874c2cb1e8d439e11f8268a1cb15c4871cfff21094386116858aa1bf176c2df90850ae2408a3bcc50902923bdc32d859b0b3217ec3bc506f8ae24162803c5d520de401c1365051a0a217c286ec5c70ae241648158fcea11315c484147318b7e15ac398906ca1070d9c82c90819fe24212836c56b1e4d40e6160834d2071416618d862b0c853f862978fe08eff149c3bf4e5b8c96396a1e6c60d1ef500061e680008cef083433b42f582720bd280ac12720293fa62e88fe888bf04b422f4f7d89fe3df224dc63709353e863258fa08723)))) (q (q (ReplayFast.packedGroup 6 0xd1415e846b0c561fbc2f189fd8a1245aa3a7c46b028625b415f874e93c7223c001846b1e063db40a182bd0e9f14243a7496d9352261c2ed91b08937000c235862b1cda050c1b485090935223e3f580030c56223c4b684f3133a2aec18d89e3129a005c844908321ea1e0c55b856915721cdc30e85cb076a43e431c8a9693c7210c41f90750c563c0c7b68153029e00c41b490e521c62adc2b4856f0b9641dc55c496da16639b485d8157156e267455d90dd11dd223e8b284f5133a2aec85990bb11de437455b47eb800641d4315861f22c63e5485882cb1d4a43247cd917d1d8e09240a1814f02c60da47c28e75062e40dc3f5846b0fde005c3c08edb0a1213623f7c9430a1234223f5c3690c56210c4a68abb0062438c87a856915720efc2b1474f9f42136224dce790cb5116e1de8392802f0d9c8b44003802e000c501421b8972450a00bc45b0006005c85d84f5043618ac54082c706b6440a22dc0170006436c55f43b58a863e04770401780062b6c00b821b00060cce23582c70c9e18ac292867d0e6643c43b68ae522422a04864906f1359005e0018ae5157e086c1ad8016860b11a4824401780062b6c10d82c70c56193c8bd8305002e2a9c5408469220e448200bc4c70006086c32786f109ee126c553400384360d8c1da89ff0bb6000c4f7846b0fd61fbc312821b0c9e116c84289fb0f0a1e0485d8edb09ea27542e0910b07e60ccc0a5814d1cb63d5c3a689fd002e278a265c74f11dd0ed61da896d217618742e5914d04360d7444790850f0a1d0c0018bf111de4664265894d0e9e1da455c474f929a210c31c85e51fa61d3c2b4908313392fc631284de899713d44778a6d056208ec2e08e7702d6132a56ec5c3129a0a9c8a343b5911e176c10d85c306ba42143c287451d5a000c31284df076a46644a68757054e07b47bb85f0876b223c2ed821b04661d9c2e1896d0b9614b41ae90850f061cdc38b87850e8a1d0c3c082c70006189432784df239605140a38841107a46641da918f15723e742b7912903ca07ac2368ad78bde17c4320831f238d0ed641e884115aa005e294852b002e1bb4294854d07860ed46034ad58c72179c2e182330e8a193c72c83f10b763f4c1e185690ace17bc14a8fb692db086c163888f06ba421489c80030c4a137c55b488f8436189400184df157518168d390848007000c3028809a1b627ea378c3ff09de45b430584e48c0b000c4ff821b224a0cd62b885bf0c4a44e416c82bd12da187c7a74003a1b6000a173c31b06ba0b1c312864f066a3f7417340038c0a0c6c10d835d1012000c44787850f061ce439b8add05b244a456a400389e6086c163835d0c0a2fc41a686f10ba619543058809063618943278ad7210a0b6487187830f0215a436887370dba0c4487c8645235e077c5508f15000611fc7c08e1e95af0c6c16386250c9e2b5c292850d1f762a8a5f8c31b06ba0b1c312864f17e1202631291ad2355181686d821b06ba0b1c302880895bb2b5c53e8f3f15b928ae30f835d058e189427991870caa1bc42d58233100d223e8428ee715b920264d48553134d181610d835d058e18148c386f08c0b187c10d835d058e1894327823309e619542d5880708ce11d418286050ebe1d2c3c0833d237a382a403c35d058e139427584f702863d6c32d46f191f623e42a9d139210915462358469152d0c162638525181612e4550421b938e292c1b48a4b0c96271c3158809100e291c84285db0f0a1e0c3c087430e8a1cdc10d8491111e2914293856f2252154c2a88641063e0c74182913921e23c545218a3708da42ec2778a1d0b8217c42f783230de23a6a447d1cd146e11ac2ed90850c96271c31585091a1228748b5878309171804864916084371cdc4e3862b098e28ac23484b921f241744478c0b062e0c1415e85690ae245846e98a430c3e172c7d38545091603fc10d51cda10a1e0c38b89c72396143451551cb8a163ac28e2c527238947261b489c6a38f198419151c58ade4552741d04120c9143623a850d1d062b2288dce0b22d61e0c2ca8f1497e30cd45f882e6a0a715c4829902ca0bb11a425c8c0b1e293d6e506833c9d0718e41e1905d163212ca26fc50909bd1da60f6855289bf0d6c163864f08d6052488d84df0b461674741876889370b1c25c84690c560d6c24d8c0b1eb5446e1ad82c70292446a8e1c6251e0d47062ed8f24a2d7193432b878322d61e028aac46922a946fe1538bdaa28b11a48a2509f8e6e1c2c247909f0c81450e33e87070ed6450a8dec14309ee13a28ddd07d085545b62e8916ca3730d8c81c448b897211a438587372372122a804c3610bc608d480451b9a13e223a786c469097219f478651b78ae216fc2ed878505b21d1445e8919054e17c216cc5710b7e189416c51b5854e437a4bcc571146e25e450e91210e72392c3b9888f145525e62b885bf0bb6189486485d112f21954305906b09ee195c16cc7850f0644e439c87370a760b643214e799cf213628d9c5e32363142476746f5a1762b5a22dc5710c4a421487290df203a1e143c19139042a034c39c8737058240b4890864107a604bc19086d70dea116a89dc5c5227546be2cf833d028639c28d6c2c109e642ec2ed86250ba2398432a81430c1641ac27b86570f0244e436e8363067a40e411a88f91f1e254a8d5c2c109e6) (q (ReplayFast.packedGroup 6 0x127c70587830a523c5407f8c0b06f605ca19ac4f31ce619520d9c4bf09e60d7431582c70c9e0cd42d585d30a56166c11985550f56238448087a70f063e4c0d9452b86ba0b1c327833d0ece201c36f85950ec10cd625f84f306ba18ac6a986550c160cd4117859b0b4608cc2aa87850f061ce414187370c8a0c6c4d8898d1d82230a294c70b097e122226fc4550a31132e79d865e89170c6c1744421897614621cec5031c150ce619c8a0d0ef10cd62028806866701cc0828bd6864701ec03c832a836714943c287830f021ce478a86dd1cfe3f6c237846d067a15dc0d981c904721aba18ec52708423c9a182c5250732448a0f2c3690fe1073e2e6840100620e6c2154003802e073c4f789ff1406176c001862513f618747b991b113a9073e00b81cf1405000e00b800306ae0cd484241cf802e000c1ab89ff210a0cd44044171821e349a0a5c56f03da1ae20a3c5e91f81051631c83b4803b0b1c19e40178c56000c0a2836d002e21e443a895b11ba2afc572801d1502051c56d90bb0c3a172c1ba837906f6052c4d6831b057e43d47a28ae1154e18e41da856920b21db476d90f1225e2e320a5c5c1157e0fcc326895b10f2000c1ab82cb0c420bec17c88ff02c6073c11882a71f52391c2d98ae1003e143c5538b890e32052a0a3c003028a005c43c887511ba2afc572801d15020dec76c401d86da256c2ee90c91ee60de44d6861d1de22b6c47f82a71851005e0a2800306da18ac00e814702e246cc00b414d828617940a6401780060d5c315817103ca42143c18717002e178c2358819102e29e428491cb0c3a172c53187b9073a45ac15f874e83cb46cc53e40178a4a11ac325862b002e1e0c7e58f1512da0af430f91b30a6a29f48ca85bf1e9d05c600183570fdd051e00e846b0c960514001836d0c560d5c8648f7309ea0dd41bc861d1de2142432d8783028e1bd44a989a711f20c6c7e582a7178d051e3c1864b0a4a46dc7e589a8803b0514001836d06ae05c400e883f1086253455d8a6d210a1e143c187390e861c5c890876923962adc55c8a970c3a172c0a38639073a0afc4ce401d89e60dec00e417180060d5c8b290c91ee62aec4ce861d210a0b6455b414da02e007a0a5c62b0972141c616401f8c72355a00ec15702e2390c00f8175003a01a487480ae803f055c0b881731c86007c45840f981f204620a2c3050c56000c1ab8145098e1544245864f058e07944398877157e0ccc5538adb097242ec30e85cb09ea086c1ba837906f62a04294852b17ce2e745e88f97063e033c0a5814d0cc907962458305028a18ac26f800306ae2aec54b90850f061c5c8e54145860a18ac001835709160b1c0a28abf06662b6c85d84f512850766083807f03b1051e0018357107e2aec4a685db210a44e43c28ab70e861d143b48ab915ba132a0a2c305091618ac001836f09be0b1c00183571576421489c87850f062adc14186c90a5a42ec30e85cb09ea0de453685c1028a23bc11d826d0bd240cc134809d0b7626740e283f106361064324848505d1051655d8a6d0b820b1c0018357210a44e455b852d0f061cdc3c287450e861e042ed883d1082193c31582330ece051c0a2831d0bfe11b456a8ab9231e15bc0f281eb15ae44a218eca6d0b8242143c187370f0a1d142ed883d108218ac78a8f9d0a5214ac55c86610c720ed42b490e30c8217bc2f8831f063a0c8a245c3050c56000c1ab8a4b148e28dc2ed90850f061424235864b1d9e45ac2458a1c9287440c54048fb8732414a182c3050006174c010918b06dd0c164a1864f058e45ec47d8949154e436c1828ada9293000c1ab908522721e0c38b90db23962a8247dd17b058e193c3158ae511f62a8c279846723961bd438a85250ebd23ee57288fb21b628ac4d4834d05cd250e2698a4b148e13cc86d897914851fc68e5850b0e2e46223f6c571223d139e8cd8ee8871f15c42734003871e000c4f78a030a120e3c5018625000627bc4ff85db0cae3b3c19a89d5083a27ea001c38f00061fc43f688dd89e63d7a458c06b020d223e73a849b864e075a1c7c49b116226b415f888f00060f342e9865515ca398c0a18f7b05a608fc83a815302ae3dcc0af816523062afc5408ed91cee09bc326846b22162b6c1588721071e3f1c570488f893623fc45889ad057e0c6c001862b11ba1834309861705a62b942e18f731502250c4ad82310bba0a9c44783470b5a43d4614905115c22b6c2b483b4911f177424d88b1135a0c6c001814302ae2afc3268ebf06ca223c5ef494380063dcc5408ae520ea0914781814302a6055c8c18abf0c9a11ac88590ff0e422b6c7e385cb20be2b841c5907891bb126c47f88b1135a0c6c001862b1e720d0c1a2895b0b5a055c55f8f550caa2b9427a85dd11ba0a9c87a8a8120a22b847a285691fa62a9a458c49b1162000a48cc079057522c67ca895b0c3e2b942ee82cb068a050c7b888ff054e170c752822f2162458c8648163157e2a047c2864d1d7e0d94447c37f17951fae76d846b09ba1674878440f8b820a9c207825c8f7318ac4a18a7d14c6005c31c878514f61d0c3b4474f930e46cc48c449b911e11ac3f5800320ea18ac24d84f513c61d3c7318347068a08bc2d98249057a184c1698c0706ce1ee44a1895711620fcc2e485db1eae41344a4915912a9301e001862b0e9e) (ReplayFast.packedGroup 6 0x282c00b8a528a5714ac522475985b2470a295c7a70ba229643b08a57097e189452a91c30f061c2c39b905b149a1874295914508d61d6451747a794b21d845108a57097e29543cfd1c30ef3115473e47699caa412c7ed476194b2140c5224759a34228ea0acc09302b11d3e1f68d828e7b13fc3178f068e330afc3af47138c62158627d8ece8a571c2c39b848720b619041ca852b14990a262f286070ac23a5410e81bd051207ea384c10702dd19ae122866a8deb3c6c85c46df87e61d3219cc36306711ae630b91908027086400942ed8b8e3f3a0ddc1bb05d9163e2798157069218347798e448a5301ec23244f18ada2bba26fc28d0ac50fbe0a1816e866f061c1894335877e3d6210dc4ef03d717446a94017823207ac10d846915661acc2338017097e18ac19a8a6b11f6436c5564335956613c41ff906b09ee436c2e88337155908e625f875f07dd086e0f584c7002e046431582c70c9e0cd410d84bf0a4a163c2ce8595184e194c32884f309ea137c2bc86fd0e421d543ac8ad1047229da26fcaef15122b1c35c8455060b13e4831421b8c9e0b1c315811903d6005c19a84bf0ebe4554786876d0ad203fc32283170636137c18285291e2a1c8427986b90c3a172c10d46b995123c5c5634529a1762bbc4da91c51aa6187c6b382f705f62bac2d382930c26158226fc017097e18ac32782c70ebe1db4322831b023213d486490bb09bd0cd655984bf093e2ab486d85790c3a172c54f8f730dfa1d542948a6b0b2a0cd2359c46b08d22a7a357c5cb2299139e36384f109cd1a1e2b68f3f20563a82332c07d1ed107ae8bd81ea866f414c82d83950eea0cdc21544818bb215bc24046618af21c8232ec5d90bdd18861ac89208b3718ac2b787690e263a822bcc5cb0c3a12fc3858737066115de1ca852b8ad23c72294c4bf08d643c41f74481a0c23a821f7c67d0eda1c1c198d1411d4107ae00b84bf023218ac0f5833115a2120427a8a770b8223ec22a8ac70c3a172c2958ea10ee61db43a286dd0bde166c32e4331802e12fc08c862b058e193c235857709ea14a430e85cb066215a4750876d1db643c42ce84d717f643641f78079035611945c8851517ed15de00b90bb08d612fc08c862b058e193c2bc84df063619143b68bff21e107ae00b84bf023218ac0f58ad1090213d453b85c111f61154563861d0b9614ac750877305061d142f785f70b321774152841712a2027412b88f7047639da295c5690ade05145664481a1762b1c2b885bf20b623ec829877314ee0e5439c85d1219214ec4d281c5038e23dc056911483d7005c25f81190c560b1c327848109ea14a430e85cb066215a475081eb0ed90cc62358543072a121c386870705061d1433e85270b2a05141988335151d14a62958ea10ee61db43a290f10a4a163c2bb448188d6005c25f81190c560b1c32790bb0a5215e426f831b069a120432245799aa643242de852b1d421dcc3b6874521e214942bbc59515de40ec544452b88d612fc2b4830515de15bc7e98aea860b15c41828a928a5342ec00b846b097e046431582c70c9e359c26f831b0c8a1db43b587090fd62fac2448143070203fc0b944df937e26d424fc5251ff2416a240d0f3120911be2028146873f0e241cf446d88aa17042f943f58bb617ba1d7c43b0b750e761fd8430866f19c42298518863f1bb41d742e7880a093c27581510cd908de377832a83d73b6c36e8ed4836b193c2f182350e9904665f88119002e06d41ae90850f061cdc385862b03d618742e58f73046e12fc8a2864114c215a42b78fd314e108de2e5861d06ba42143c086dd0f061cdc36487850e8a0a0c2ed862b058e193c2e084550bde17cc2b491850a8607141ca84130836168c2ce80cb067a1bfc12b90b70d0e1bac1aa831b05d212047e541eb86ba42143c18737058e07ac2a9862b1cbe08da0f5c5c103d508de4cf90c914dd07ae84287870ce21e143a285db08aa40742f785690ade12fc56082370a3106d600b811906ba18ac16382e70c3a172c7b9884b109e29cc1ce84bf0f061e0438587370c92427c3208317063e0c6c07f8569134246142a18fa705f607141ca8f8111e6184c2438ee104661724236846f203604042ef8e5b0d160fd433081eb03690b9e00b81190c56127c25f82e7066e14a2173c5c5002e046431584bf05ce137c3c1839c85cf0e642e2862b06360b9c32287730eda1ce43848fbd05c6123a294c9a1219229ca26fc737134212fc8bc8644893f04645614337863619143b58e5107390cd62e083f30473115442385ee846f13fc7e98a9883e32a6c81f833083670b1c32784fb08d6446a08cd0db023239840a181b303e2005a0d9c1190de213dc70587830e6e18ac2798e6109c20ffc4038233046a432400b84bf0c8a0c6c4618f8f1239046686d81b3002e07c40a184f306820d7484287870ce21e0c39b80170c560b1c32784bf0aa6191418b831b046e187c8c38d53205216ac27584e908ce186423a8f15093e0be408c8b6105260c345e142379312140c26f41f1858e0d7484287810dba0cf411982370472167c19b873d0f061cdc368862b0c9e12fc2a98f150c821914237846d0af215bc18d83550dce1acc0f88315008e198c3cf91870fad06ce00b90db09e60d7431582c70c9e12fc0d9814306820cd42d584eb09d2182c233861909ee))) (q (ReplayFast.packedGroup 6 0x2a6a26ac6270d0d119e45288a311b90bae233917f08ce0bac285850315450bae27b88a511460baa239c6131df9119e52e8503148d106e0898ecc87b30da41b58930867b13f42818ad285cb45b4306834284bf0b9452d825f159e228444e833d1f463d7a19ec2e514b6097c56788a1113a0bae0ab858285cb0b9412f917b159d0b9612f8acf09e62ac42348af90c5e193c85d8aed0a4a0bac4de82c11e2a1e0c17242eb803e42ec5768af9156213fc17590c90f062a443858f3685cb2be400f8ab109fe0b9218fc1351fa1097e00f8af909f6097c27a8a911caa3b743c3831e84bf193485d8aed0a4a097c4868d67137a11ac20d801f15f213ec18fc3d90679097e00f8af909f60c7c52d825f05d72be4172ce0b1425097e18f8a5b003e2be444f889b0f023b6c12f89bd21923b8c548425f8f021b743c186c90f0a1adc39c85c704660b041a681c705da1bfc12d82e504be0bac29f83d5042e3a9a18fc01f15f213ec32683d921762bb4292831f137a11ac19e841b8f02284c7d58718863f0c7c4b28af907b2007c27d90c91522284c7d58e64863f3e5485d8aed049a26f40e3836d21762be41ec907503b636d2033c31f00cd10562e9823f1fca1952205c0bd1e963e621ecc36914250cf63978a1286730f7c1e242878c3e16d4205913c83c344fc276401f9442007c52481e1157a13cc3018ae713c618bc14341e788d218bc8b341e195c6079c76e801f149207848ad8a7e83c30ce40f08ae70bb6007c52490c913560b041a688fd1f1e2564517833d1f923bda0f0c01f149208d411981e112b10ce600f8a4906722b9a1d3c52523250cf62848ae6862b106c2c88414862314bc2968586850f392c552424986ba2d2a0f3cae715c61e1c0f389ab219229fc5108ed30bf20a1a0f3cae70dc2007c52481e7237223f20f3cae715c61e1c00f8a4903ce17e4769835d1401079e1248ae315ce176c0f387870dc2007c524864f050e29fc7c7841d1ee6256456c860b06c216fc51b833d0b4a13dc26a8872850f09245718ae70bb6079c00f8a490c9e17042d283f3157a13cc7258467154a18bc352424995ce079c39d801f1492193c117859f046a08cc4ac88fd0562174c7c7826914fe07147ed8ad921b62af423589ef0d49079e00f8789149107867c788fc803f2b9c51d8a011e06256400f8adf03da178c4fe88fd144229143c28ead0eae2b8a00fca3b1e0625642f1864b13fa23f41189017003e2b6429285c7148a1e1439c874d07e207844d582cb069216cc0f3821f1eb2158c3088248843f187c81b81fb043e0be2124ca3b05960d2412489fd11fa2b642e3901710e221b42b48539072a0e4c4478030844f089c0eb41e7947628040f089ab059621b4438861f22ea2a94087850b1e0625642f18a450f061c5c3188a4c83c328ec78189590bc629143c287390f0627f447e801f15b2149450086310c960afc1768f150ad207845de8639109d078600f8ad913fa23f42e38a3b1e0625642f18a450f0a1ce40e3853f05da0f5450082bf0f061b44756854d0c62405c510886f10d6077c0fd82870eae0c541888205016615f4090908e803f14d42a68a3b140218c478189590bc627f447e8231202e2884438886d10de21ac52287850f063ab43a28717003e26ac30f82cb22ea0d2455285b30492142c0878ae30b860a9c3ab85f30be20a140ef81e703c20f642b4857b016a158c1df8729074e00c424e80e708e6199a526c3a708d2127200fca3b14020afc78189590bc629143c186d10f0a1d1475685350a9a18c44fe88fd0462405c510886f10d62b8c2e182a70eae0a140f080b30bca007c552810f06260c642f990950be10e2680b8345068e183430982d30b5a16cc124905f1eb20e240184287947628043188f0312b2178c4fe88fd046228840ef8286948b28ec5008e850a1614245528ac9157928ee51d8157157928ee5738509144228dc3c08edb02863eba51bc72f140128be1b28a0094432b9c1b48a0093fb21b443888dd157a11ac51089ab15ce280457182bf0c62176c4fe4a2b8e723f6a510c61f14423dcc53f4a21859628848c68abc9443174c57185c121d2050c1658d671d0e07140e9910515b127fe047803093df18c450049e3a1762b6457185db0c9614942aa87831e2a1e261638a008c0711a4552846b1c962af2233c46b157a180c23385a307e21394275878902860d8c19e478989ee17ec3a587890cad269e47d8ae7096e2ad24c6c61f007e00f417e49898c3e0b2c8be9066911f187c8148103111d25e600b87488cc732540cd8cfc80b31a3c331805902011aae10782a90d861aac33c8009039115d61cb85750a7125b611a901e92af10d41c94955a0fa43424a9ce7f0e721dcc25f8ea10bf63c12125c1b90495253652e801714292526312908120b5250e8dd90d084bf097c065825a927b3be47b348fb897e000a479c62523863fc482d48e19c56062465b48c39fa614aa458c4b71fc521de0b2842a90eb09546f14873a0d62af2427c4691549212e498835d1279211e54e8fd3159521062358399091920fe1cc8fd91fb520f61b18a24902f16fc1cc83f31caa115475741b38c6206ca404c5db1ded201e23484b70fe3193c163810f0c6e3d7232ec56b0cb91fbe0ad8384894b129426347d78e0a3ad23dcc4f715d11eae1b489cc8f4f18947ff91c28ec3) (q (ReplayFast.packedGroup 6 0x5ac60c43cf855a42dc5bb839182be3062156c52d0a66093412a9005175d021e0a086a9121a2efc1d98681055a2cc41c88b13010e027c12686c9079e2eba1c8c5330a5a3fb45d7890d177e0504354868d17ea0b8c103824d09e2023c5bb80eb020204941c844f18b6a16a406e842b02ca05ac5bb8b9701d613c2156c1410d5224345df83b30d1a01343448baf055a2e5c09286870076023433680e717ea1a5e17181008d0f24345df81410d520ecc3448687175d1a26026822902821a042968533007e42340eb8fed05ae0934589800d216e04745bb849316b90ab60a086a9121a2efc5d782ad0d0f2c4c1e7cbf504b2081a156c6b9055a2fd21d9cc150a5a14cc06980c7019a03445e68b3116262e5c7f686b917ea2ebc156c24d040d08b61e386c08283243401a8bbf00920ab45ae811d12b208b433a81410d0e30520a0cbbf055a2d7408e8959006a012411686750766050458980cb01920f3a1d9c6f307d60f7c1f68c171826307424a854f07651a1e06980d1079f2f341c8c37d172d050601d8bbf055a2d7408e8959006a012434b822d0cea03fc30786150c2e14bc3048141182e42641c88c130d120c3c6028371179a033c0628b9716620134046815d177105065df82ad16ba04744ac803500921a5c116867502820f3c24884c8879f03a408e8111061e30141b88963179908b65ae83c70d8208b460e83cf182610d421c8c1b033a2cc2116c22d0d0d1b06296852f0d810ab61568c0512ca0dc45e64965855a30144b28963819e258a4b2cbbf04120ab46028bbf009200d4296852f12ca19d41e3890b17ba30724b2c12512c70dcc5cb46c197ba2e9a156cbbf12c62efc360837f179a08244b28c1501a60ab44c6c52d0a5e17b42c08c1c92cb2efc1bf8bcd0412012401a852f1d163074485898d0cea033c4b2498d824a25961c08b9692c709dc1bf8bcc888f0f8c2234959841a227c60e490b878e25641e7886d894e304a400c6170c120bec85a46f5878e226c5d346b98b6a16a437a80b689e3049408043438186033c59642278ada15ac12f41ed93de05ec0be8b22817707b4278834301760d5c2db85a906b60d9449f82270d720ac413446b983da02ec1a184f106b62604436831b14bd0d0e0f683570b6e185c1a142278b5e16dc2978e89216a0a6a05dc6b90a5e14cc10181ed09e2089c184830b16b2013c05d84f106ca07b2113c90b044e1fbe01086c8844f1ae4296852f0b6e07b41ab8ea509e214cc1018965177626ac4af8963044e26ec3f742278a5e1ae4299820312ca2eec40082269217259430b860905f11ae60f6835712ca16bc2db86170a5e182435c829b1d120be235cc1ed06ae259415886b890db236c2968a5312ca14cc0ed89bd13011ae62d785b70c2e182435c82f90d920a6a3f7cbef06122f12278c9650c2e1824278802111a21b2448582f90fde273c1a689748fdf14b450589650c2e182417c87ee89e3227c0f6835712ca16bc2db852f0042234450a84f117b60a9c499829b1d1221b2342c68517291fbe790897483db07b44b286170a5a16a429785330c12008446884f10b02280c608837906f61fbc32a898d18062f6c5d281d705f6095c04190af163e403c82741ff8a5e14cc10e81fe93c7278c5c749ef96ae063c5934093807a14cc298809301e600c2110c52f0a6608840ff41ed83da26323f7c9650fdd26364b2852d0a5e14cc01081db0b0213c43f7cc1106f221b20f6c1ed12ca185c30482f913de02ee30489650c2e0be401086c90fde14bc30489650c2e0be4744898d0b5e16dc4359029127e19b405d829c8fdf18244b2861705f20084364852f1d120bec4c685af0b6e0cb44fe80f30cda024c14e836f0fdd27f64b286170c120bec64889650a5e182430b82f91d1226344b289fd0292005c56984f3068127f65b68b55061a2dc24f7c52f1d1216bc2db852d0a6601b402687c703ae0ac414e49e3a1162e1a4dec1c71755242e2db861706f20d0a0f6c52f0a6609cc101852d004213c42c08bc5182207b41bc890b237e2bd24ddc56d12d12596278896493570d6429581ed127d259630b85b706ea0d0c2d7837f121a0a6c44f8bc518062f6c6088277127e24cc197830f17063d245b3455792ca2e62278c5570a5a14bc12f84f115e925965c3854f174925661ea83db182d2436297853320f52006400889903da1f1a47ec84f17491bfe37f8bd290d716dc30b886a8c4318844c0489f8a5e14b42c0489d93be2a5400b8a268db70bb436d9038913708ac18846c98a5a14cc364488f9716094c5c94873961e2fd42088bf890e32c145c58255170921be5aa8b2503062da2436c5a90b6e09a45ed86090c2e0be45f78bb718060b7412988c6894f14bc29884a7078921ae8638348909f426c5c24789a15a2e4a113c617131a16dc29685a90a66182417c9029044e19b4053826c8e53185c30482fa868314cc29883408dff2d142428bcc8deb05ac21545578a5e155a1a0d08706811b8627c8ac68aaf155c2b8856b15ed155e296852f0aae2bc2364c22303ad1a965cb8b1316ee032409286f4892703dc249468787da0c42301c9c1136a15b44dd459f8c3e45f479a458787d63c2a2c1cd511abe0954620457d8006007a2bdc62509f623ec49e90648a9b23ec322453989fa136a29ac17d0a3513b627684ff0a0a2aea276caa309f6) (ReplayFast.packedGroup 6 0x7ba07bc0c301ee0ab415485330a5a3fb4594803b0b5e16d42288321026e030c07b8b37001a1214590816d16710c860618b33001a0aa417e8b3b0a6e183c30a852d16460c841f58b37096212540d38aa08643030c591800d05520bf459d85370a5a14bc1908b3721321254554854f03fe2caa190c0c31646003429b82a900ba02fc296852f03fe2cac2ac854f0dee21fc35a8eff198a2cba156c0c301ee0f7c8078b3881ef0ab40b2843d01ee2d940c38c2e855b023415482fd087a0ab4190818117050c8629982a90a5a3fb4046843d08720ab405f818101de00342db86170a5e2db45b58b790ab206c405e854f0dee0d2c5ba852b0d6a02ec1b08e92817b0a3c05e42ad855202fc1568b8085fb0fb444d42ad82fe02f41478c0e8553033c154834301a22f3c1568187087a2f62156cb5b01ee10f45b7818117b104ce06c8132855714b429785710ade21fa043c04f010d0aa606780c9161509ae0958be8845b081476f8b50814b03440524229970605ec5b342218b52182432a421d98561cfc60f400d843a00320e5c52f135e072c1138571136d087629685310c123dcc1d141cb8a5e42744d741c98b7e1fb20d4c30d202905060ca8377162104f62d785b5089504a6234848c81ef013c07b8140812716d42d7844c801b00345a68c91012503b63078615009e014c258409396ba30640068b4d02d2024c5cb40eb809a3eb2063c3eb215d027e1f584ce812700345a6817b03062ddc0318b30810f03c43364063809a024a007c52f0a620ce2006c00d010e2f8c07f821504222f344008bae801b003460a808717c6049c0078b5d01d203b4080869100c61ab4063406381d2011c60a808717c6049c01a852f0a621a2c34886950cf60f1c5d383cb18260f142488111061a08845df400f801a30540438be3024e00d4027800f013e1a4409480631662011433a86a901d62ebc1708b4902022ddc07380110392050409e8b12828314cc298803b13fd03ae0068c150252003c0438063166203fc30b860905f6021c07f8801179a01145f18127006a14b42998301212e076c5df8c1d049a0aaa031c09f0d22013c0438be3024e05045d7803f09262ddc07580630201050604f869102822f340068c150252003c027808717c6049c01a82e1169204045bb80070022124c33a803b0d522c4c12a81c88283013c0438be3024e03fc4008baf05c22d240808b7701ce124c03981128253034c0688bcd07062e5a04fc00d182a1ab404f80c781a6031c1d98bcd16622efc077c21d051a3b7a04fc00d182a003c0438be3024e00d433d804b009201146098bbf1662027c04183e107c63b7c60b8c1d051a18fc5e685ed04bd027e01a800d182a003c0438be3024e19ec0228b310096304c2538443182e306c2888049177e021c5f1852d013e0c045d782e10fa9027e07f86170a5e182474482fc801f0f1c1eb83cb10da305a006c087025200345bb800f172e06040be8140801f0e0c5e6809f175e00345bb80eb010e2f8c09380ed02021a4c36c86910d5a003c0d480ef04a62fd2077c52d0a5e22fc4608fef01de2efc1108c1c8353027c11640ef810e2f8c09390a2813f00345bb80eb010e2f8c09380ed02021a4c36c80ff0a5a20041808bcd177e3a3c184837b1809022604480cb013d03b6043806317c500360068391172d003600680c901862c4c598803b009a10f42498c1b030e2d72006c08717c6003c006806385be2fd2007c52d0a5e081410c8c1d07da1612006c08717c6049c0768229180a06a407786830d86072c1bc808701fe185c30482fd175e2f8c0938bcd045a003458981651831003601a8255013e00343c9800f00c619d2116c5b70b5209a20e5c08701fe14b42998801179a072c0ed8301049a09ac5df82a904e609e47a58b308397021c094c0ff0e5103be0438be3024e1b543478325020212fc0748c1716322d72076c08717c62bec29186a10d461b140948baf01de0b5c07640ef810e2f8c07f8801179a085409380350a5a14cc84b81db060230741268bbf17e60aa4609827908722cc2076c08717c603fc2918afb02522ebc4008bcd042a1a8436a869f0d1a049c01a8101064a0c8400380e901de03b4315867916ba1d7c261890b0eda1902094c6a10daa1a7c354868d024e00d410882e102020c941908007002203bc076862b0cf207240e5867d0b8e1ccc2ba4087810e04a45cb8375180a08a60c681890283306c21e8b3082530e44094413d84b22fd2099c28f1e9504a60998b9702821a045bb8129162604f41be8bcc827b032c15690b682672ddc092813282532ddc1168229179a04a4099cbf501d60504346810105ae0b8c8468bae825304f404380df007605043548129023a305c5ae83eb1d2204cc5df8225175e2fd412982068453021c01d80eb02821a3411483cf020204a408e8c1716ba0fac09943cf8a6614b47f68baf05c62fd2116cb9716ee08b40be8b30845b2e5c5bb8087087a060460d408782821aa401a890d177e01241d98087179a08241e78b97024a13c413982791662430c22f83cf121a2efc0438bcd04120124116803516260ab4352445f810e2f344868bbf006a01240a086a9076608241e78b97024a30542788279166209cc4c68f4b00fa01e422f84d1182d13c660a898d045a3d021e7c087179a0504354890d177e0ecc34083cf1626))))) (q (q (q (ReplayFast.packedGroup 6 0x20343cb91b501790aa601f803d05ee035c0ff80410bc600ec3d687fb101e08c43b3838107dd0a3e160900883df0dac6cb41a9807e07bc6c985370c8501060d4804083ff00f401f86c706fe0bda0d4c61f001200f401f8e750f6a1edc08c87c2808300243df80090f66002400587bd0b7e176c01e803b007e01d403b81a90f1e099c15287c30b160104312857120a2017e16e805e8353002400587bd038e0106004800b0f7a16fc292864b007a00fc020807500ee1f0c2c586250ae240bc29d8cd11b721ccc241904482cf08fc860415b8c3e39d206bc61f1e4502fe3c2874507e9016600587a080af176c2f8400980ae06a4005805702b60164325862500121e643d080bf0f3a11ac0b387910c3e45f406b82bd11f6127a0b3c009017e1e7423580590f2a0c6c0ff40bf8ba200ec02083ff09de10c202bc15b00ae002c442881b0016059c3ec805900e601c403a80770fe602fc18d824506da0b94422846b03ff15ec00141679f2a02fa02bc16703fe0a3c27b82a90f961bc402b42a980b218942e3800b007a00ec01f807500ee0bdc06b858b062e176c2b8902f20a2094c12a8c5e851f059c0ff805911f623cc3ee80d79f2a035a0ffc1c705ae059c0398075065601cc01e803f00ee134447d8ccf1b5e0b7c6d34167904a43243f181c721921f8c0b3834d101e3dcc3068f6c82cf01cc01e803f008201dc6d58cc9090a13446d7415b80b201c401e803b007e010403b840d051e0e64004815b0f5a1fec0b38f95101e097c17b835d03fe15f4232845518ca09646db41ff807600fc0208dab1c06316c1b8887482cf0e64039803d007e010403a832b05521f8a0adc009073201cc01e803f008201d40ad8795002e1e5c7ca832b0f220c6c66981671b45056e02c815b03fd0aa60e38da319960b7c6d541ff8732002c01d804100ea01dc2c581ff0ff1056e1cc800b00b200ec020807500ee005c0ad8f95101a162c0ffc5db0ae20aa20adc39900160164039803b008201d403b832b03fe162c3ee815b0bb60aa68848c6904ae38320ffc03f00820c6c0ff428f80160164039807100ea01dc44280bf1ca622042be88fb108a13ec3cf41ff838e368a0f7c03b007e01046d18c5904aa37720d4c0090f59065e2428e2e82cf0b8c6f8415b8fb215c43ee41418bf63c1a09dc4fb238504de12b8d9a8223065c0c78d0081ef32640c98c7681df35241718d6481d734cc7ef8cf681cf12dc38e408d9e5a364202cc08d00b1035e40680170ff1033612c8790817f029400b80bd8016202a052c00b0fe5028e313856f1d410236781815710b2050c4548f950ffe1fa418d82bf0c561fac031c76d0a9901663ff88a9002e204202bc7e90fa613ec3e840558732164a005c61d0d5d002611d85d32181001e1ee839e800b01540058009000e001402b82e300b2028a02fc2e119b5017631a831c801f021c007805d16ae05ac5b2405d801e021c02e816702da2e8202ec00f010e01740ae81651741017600780870c2a185c07e805b00ba185430b80fd001e05ac02f818f16fd017e0b5805b167101760f68b6880232e7c0088b3e80b700ec299853101d50046242800c801f021c006839500c6032c046800f17162f540b486fe801f02940469099001e018c0608087017e00341ca852d0a5e0bf405e801103fe0df45ab8b27173e2e945c3855717320c3c24a8b9515520a3c4278f4b214205ba008c0bd00c60304043801101de0df45934011817a029417e808d2132003c043805b00be017400680cd06fa2e7c5c3855717320e1c24a83b1089e1bdc0088b42819b02f4043837d16ad02f605282fd011a4264007808703fe02f41c18b8f0a5e2e7c5d285570c7e283a05ec1ff0706278a052c0a500c50236031808d014b03340438b9b01960e0c5e7408d817a018c06580c1165a10e4046813f07d6029205ec383011902963078615087a12cc264408d80c6032c0608087164e2e2c21e8439010e0bf40778557174a2e640268b5707d602fc00683950c1e1854296852f174612cc24b8aa91062213c77f8223100204ec2c3406380c62c540468b1d1602021c58280a51606057c58d40a5831e110c57e408d9602021c5828b1b02be0292031cb0100c62bfc074808d014a02f40ce8afc817b125c0068387010e2c1402d805f01ae0eb40cf86ed16221a6c14c811116120c341b98b0c814b064c581408d80c62c040468afd014a2c5c0698b0b01de2c2457f80e9010e2c1402e837d10022c3417981a8814b2c74046843d15f9023658d8087160a0314585815f0119018e0318b1701a62c2c04383831609018e0438b0500c62bf40628b0b02b602360a08b0280c72c040318b03032602f2043c0c90186021c8548afd011a029458040bd887a2c72052c43d030e2c72046c0c9010e0aa485482fd163e030c57e80ef161210e458a854f011a013424980a4811b0034296852f007e023443e40a5810e03240618afd21522c0c21e81811639023629b8b06810f0aa406880bf01ee0294026808d01de2fe45e0808701ce2dec05e817f1811039e299852d1fda2ec400683950b6a16a44338b4f040e093443b80ae810f034407b8533055214b47f68bb1014a03bc5e081b1009a00ec046866d01ce016c02e80bf0d4e1ab4348808716be07bc09b830d18120dc45f2408797f200ec0438697169d04de02e80bf061e) (q (ReplayFast.packedGroup 6 0x101c3ed840110f6149417d852b0582193401b8039006a11ac895870d0e0e1c4439c867d0d9614f4174863d11251006200841d103d100601980390801101e01980392192207c200c861081e0c5422a888c85f710642e982fb2192359c222881f080e171443d42fb883208fc0198039006a0bec40f80ad09ea107461b8c670056401a17dc41908d644ac38886cb006600dc17d840110f5106601980390f4a11343ed846b22561c3439c82830b2621ec30e8f73103e0fcc2e48418889b1e94864881f0b92111601980392192207c1f98419081f1bf438583e2880f0b2c7dc4401912600dc01a87f507de1f6c15f848a87df0b2c01d8f3c87c711ac8954207840e0b8c356869101690026004849287c30024435434180120d021c4c00907110a1e004828685cf002417343dd801245620e7c009039d0f5e00488dc879f00248ba43c180120f021e5c00917ad0f1e004847c8787002483843b380123c421d8c0091ebd0eb600490868757002481343a980123f821d1c0091f690e7e0048f32856b002415a439180123aaa1c7c0091e610e1e0048eb886fb0024203437780121002018c00900610216004808486e72ab40878a0a86e3095c1298c488697212c1b3836113990d0e82c90410ed50ce6292871886431404403431d8b8e0e3a182c2cb0b3d0bfe30c847285f7171441f42f98b8a441205ac11d0169001612c800485cb11dc22d42cf8c3e3e12156c61f16690aa630f9028851f187c17f428b8c3e0bea13ec17f226109e62d1840e84ef189c240425b8b9a139a0f4c5ad17d904c630f813082cf424435841018c9a17aa000c123000103a6545800c816b03a40804043809a014c22484f7008607a42878405089643442f280b50f8220d480d836b0ec61e0c39b90bb1142469444140b5808607a4029804d0892143c202844b0bca43440f780b50f76219441687650f0a1ce40b390bb10bd059e2b59025072a10ac73f8818816b014c026844903d2143c20281ef016a013402981ef008611240f4850f080a112c2d985d704b613dc72487870ce218b429381671026163c6a9846910063d4c3e6425b8086014c026844903d2143c202844b0bca20cc39e87870ce207bc27b802300de059c410842b04b618741d0416788aa059a12dc053009a11240f4916d0a1d07a6026805303de096a0f1ce491f9a1fda086c17d1905042e8e18f29205902d6215802300de42ec1d04043808620a413b88a50bd21f1c2d8804d00d2013c0368f6b0f620aec1538ca51a16066c0c18de906f6357a021c2770bca226445285e90f8e1e3443c845504f2392c41d805300a2010c026804f1a4a375c7188cb3021604340f481e307520eac05a8cc284f309dc45285c110f211542f288990bd21f1c2eb804d00a6014442d864d07e6375c7188cb30a9e09f43a385ee84ef013402981ef0892112c202850f04b719540ffc06b00a6013c03786070c163b320f7c5a70b56112a0d4c189033633ea0b3c04d009e349465981830a39045e6208d8708223612089ce55209639fa07dc1350226045c25580fa81b31114862408984ae022206bc0090e9d033606c8f4b07f60a2a05ec6250c5a2b2a052c6290976416a03bc27b04f2375203acca5193e09dc658407388aa0c1478b40718b8608c4153825a80bf002475d8f0080b3187c17c40418c3e0b3c17f403f91f615f425b8a32807b091414d403b86ea3dea00dc31b04bd002e0c4819b19e50026005801b111222a445185710b7e00243e285dd00ea01dc2c5803d00761fa401f87af0d8e0a941bf85f10eaa1be429d805f1bee0b8c66b403f801201c401f8075049a0a9c0e382bb1b3900ee005801b111222a445185710b7e00243e285dd007a00fc0ff82f70f5e0c5c3ff82a70c56414200dc00b0082178c01d80590ba61b1c860825f110a0a9411f85bf101e0d8400d88950ad6408c773401b80b200ec06b87e30ba6430411f880f058201041b0800b110a149412f85bf0b6608bc36382a50bc6192c00d8ed30f0a1e0c1408f150c7211a441b401b80b200ec2e990c10b66002400d86230c5e3d641e1883680b300ec3d6804100b200ec153825e80b3035c01d87e300761eb4020803b00b201c40048075057600f401f81c7198e365416f8d9306ea07ba02cc00b110900ee06b800b008200240398071007600fc03a80590656029415d80bd11021e843ec82a70636376c6c9825918a102f602080bd019a0a9c8448790819b01d4039832b007600fc3ee87a9038e0c6c6cf8257188502f6038800900ea0aec02086590f061cdc039832b06ce189486f87dd0f520c6c0d440a580b20464020836701ae174c36390c1054a08fc15690df0179016602c80a50ba6059a052c28f00ea01dc005858b0c4a035c02085e3001201c415d87f9014a00ec01f85bf0ae236748288c571bca0b74066428f8ff20a943638041054e1e5202cc07500ee002c2c5862501ae010401e803f055a0aa415282a70d8e01643cb87910ae20d8414790e305ba0b7c66842ad8c4a002c020803d0076220440687dd0a4a0d8416091690f021b7473d814321e205dc279884c8553035c052807500ee002c2c586250082178c01e85bf0ae2437c2f8905106c21d543e486f900be14ea06bc0410bc600f401f81ff01ae0bdc18b82a90c4a0ab43fc80a50f2a16fc2b882a720a10ab602083670232) (ReplayFast.packedGroup 6 0x52c050806308ce26b44e089bf08aa13f4315849705a1052e050806308ce2b4c53b8abf134a2b443158f95059617044a8814b2176359c56383b511ed052e2338063134a2b442e084550596194c0a585b308423b1a0a5c2cb1f2a052c2dc8ea508430d241ba824782c60b3a0a5c9510bba0d9405d85bb1d2e091c47b814b054e2b342f9875b0ce245dc54f85010841133e5448a93128e23941dac57105f21d5422642d1934a26b44da89bf05a22642050c06309ea3dcc05090c92176183446389c1136a26fc7b685c311f618ac82d857112421dcc3a2844c866f15e435e87210e5a0a1429a8fae85f31be439b853b0c86071418b805880c7018c30e8f7300c6119c1da82f9066e27e44ef8a03099313f424ec77d1d890be62338063076a2a5412f82f906da25a42ee85c108ce007c19e8ad306f211ac72a87770e4602743a283a70be60a9c488433788ce018c1da857d0b96187447d8336892f11ac76285790e59059e2f291771dca3f4c0178247036e15fc0b3854a876b0dcc15f83b50c5615f424b845515a20fcc235857909fa454a24bc5cb0c3a29dc326846b0af213f411c87211f610ed600f825f08aa2a521d3c23f1ced0dce50a89df08aa280a070c4a708ca08dc070838486270c6c315864485f3018c2be90bb0c3a172c23384f505f21934189823f1cc63dec0a18165057a184c73b826f054a0ac41bf837313be2a544a3831b0c5611ac1b28bdf04710dce2e5861d06e6150c2b4846b22161c8c3908745074e097c50a8fab0af10e9e2e084550bed0dce32683950a820ed4235910b0e421c2c24384bf142e3e7457b431385ae41d482f90f721f60e2c011839506e60fcc326857d05ae11ac18984bf1222097c50b85c908aa0afc20986fd0df63e7477c8af7092e3c0c1c4431388d60fcc7c083950ede121c27b87071df213740a183470b660c4a1b9c9df152a0c6c315846b11f64002189d01921490be62be8ad315a229dc47d8455066e27e2168c4fd102d018e23382f9158e11ac1b98a8915e2018c505831b057e222c2e9823f15b623ec1898aef05a20b4c22a85c104ee0ea457543738142018a17cc06305f2028454a846715a60fcc2e9823f221a1c8c72a8339867a15f217cc52500c6119c2be80a105f20ce453b8a930c9a11ac2b88342867318ac15f85250ba608fc19c8ad10c9a0fcc235910d0cfd0ce62e2862b063615c4837902f08aa1dcc0e2874522a23b0a17cc9f9142a277c23588fb2295028627a8ef106f242ca031c46700c6028417c8ac715a6071c2338ac709ea2afc53b84bf1fb6097439c85fb0ee6399c4fc42f98142018c17c82bf06722bc418d862b09ea2b6c54484bf08d6172418982d115de1154039864504ee2ab43b68aeb0fd63dd48bb43138c5619347b6895f06ca13f43348ebd15d61c8436887370626191c81f83728673149417c864d08d60ce447d831b0c563a0a19cc0630142071c2e3857d063213d454a431988d60fcc1cc8fdb0ed2097439d85110e02104a17cc46b0142018c50581c7142e23ec12e84f513bd09761cc8ef51fb5018e03180a1920a119c47b864d0a4a2444487857108d60d0c468406380c62bc40508a8904ba050c2338ac715de2b6c22a82f907e6418c26d42f989fa2b6a12ecaef1e0639b44af8a0b054e0be2050caf115de170c2338ac70ba219542be860d08d623ec7b6895f0bba0a9c12e80a11cda282c17cc37506f20c6c6ef425d8e461c843a2870b0be6121c087c453072a1afa050c14306722b1a031c467038e02840a1810f0c9a018c12f801f06321954306846b05f23db454a896904621774153825d0e460cf426c425d8b8e071c39c86b7074e164c893825c8633071c0a1810f0ba20be454a40638142050c08783190a4a285415f831b0c5643c4031433989fa3eba18cc57105da1ce43b986f90eaa1ccc77c85c7017641bc501831913be17441fd866b09910c661f98538821f119c5688ad30ae20bb439c877320de27e2050c2d7202e076c7368357202e3c0c2e381c70a4a119c2678ad304be229c4b48a171ff608c42ee82a70e620afc57b9177156a11c431b810f0a0e0ce433f86bb0d9e1c5439c86b7088a1d5c1428313093a14ec12e80a1041a02cc18c8bf30d05133e7368f03038e133c3a4831b06ea0dec6a481752186326a267cf030b8e15c417686f90e721d543b990590993113449944c38e16427c2fd8488866f0afc18d862b0c921914396876b0a321484366818d066d12ce11390312049119e23384b311560f5a259c57d0966453c1eb90db111512ce8b2882907ad12ae153910f0f09079e16081e6894f02047c3449782860cf426d44958bbe176c4b040f589d603d408344938c420d741b3891483f7016416681fa891f189427d8656891b13cc797448b8b3216548d4448388b613ec7b1448188b613ec8b7447d89f6116c32d8ef71dba3efa239c10f1d69117e318845b1dba13ec325846b09ae16642ce865f0e321e0222dc4fb0f0e196c27d8787101218c43a4444f94a225fc17688d8866312fc198444d854e43f2222c64d0dbd103e01b8033081e31143cd8805069a1f3a20ccc6b189e153c639440f806600dc6238c4b092a30e2203c2d306f91006285810f1dd6142c74242fb807200d447d848e85d3225c1748849111a00e486d887b112640b43998e510f160f5c892852a85d3))) (q (ReplayFast.packedGroup 6 0x3960268441088617aa05cc0b901c903160628c92867f38e428b8e3c85ff15c42b5890885d7011463f425584aa14d215cc0c5019630ca13cc3db2179091606f8464846f152c2a0422b86ba0d84494420d8b5216d4216420b8c3e0bc430d420984c603720b3c1670416085c1048dcc8417059c6e2820d1bc1059e1058219042a37220a2d12d065e1a4c375834e803742ec27a801a817b140c2be407188d218bc200402d88d615ea00dc0630c3a42ec016807104be18942be85230e9208fc2e58fa30a063f343c180bd0e6e0de4750801b074e15a40b28f1d06923e0416982fe817b42ec01680710c3a018c2918fa30b9641d47318f7b02a6053c00d82ff078241ca038c02d048a018c0b3857d00e2018c2e5861d048a02f42be816705a21e0c39b8145131e2774413845f07ae29d20a2c6251d4215340518569028a08da038c06300e21e14168407180c6176c3a280710c1a11b205ec24500c602f40b3c3d901c215f40abc8fb045503861b58369124902f6016806301c202741d383791cc6050c7c482450572102c1c184c70afa0d140ab80bd153a20e41eb415791f635f465781831a35038630e85cb0afa038484288fb0f0a1e0c32480710e161cdc8a289d10636260a070c0bd13d629a42818fcd0f0a01c63a2828308aa40f42bb8314805b091430e85cb00c603841ab802d003615f42ed8071017a23ac4f58a691296140c7e685c308aa12aa05ec4ff0e7a18bc2cc878308aa1c5c23989dc80e3176c30e85cb0c4a421447d87850f06192426186b70e8a1c2c39b8579228a3a842ff85691d9207140388983122e22ec2e082791cb901c618d82df119201c4493401b865a097c3a48625017a1cbc3c1870b0e6e45142a6801b132d04d682c8ea1135102f617584ec805b091430e85cb02ce03841ab824500c600b419f8143092a1874296857d068a04d475687850aaa188c7bf80bc826b050c2be834502ae04d211bc98b0636276209ac57d046e04d21a2c46b090504d609a8a72846f15f424a8481017a15543c1873703aa23ec2a6822b00362682115c5030f3d07564fb825f2266253a09ac94114ea274c2cd8a70805b18742e580e106f6405c82f90fb0b1200b403f8b730e11038607083450b96187483a858921ee01ec232905f048a0d1c7c0807b03d103862e5861d20ea43ec016905f21ee3dbc7c082452176055c0af822b0b1207542a2841f01c20e1411b9003064604d47a584cd071518863d383d8899b18e4258441f9ede3e0480885b1219e0e2c31c841a8717143c72643899012470c1ec422b8dde0e1486a822b0a8909161c5836d20ea091485d861d0b9614b4266905f21ee107c1c444cd8a5a3a721c5c36d20ea3b5c12290bb02ca0e2c15883a6871718742e5852d20be43dc87d838b071316ec2f384cd07121622306c2a5013a0e9a1c4c2b31d6d0d161a283470712184c2d9913687133c0c7318388880f0db47b6866b20ea101a2fdcce71a66060c64445ef8bde06540bf819118ed17be075817d02f631f2088c0f7022205ec0c08c8481ef17bc08880f68bdf321c671819d1a7117ae1c983b28bc7122c8b545df87ca1192209c5c10e8a0a0c20985770bdd0dde1bb8ed080bf185c02f45c98e8219622e3c3e5202100d601a90a68b8b11ac198401b80361d22088c17d022116c603f89188b3f11a43f84599896e1cf427f8e7c892f12dc39e84ff0ef11026204849682130424795817b0306322a2abc4f90aad165604184648aaf155c47744f989f213ec27f88e689f323dc27c88ec8b1f18c4316862f13cd161e1ac836113bd125e24b88da8a7b28d427c8a408a0f148429e8aa70a0e2afa2bfc3fb0bca112a2bac72b0a350afe15f863122d50cee27e814922be0cea003c00723020e92094c4690e1e04a22acce7d10110076119801c8a630dc429845578a0a23a22a7c5ab0b4e013402984508a97152c27d84ff1325152e4ce8505132915064d689a509f2266a29ec50922e104de09b825304b2315209bc137189914761b1851c8a73096429ac537050d0aee03e8083057514c66d6825518b9148e3a4836906b6018c52e451d8a3a280a290c5030a0213f454f451d86b6292a210c36906d6244a204c4090841142e2858a4b14060d644ad450b8a1624dc1b389c68a170d841ae892a86cb0d94278c35f06d6273a273c93f06d2248a26ec56b0db5136e67681831919133e4e182bf12ed132614b84330b75125e1b588ae88cf0dac48a442191a20d64459440986c20d7445643378c3e0b2c73442d18a062022143c9050f46233447c89011206176c08c88d507ae23c427d848f0f061e0439b8edb050e395446f4287920a18c486488bf063615320a5c2cd03ad0286204828680e715ac17640638142119c4fc8a1708d602840318f95142a187c7b989df06e6000c47d85c100e6452c13b89ed141628442e5816680c7028403189748143018c05082d113222a547ca82cb0c56052c85d8d531ace16f4267414b81420b4403189911f2a251c1b28a930bba052c54084fd152a18ac165803b08d623ec47285c3054e08c419b84ce85a3052c168825f1f562b9427e8ae508d623ec7a68e550cc22bba168c2d11f2a052c23384210afa115427e877d1d8a205c578403b859643a401d824688430fbc2e0857d08aa0ed44b48911067a177415386731ca90ed622a84c885a3) (q (ReplayFast.packedGroup 6 0x10246368e1504b236f21e0ce0918c6387471485391b650ba620283c7075a13844ab4299819e129c0a881150532190a14ece250a2635fa14cc151019e0e141038425080a138421d843507260eb411e8eca840f05e48098266835f0f0427341338842124c4ba41279a36374c7038cdd040e36ca067c4a702a204541d8863f0cee0b5c1b78697053a10f406d843902660a641e38be106ea06bc86b80cf0a06140451a89ed002e2ad2067c40b078a363c0678e411bfe0ba409343c59b1637f46378e3f1a5238cc6ec8457019e00cc239429d87620dbc2f48405053a11ec1e3845106f2090c1ef869307890a7621a83b10c7e0dbc2f481510cee187c1ba83792176354c8ae85ad0bd617fc14e4419896e27b2174c03308320ba2093c12f024d1a5e06f808e8cf712fc25b894a8cef129c33f8107048a05e231fc4050b2b051c19543db8b1e196a195c3b106dd06c624a8ef68307129c19185950655030615d90108027060c6c8400181820bac0098000830732e40c18d2e80270f6c33d86d7002618fa091c603024606c40c18d6b05ba353a0d8cc9d05ba32aa091cd1105ba340a000c00119e233e467a8cef036204bc33b400187b6048c000867b1ad21b5c0094653949e097c32989b08d2b0f941ef83928143016481a8619014213aa075c37501d501de05b8d7900ed0a86150863b016e0bd2349c1f905391a463068443077e0a740fc83ac8d1b0dbc1c2468b98de38b46df85391c7d1a2609c8ea3064e041a225ce251c42145c6bf41f5880a112c1dd83bf010a0eb412181f48d0f257c4968939023225722c9c5250c9e0b0488385928cff01f40408107072119ce1ea843d1c4119b670a8d730a263862335ce151ae6145c70846618cd6198428985151c6919ae6c48d8f0a22361a17ac15105ea05e2334c23d0061198671b85171c7509ee1ea827b1afd197e50d811913a5107e1b1841e8b0f251c2c38a268bc713ec2f14653a07228347eb45e388d6178a1eac3d5030a060c65843d59a3a062464140cf819e032462a41f583ea0a721e4c00d07aa0f2460f431b8c4a3bb418d8f908c93217c1cc88188c8f07440424449809a014c22445b98c9618b47a88e488b1b29c41cc8ac089b724f4395441f86d624ea1afca5d06be259a114c22917490d9e1ad836709cd04460a4834481ef044407b84db030e107a226d1170759080e4b882028223050c08842958b86113204ac0950529100e2c6809287fb0ff48ce4009809a0022172c40305c90a062ee8280806f00dc35543dd8c720f721e1c5b907850d8669d864706c1190e3218d3b031a061c68e400b9942002c63d8185191d191e0c3818b1905190e4708d8e8c8332a40c18d0e8beb10f40c7404b809617d21a3c5d1068d005661f80150ef518fe68981831959155e818853a89f3155c27c88fe8c7b36a46fd8dff1c0214dc1c5408d9b1e02341c54295852a3a62315c34b0c4f189c52f8359142d189e1a589688c1b3d8486b85ff852640d21c5cf0f1ffa1b8456d41ed871607b22e7c11913e113267698e5700ad115e095811f1a290e762d385ad05350d8665b8d8f030634b217fc25304ae30ea101d03704060b3402c42238446052a16ac5db0b1e40842f942b98b7e170c143414b8296077213fc27f0bfe06040c38cea84ff34dc67f81931b1d07b65a08a86838330f46a38d591aaa14e46b141bf85fe0a1a0cec4c9012d05f60df819c818305f406041bf873a4444686406788ae019a0c7c1ed10dd05f606782b8818b0d84062410d837e0b540e0829c821304240be817b18f50426647818f19e501de2e78109021a3caa03ac07700ea09fc6f445ff9a8a05ec69645fb88860a342b345f79af633ec0c88d34811f023c05745eb8682138c2f545f5808e348213dc27b192d052e145814b05ed09fe13f8dc687670ecc14545ef8c5218ac31389e68bd7055427085eb0c350bae02382ea8b9f042467544838906361a2cdc5cf16f9130e26189c880ef01dc03a458d894204f22c4c3fb21d915ee2d485b704dd15de2d485b704d9152e2d3919e871715c42b78a82823b0e2c08e45458a4a149c57545418b7e0b8e82b905a85c330945d88539162d0b7e16f82e319b20b846d642df85c60b7c16e8ccc8a6b14d415382870ae2231229ac91b0ae2247a171cda519aa0b8c6f944ed856e0e12175c04b05d5047608e8cbb02423302266c5711211130e2b58571141d10060c28d2c837f06fc16a430f91fa21c4143430b801a099c5858bc917b614e45d442138426084410c8dc286130c246fc8d19061a3742184c30b1a1e0c24683430b86160c3c6e540eb880203aa255c39100f60772077c16101dd120e6af85ed1b2111ce1868676808b011c022441f831631d2205c047083d0d86067836081d703ac2f78c870336338a062c0c506c103be077840a88bf05ec0c281871a81110668a818119c90e2e092838a818b034c062441f8096012468240458092011463c42139b52084c70040ef81de0b7c1708d4a88171cd466082dd197d0fa61f4858a824f086413c411d824e049408e8cf48033006405744018bde17ec0c4818518e90f061ad89328187074419382f68183030c64780c1187906a664981a91af50e760c18187194d0e2e095811f19790d867fb8ff5194506766478cf3033a3582061c0c9018630d21a7c5f70b1a17d21a3c39d08c9) (ReplayFast.packedGroup 6 0xe1400080270cc213842718155008a1744173842b052e255205cc603069a297c2b7852a804f42ec013402b88aa0382013c001004e0de4225866109c605541d880b90bd20ac415983cb01ba35e406282b9019e0ccc15a802b134e03bc07283bb0bf61834311903507d215a40e280f515120b8c54a40f588aa045c0c28d2281df160403a81ed08aa38d2015c2b90bd20a9433084e309ee176c01580e5077617ec30686230ad2408c78340cf85620f2c6bc83790cd619841d880ef0b0200ac03a80cf037e07b4301828d08aa0d3418489ce81df0ac42f484e302a219fc34c80e50886137a072c5e921a20efc1d6824303f20a8a015c2a50cc213dc2c0807503da115401540c5840229741ad87488173112c33084e302aa054404c80b91ace0aec06240cf83da0f5422a81a88173112c04c80b9020e0204062c69900ea18ac2b883650d0d02e604c81790796082413282610b7617942c0807503da02e422a82df0c0502e60f6836308aa0b7c2334099883e0d7a013d0bb004e05841c28357000219842718151028613dc33583b1008a17a405c81470142354c08285ad0b7a03bc06280990ad216040fa80b10156269c40487850f0e1d1434e83f50a2e068a055cc6d04ae02aa04cc61f0cc2138c0a385e902c2138433586910c76186c178809900ea033c0f68deb08aa356a062c61f0cc2138c0a385e909c2055427b8287201a03d42b490430b0207d422180e50bd6016431181c5018a0b8c1cc88e281eb198427181470bd21a4400a40ef84be1d24077894d1fae04640e28785144628ac52740a18cd619fc08383a500fe162c0ee80ef01ea049c06780a081eb198427b8287201a149407a857100e903d647588d90b3e233a077c25f0e92253408c88d7146212dc09340eb824e033c6f58582819f0dc428b82fe818b0a1c06288ed122212ec82940c58cb61e1439c8745205a40f447140ab9bd6357200ad00d002902866f581c08133049c00ac1bf002901e673b82671ace08f40ec4075867e3642022c32b0709009e01382f71ace052c03d8390804f00043308179070a0d5c2718151076201d405b8391095601e47e8836f0bd243440868027077e1132013c07d074a3fcc08e807b0b16031433084f70cd63a34013804502ce120c19f8deb037e17b4320825305be09e46dd4027804e406c12f877f0ada194c8ab407580020e1433084e30b29009e80d825f152613545774015867e3632000c0271cc2009c000843d0de10006000837f004e1bc404c8027002a0ffc230802f217617441d08430802b0ec40138001013210d427083ad07fa0ba41ca84230029004e1ea866308320d6c009401587fe10ec2dd822f086a114c86981791af20bac27b82a502a20de40f5916d020e0764303811b0abe0054050807501d5028627b80ab0b1e0f6c3c187370056028200ac1eb02f235e4206824d1f1e005406780eb934e34ac07581231ae1033e3158523092a0d9c0e480b389e21a1a00ac0150157269c3398d7c802b13dc2c781b10f0a1e0c75687450e6e028416a834f0b7e36843438673217e02cc00a40a1a036097c3a48017026a089c5274099800205540a88027076210940b082e9005e0ecc3788429015a1094229843b086a353412181b9037a432c2d885470ac6045405684f7054a0de4055813301de01d44d380ea80eb148c015c2b905a9000601386f1004e01d41ff80010ba210c2000c435087613dc013846308c201d405083ff08a6108c2dd817902a21a241d8838501320002009c4b7146900061c28357072a05e46bc8151028642ec0f5916d020e00ac30382ad10c6046c2b38585081e033c4d3900d07b61e0436e8001003a00fa000c1670002004a067c0cf026e049c143852501ea23ac19088d881eb17bc07a4127824e314c12c8d98826f37d46e7830d1a2d049e12b8253189503d61439053002e235a067c7490572033c5078a0901af176425940cf8bde414c14389c9141618144b74075804e1bc40138161084a02840aa8453076213dc21d843508c20ba46a68243049606f403a807f0d1a0c5c18f83752176162c2b180cf134e19ec1b580ab8ce635fa03ac0ab02c2054408a845307621a3418b837501ae158c06780750cf5033e067862b0bde19143ba86710a3e03ae0c281891901033e6f38db3024e094c70340a182a23bec87780ad04b608f41f2817904ce118c0ec81050c8d009e20284a7019e05cc0ba84e901ea091406f843d010605d40b98d67015e009c6bc80eb014242ec0eb40cf819e129c0a88115080a114c0e1843d087e036c21c83c709ca177c5f08f4b0c161844121855f049e16f409b82a503f638ac0db89a705aa08061b48748836f362c0c28d28826f090c33684a7022a0a6c0db85491f821a5c09b81fb8a060a744d3818d033e33f209bc137201a1a2a0cbc19719c1070e06784a702a2080c80885c706fe020c17481c30cee030416685e9048601640db82a283871014158823d038606dc0fd810702f209942dd85e50401070e11e840521d6041c0bc826304ca070c2dd861908761392101c0cf094e054408a840507620e1414c86770d2e05e485d8d5305de404c8ae85a70b5a41fc17481c304f6080c228855d0781080e6a9907f070a16b40a8869702f2404c17790bb22ba0ba40e182030c3e0ec421a85eb0ab60f0213dc67b04f6002a1e0d0bb0782)))) (q (q (ReplayFast.packedGroup 6 0xbcc00683950a5a15f402387890d0a0cbc09b88fd12f501861bf8008808f0d4c5b44009801205b40b184f509e605a444f8047087a0e3c078818e808f0f84010860f0c2a14b429980370072075c0ed808300fe040c1c7850f0886106a01cc6170a5a0c2c055805902a23aa40138228806f003429690a1061602ac0a88375004e30446128b1f02e62e0a015c151004f14b42978287044e1334483400f8b6e16a4134800d072a14b409a40098c2e14b429980090042003c09f83e102d63d9407290d90702075c055830b05160bcc0a880e2801f0024252800f004214cc2968f6503ae199427a84a10a5e16041c683c9029605bc08b830b0156047c0a88287080603a47a58bb71fd609cc01b40118c2e14b4299816103b5002627b85b70c2e14b42d485330012057c0b5826d09ea13cc1c0828b03b60bcc2be889f061604bc1bd81cb18562d4c5db8b830102304426282530289002600686170a5a14bc299802100120a2c0ed82f30b0205e2004c4f50042185c44f8123051e060c010889f09e613d403083e10c1e18541ba8011011e05942878027001203ca013c1230a5a0c2c06985af0236003401c83950b6e14bc299829f005607f411680471e3201dc342904f024e009c20889e8811f05bc05b800d072a3034047817f03122c920bcc1cb185612145a94093816e024a0b0c123051502ae055800d072a14b4297887302c2300c0f68a8482cf059c600417388220cbc4694167801a14b46188b1d0a722ed20b0c00d175a14dc60141598a0602ea0aac00d0a5a45cc4c3415184a6095c583414b816e100a08fc125023e2cf209ec12502562d1a09cc35302f63aa45af851716c504de0bf8352826b2e1447e888f050d04ce29c8132822f15ec006852d022d04ce5d98517176104be006852d161e2eb412a8c02825b2ff42898c008197021c5c580cb1609049e3748b0480571824015850e824700341ca85a90a6608947d940d3810e2e6c0698b8a824300342968813073220ba08ec00d007219d478c868117362da478f8b04809301241358b9e823700341e883d3184101861578060822f2e145c98b050a722e92024c12f025a2e3a023c049008e2d62086c06f00d21192000c4c70001041e037806d0621038609580e081eb3cbc1bd83cc81e7110c25840e1824204bc67e402b895204f407d4027804e00ac07040c5818a2902075c8f5054e253a06fc6250c6203aa06ace0f01be0352077c62501d718b450740e587d609c2071c8b7118a005c45a40e18b0e142c1b9845514ba0d644b3407780ee14c420440df8a2614446b740dd927a15d206ace130a2e35d2067c7030f0503362df8556819318cc31b8a10817318bc05c405f8bce017a05cc63101710316569801713f103062b88540817f149c2dc4007a202001a05cc62513d502ce2e78ac480f315c4176404580f201146c040af80ea34cc0cf8ce2815700341ca820c814315dc1058266812b185c364828e812312dc048404b809617da048c4bf14d1023e5b48195164d023625f84b7133102064d989a30226263a03cc045012901de7118db11c0a318429c8e1a808b011422f8ced031a339a03ac193033233da025c04b02fe05ec68c404b9a7e0614674404582fe05ec68f40338d2a403a000c0330002141c2878c2e80670d04000402f943a2a0408c89d4804f14748e48a4a802b108c1d740018afa009c000817502e61984017801503d63aa413f402f82e6174c059827e802b024406f84a7048a02dc05783df08a200942d38d53020d00060138001002a198433690bb02f203cc03a802f008a01dc03c825709f2403471d402f80ea05e407986610cda42ec1f283a5074241f40f58f73005e041c75482ad03b2046c09c804b0b16148410980331b1e38ec6e08dff1c820324050404581e60de40718081020e07ac6b38d532162404406085ab008902060408347094d01161ef81591d0100560138661084a19b485d800102c200541bf90d301560bdc046863d008a144c11b82dd1b79005601380b9063e009c3308375002a109485d8001011e07ac23080ad21c241a40468521080102e633080df070a3a7c1b0843f08663d2c0ce814701a902ce6a98ea88157098c11140a185ba09e2047c0df011e359c0c140959a72064468040779bde37b42898d5e80eb31c46368513188101160cb8e3a804f00042874015853a38aa009c94d04bd002e05f8808800300040ba81731cc239c43058f2f00ed0006000866b0cc20ec40aa84e309c2009c18f837f06ea112c009892f217607ac8b685d10c0e10bc215907d001617a417390d1012a159c2c080c500ea005405c836906c6130a005c44b0132430c2bf858100ea002c1ea85ed0351004e85d80010cc219ac0a8815509c2009c1ba844b06fe138c1d880130bd2051c06280a11aa60c9c150907f073a02dc14982f50ab601d407582870ae2233c488835d11b1004e1ba844b06fe0c7c330815109ee19ac1d88099008a102405989a7015602dc00940a1864602bc0508390816718ac1c483670bb61e1418e80b2808b0c5c10390c3002618ac1b386210ae202ca013d0bb008a009c000866109c60ec406785d1019a250a067c379089624bc3358099057607ac8b685d10d3201d4315840902660a242b7834d0a55011601380010cc213840aa815107620e1402285cd039e0dbc12182e6808b) (q (ReplayFast.packedGroup 6 0x4b6312856081e715c407988fb11e5049e035806900da01bc4218845229e2052091d0e7047e0de413781651cc5048643484f7114a189408d8823024213cc4288e5508d612fc39085791e9a220a090c86900a6013485d812103de1952090c88300da01bc2c5805300a2181c2b284d51121046e011806f0235047e12f801f0892048445585db09ee010c08f885707e6047440b8413110d010e27980428243115408fc02300de209c08dcf7307f63fa208bc8fb096e20e2089cee50a1d03c66988441030e05ec69e40ab87e602aa064c0f10a550236056858880ff08ec03f400d8fce0034462811b12fe021c4c789c1022e268c2848f3b0225003612f81171346007c4e0800d0f0a393c23e400d822e268c00f89c1023625fc00d89b3023e263c23585250bb6170c126864d0fc21f940fb87e70e8a0484047891f04620a543a685690ad615cc1fb89b91fa6266404691c10c5e032406e8783001a049438588b0824326cc2ed811b12fe07dc3f385f307ea14d42b5805f1371047e27d881680bf0db402f8f388237046c00f411d89f61c8c3c2814109ad046e4e08117134605241b18344822f097c3f383d712fe13cc0fb89c1003e195408b898f08aa16647258998822f182c83584f7022e0d8c7288808822f194400f84050e561c1c0fb87e71c9613ac4cc81170236263c30e8f371365046e3378453011a39bc00041178fce057400041139f9a25ca00ec1491dc61b8c00e4107842a08642f84087810e3bc41bc9074810f02b42ea80fd047e401c1e180871f4a054c018839b085a044c305810682270e6c2ea842d047e150c1f68e950b35041e21b83fc81fb0b4c0a78f4681f708c4153828081f3187c18283a306ae038a079c82910b6044c44540f18ade15ac52840ed87de006a065cd670ba63e2a052c071152a15f40488501012215f425b84f300e2029453b862908d219340768a890c3a172c2bc872109ae167411c80cb0a9a0cc418387d70e0d03b6314905b01971dac3828eb0814b0244314857d096e13cc4e980cb0eea02944eb862901961dd4234861d0b9615e419887210e5a1c1c26c851b0e0a05ec75a4071812218bc03889dd097203c44e990db13ae276c82d8ff101d903c603889db0122141403889dd0c5e03b43c380cb000501c6048807103ca097a076c73d000501c60488071096e15f2038c0910bb601c2065c4b70195038e0a183448123299c5318a6b0a0629a48e187830122299486d80ed14c10246535809114320d8c5348a630a0615c4071409194d629a4531850323861e0c39b862510260f5c53080ed14ca024482d40ed8e6e1c2c312861d0b961712074c46b01bb13ec06e40e584660b041a6833a81c718947eb80d99fe23a82069c5bf04ed02ae0558edd1e2d032e76e86710e36424c784851a819318bc792850508e21262063c2410cd1011607f82ce80570d940d74019808a00ac00c404786d6011a05dc3630f5502de31889f2815f15a42b788c28157149c2f085a4812f24fc00b8932812b02cc51c403d86da17a401e4005800a082a00ac0050029024e002819c811f00142034087800a0dda041c00501f5020600280d880ff00141274077800a025a03ac0050b75019e002861a80c308ac4e286591269016e01c825e80930a9c142404786d224a201ccad113ea046451e4037806e35b40c58187190100de7c18d8a806b085c7a14019808a0064057845f19cd00ae0c680ae804f12fc3cf402181f204c200cc18100e900462808eee801f18bc064400d88b2019a004d16b0b2e122a002c221000a01bc0068271000a13d40278053020e03b4090821d0a5a003c004400d800a01ac03784d1000a041c03685330a5a00840eb8053009e01ac034806f001a03b427a86490242006410e8117021a003429687890266049a007c2ab01d2221a004c0ed020e014c027852d0a5e20d44418891044e0872002c60f0c2a185c296852f0c120024002800f02da058c0b481e100421b242c08167022e00441bf80c700b23aa42578506802300840b3800d0a5a02ac2be851505c1003e002816900420014004889f09ea05b40b183e10022031c00683950b5214cc2be800f1f66020c2944011819600341ca852d0b5214cc5d3803700723ecc14982051eca308c024885d0239003e00683950a5a0c3c185812d005612b2002c00f07060012007c0050c2e14b4297802102d6227c008830b051e04bc0a8828709ea0e0417988c5118222f426a88b8800b0024002800f00421b2404a837f05e613d40aa81cb02b230c2007c5af0b6a0bf4223889a800b16dc29685a9113e011c13680cb0022003c185812f02a20a1c0138151001a2edc5a98b1f1fd6083c0028125072e00d2023c89f008e008400840478b6e16a413480090b5e16d4023900f084e0f7c05b8450808f16dc2d48269001213d4049400980120e0c00487ef008e018402d861700b2058c75485f480b70184004804705fa1ca4400837905e6072c5d28c11087a062459d404780120e0c00484f70c2e14b429783e1004213d4364858100c2016405d804702da058c7548117015615f411481390396009c07484b5069a287c528879f149d011e30b8059001a0e5437a82f3008e072c08b80ab184a2fbc5db8b53163e021c09e821108220964002877a808f1ca41bc8165008e129430a861701fa016c0c740479002) (ReplayFast.packedGroup 6 0x2a62019c015051e186402085d31aa64324004857d07020dd41bf832904ce09a46bb8165018e00cc02980a5022a11540254053802a0a3c30c85d306fe35dc0208269018e0ca401582670152014c1f386130c3e0ee42518083096100ae00a80c3002a174c6a981d102da0adc1334015802a021c07980090056192c2ed857d01da023c07181c506020194056835701be15543c287830e721d1439b80dd207a025c7a38ea1057a178c53a40e3811e00542e98122815b023c00a80ed01c6019204bc08f0056002400a80ed010e03cc0a18165012e0e9c15280ad01721322032cf7b1cc601940dd815f09d9038e00a85d3011e08fc07e8379074e059480b806e811f005407685d30afa00ac04380f3001203d485984150002023c1ab83790286439c04b81c5206e3b942ed80df0aaa1e143c187390e8a1cdc06e903d0a763a8454340dd83da12047ed8503004e2b1204bc5c10b7e025c1a28a78815b176c02b84c90eaa1d4431686f91ca214ec77b85091dca2b0204bc5c10b7e29ba03fc069028d00ae0318015802a02b4015861d091a0312015c015015a03140048015015a025c2be80e311f601fc1398e4b098e00041bd802b1c49025e03f8273002a02b456984f30c4e392c26389a701b901fe00a80ad0ba6025c569807f12d1025e2be80150012025c529893f229e3e3c51340e389ea13cc563914f14ed025e00a80ad0012038c8a7809709ea13cc53b40e3958e11bc4af40978012005400b914f012e277a056c0e309ea02b400a80090ba615f452f800d152a0b042e0845508d6134c19e915b0eee1c9c04e874b1f8a3e344b440e3815a11ac2698015001242ec52f8af10afa038c54a8f8f12d2285c11a833d0ee1038e269833d102d02b605680bf817e0022056c015015a13d444e40ad802a227404bd0bb0012174c00a80ad1f1e025c2ee808d0cde0e5422981c90ec102fe1da857c806b1d1414185c1082e17cc04e82a51f85005600a80e3006a28fc2be846b001213ec0868a251f1e0d2c22d83451dba050c26b83f1017d043627d85db07e6205c08e805f14a100d6071800d002a468c01a40bf8012176c27a80ad1ed605d42298089834a3f9a01ac57d058200242e9824d06c60b443c287810dba00d453a84f5015a10747b98f8f158a253c29285bf1cf606d40a183f102ea05dc7b58431035606b41f282ad00a500d61b182d10f021b743c287450506140c42a88530582176c22a903d08da16642ac8fe70ad2085c54e84c1097a069c01a86790eba39ec34180891fa60c54565847f017d0056279848d01c6003430e860b0c0e00242be81170a4a16fc0868f8f0de20ffc877892f23420e5483e801508a610ec06b823d1eb2283c2958321155d04362e9800901c613cc246860b0c3a15f40068117021a11542df811b0732035c2cc852b0a1a28ca08dc50308aa16fc00685db06c63bdc3c287810e721d1436e85f3054a101427581431e2608bc89d8268822f176c52883630a060b0477b87810dba045c54384550b32392c55541179f1e3de44b6895c81c7038c246860b09e600242be81170f72009a08bc62501c615f447d80db09e60024378892f234213dc2298001034a2bca086ce4b00e1038e08680e3001215f447d80bd23861d6401387830e6e0c4c04a841d13a50436071857d11f6140c004802711e6261420e899e81c7038c8d186250012176c2be88fb0ac213ec4798977083a25ea071c46b0c4a00242ed864b0afa23ec24785e30f0618043814009801215f2067c8fb090212dc54e40098012033c86484f5010e097c01c892f0de2114c72584f71faa00040d2851f0e561d240098e511f99033e12f8009019e436c0768038819f097c47d8009019e2b0c57780f309e6293c1b18e4b098e0376000837b1c49033e00480cf152629cc06dd17b00e1033e12f88fb00121d2400b809901e6461c009831b12f90266568895309aa07940f8400984be002406d90c9083a3e3c04c80cf08d613f42fe81491f5e26fc4b3872705824462067c8fb08d6193452e897d149e13f4312865b0a4a033a06dc25f11f6002423580db12f22974312802d0902037418b8357083e06948cb40db952617f4511400988d6018c12f8625005a13ec3a48009057a0c0c0718f468127036c049405f87e6115420940238046017a07cc02301f1021e0118086818f008c063400180460002047c023011d03ee011898881e7008c1eb40d380460f3a04fc023078d021601183aa80df008c1d4406d80460e7a035c023070d01a6011837c8063008c018405380460212028c0230609013e2e180fa80870be43aa40378b7e1972011c57d00d2045c01b804f0046114c02184ff08d218bc28c85990e5624f4428404f80d2010c0118453107220ac235862509f6013626d8518806f008c01b804300d210ec27b857d022e114c029805100da01bc86d858b0ac639f40f1403780d215f408b806b0046027c021804d009e140c01b8d29196a0dec0cd8e2680d3034c0ff8f72808701a4029804d0a9e43340698e9500862262069c10d004501a6011806900a60144036806f00862264232843b0ac610742c54043915621e4011845300d201bc452846509ea42ec069888a8047047c08d844900a2008c03780430b96187486d81131d6503668e1862501b1010e08d8449024213dc021812701e6222c42f881d0bb6))) (q (q (ReplayFast.packedGroup 6 0xd67ca806300320b2c2e580ed00620dd402c80bd07121e0476d87851d5a40dc1678c9106f60de41ab861f0bb600d4235805f068a135c2d1803f007a3dcc471403fa192251201ec2a7009202c4084403b81ee03c4049810701c2035419283510dca1b4a01ac8f5129e03ac0ea8231217e044c058817c80633e542ed8f9b006202f40a186570f0a1e0c3c08ead0e2e3b6c7d78047006a27dc0ea801101f62a7201ac7370c3e23ec2a6909f062e0112019c5db01b2195c3c287810e8a3b6c7d788f5052a253a018c62300a202e2015c57d09f611ac2ed800d057e277440b8a08803315f4031864b04be006431284bf005611ac2f1802d01d224f402682bd062e04ac383876b01a23db417d848709123a841e880ff05b6086414587df123a46cc22e402b8e9215f412f84bf00c6189418d8eed13421e0c30f90c90e6e29cc2a68099062e2b0c16785cb01fe427a014c571008640f2012c5bf003e037c81e805713ba2a3415285c90e3e25140ef803c801f018c023800e803314242818aba802b0b2c145849b02b5003e47d8948801342143c28739003625ac4f885bf00f215c486f88cb229214ea003c6310c96178c181802c800b174c00a8d53006605b47c680152192009400281d3038a00ac01885d31aa600cc0b6800702c643a40819187001215f400c86250082003a012c015000a074c0e2802b006200242ed80330206174c6a9816d00520214152800702c643a48c3857d004a11b404a874507e60472015c02b000900a60028029005700542e98d530066058c87490c9113a15f400485c1002a074c0e285d31aa600cc0b190e9230e00ea014c033002a001417881d3038a174c6a9816d000e058c8748103230e432430f80090bb600c423b80670c4618e42be800f004a021a007c1ed003223ec06c80c1001d00664ee8a87144a0b1c030400f89f60252002c5d3002a354c019816d000e099c002837f2069001e11e9112800b00542e98d530066058c874810302da041407f802b230e43240048069006a00640148005045e00fc025800f000e00c40e2826700a60edc035405380d20e4c30c8052806300c42be405384ce0dfc02c40078012005486480190066040c0348029000a174c6a9802b02da00d42d9803f0096461c07f816321d208bc00780710b820a4400380a109ee0a942be845505a9012e17283bd074a457403e81e8801f003c0258abf00a62b6a01fc61f03a639aa007c00f0d6600fa007c00f0a7a290440b8a52801f17042a2864f00ba003c02989f880bb2b1c5568aeb0156257a007c2c70c9e014c54f8399001e04a2029c1010e1a210201fc9df151229dc5138a8f128e0b1c326856b00b9001600a85d31aa600cc0b6918721920024065826f00ea0a940e281d3000a175c036857d006202942e0846d0ea63b6c0328ac707163952018c0150ba6354c019816321d2461c864800900e201fc02940198ba60054019810300d2354c0b190e902d205b40188085013632441b78081003100d604780c700dd00ce00a91872192002401982cf05ee07140e98035007e01c4029807f0af9023e2f2833480ff170422a85991fb60c6439989e114523944124405380e215f422a85db0b322a6438989e4807f00d400a803305ee074c00485d31aa6461c86480a5007e2b1c56d8aad07163c5c22a80e6807f002400a90c90ba6354c8c3803305ee071401a80a50b820b3c0328052806b005401982f7039a0aa48648035007e277c047863500fd023e00a90c9006a461c01f8a7708d6193401982f703a62a2400485bf0a4a0a2c15e81cd038a0aa433e87330a7615ac03fc041151d00fe2be8015219200d48c3800900660b3c14582f703a600fc32582bd038a01844e985e30c4a2772030c5bf0c9618c42f18a1b04921e1439c853b0a7e15a42b58fd30b1900fe50f89d714de11ac3924035801200548c385d300660b3c17b81d3007e176c030807f08aa023c4f884fb07e6120424e811d006a0d2a047c009002a461c01982cf05ee074c01f85db00c201fc31880878ac2025203fcab72346290a030c009007e005401982f7039a071416782a90ba6461c012857c808301fc8bb402588aa176c2e08fdb07320c6406687330e761be42b58e510e021d5418a846d013a0a940128fc30a9601841ee80b71da500fe00485c1002a00cc17b81d3038a0b3c8c3857d0077010418c80c4806700542e98d53006607140e981cd037600fc01d8087011e00242e083170ba600548c3861f0afa01041bf802500da019c311902f06322b4a047c3170ba600548c3861f001215f41bf802500da019c311863908aa176c2e08561012a40bc1cc80d7159500960148025014e0212043c009002a174c6a98033007e00ec0e981bb039a07148c390c90c3e021c047806d08ee11e4053837f0109023e18b80670c4615f4047802d13ba06cc512408f812a40bc53a4087802a020e864889c807f00548c38507007d0196359831904ba12dc54f40538a4a292c5018aa70aa23f6c3278637058e441a020c015230e2b1c05f8af0807f00548c3850f0ba600546a984c70066074c0e2918721920b5c004824d0afa029401d838106ea0ca42e08053134e00fc2ed80b91e0e01940598785008242aa032c0b91d9d014e66f8e171b16389c1aa8125028a1b9c6a1868f1fa202d4694404b80e22a02020c4b70732) (ReplayFast.packedGroup 6 0x2c017800f000e189400880310222133c00c40118002002c06d400f86d20d8c4e1400b8016002400080150006001c006c8fb0e920c6c008400b8012000c00481570001001e00a80090006001c00589790011002e004800102ae002a003c00b0002187c0048625000e13cc86d86550b5616f4006802709ee13fc04f84e5059a11d40148a2c801b001c2798009139623ec72584c7004205c4518400780160004004800d139600e427d8625000e3422006c00b21920004004800f004e00342d0400f8002176c0968008801743240008009001e23ec009800b1435004e06d8000801f4324000807100121894011917b00610036000805b143627142ed8455001a1e1400e400d8b8200040048745015e0fd2005c62509f60064235802d057a24f418b828b0e0e411a002c8fb063500060008063002500060008009000a000403180090afa453c3b040058afa436c1da806301890006031889d000200140048f730c3a2bbc00b8024800b00040318a53083a289a000c0630002289c031800514824324007400580c613bc52e80051c9628d2002c0090c52018c10d898109de292c25d80c120a6071c1ca808d11b500060318001000a432400780c4800b018c44e400189e600240008005002e46844f640059c960242000c06301060024314864f11f611a40008a9313220b0424f400189e6124400084690012005c31480050ba20ffc730815d086225d446883950b25002600f8009001a018c52f90db15e214940058ab50642285a006c00909e6392c0048005001a005446c88eb21b60a1c292801f0642233a006c01f001a140c00d400d802a02ec12f800b01723b4c3c3869d0f021b7400484f3043639840068143000240e40d28a330342273200dc00909e60054005825f0bb6007c03884550176007c0448000801745ec004c00b003600241b180348013006c0058009006620f400f846b003613ec12f85db00160024864800d057e0d8c4e6403384be006c2ed800b003e170422a83f3023a0a0c3a29135207a11b410b8033011609d4128905480670fcc08e85c10bb611142fc85608037007c004801a8017002400f800b0037297c5698005122200cc54a801b142d00ce27a90c92176003c578400b8012097c0058037006a29d400284f5219223d485d800d158a0d3426e86db03ce00ca01bc00504be007c27d88090f0a1ce401b803b144a13d486490bb089d00de00f825f0076289401b84f509223df40d280008077044400f40378ad2289451984f51fa642ec064400b803e120412f801f08aa17042ed8035000a23d411983391012002c3c287870ad20a0c3a2867108da14640678fd3159600dc5628f1d072a0c5412b900b13ed00d60048a3e806715a442340318cbe29d2015ca07004b282c012801513920d8c4b78005050e18145044025a192275c00282b913f6115424b89e5002a2724504862504ee008c502850d13e1008e23584fb127a1dac38388fb002e00b475080190912086416082c9202900762818e8480370d6c00e40198c9a178a00ac0f30011004600b897c801f134c0048011001e297423585250c9a297c2b88343139d004600780631301003e00789c1002e25d2007c57d000a0394488801711a100262be801900c6005400d801111f6008c0048f6d057a003c4b5899f06d2154a007c8fb001e140c479400f863627c2004c01b0032018c023800f00120c6c4cf402391f618942ed864b08d6142424785e3009a03a406c88f30f0a1e0c3c08601057a17b47568edb0e063db47d7827d1235004600a801b00c600642ed864b067a003401586570f0a1e0c3c087391d5a1d143858edb002211ac2f183e31f5e135c15f82bd058a0b0c0a183f707f23db41a483d90ffa24c4504823f0cce233c35a82950eae01cc2b981f28023018c00c85db067a00ac32b87850e8a1d0c39c8015001a006c562801100462b2c2b58073004a3e3c47a4023800a23d402a802314e9004600a801b158a018c00c85db067a00ac32b87830e2e1e143a1894f13ee0dac836801115962a7431c8031000a23d2018c5e5009d00ae00a8063003218c44fb80630c5a18c400d8031141e00ac011c5d1004500c6031863107b202e4077814d0689005603182cb006a00543118631017203e44fb4015806a3e540318019067a0e243c08edb0f0a1ce41ec80310596176c019803d08d60d1426584d70286164480b8f9b21d20d2400a85ad0b660de41ba837b192201640e281d700f601dc01d8109007e0a9c0df853b050d00ee0318f95006a0f64019803d068a050c80b90e900620b2c7cd837500b2075c7b2801519220dec1a485b30b5a087c00c833d07121e0476d846b09ae16443c2874505ae176c1968113007500f67ca8063003200d419e83890f061c5c3c2874300622b144fb894f20da00445658a9d01f60dd401a8031158a00647ca8063067a0e243c28743129e27dc8368acb0f061c5c0088a9d0c3e0b2c12380d2806700d47ca806300320cf41c487851d5a0f641658d671aa60cdc85885a702860dd41bd83450066016400081d50ad240dc7cf403580623e540318019007a1e0c3128034807b1894769813b008d00d647d870b0e6e416c750854d014615a418b82cf01fe122488e846b15323f4c56040319f2a187c03180190b9603b40188375059e03fc05e83890f0600d431288fb213d)) (q (ReplayFast.packedGroup 1 0x140c0068f07000a04641b1802b0216043c80e40058c4a1e0c39b800512f623ec82d400585b20012006c00d0005001600180050055002e0048001002a) (ReplayFast.packedGroup 0 0xa800700120004312800b0ba23dcc27a80030c3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24702 : (runProg 6 (evenMask 217) (s24702,get4 s24702 0) p24702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h46 h58 h62 h64 h78 h91 h94 h96 h103 h106 h124 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s24702 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4368 u91 91) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z968 u91 91),(R (R (R Z5491 u91 91) u112 112) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1907 117),(R Z6558 u94 94),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2927 57),(R Z7728 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4678 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,(R (R Z5692 u112 112) u127 127),Z1151,Z1151⟩,⟨(R u42 Z2140 42),Z6912,(R u42 Z2140 42),(R u42 Z2140 42)⟩,Z3373⟩,⟨⟨(R Z461 u14 14),(R Z5179 u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1340 u94 94),Z5962,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u15 Z2408 15),Z7199,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3677⟩,⟨⟨(R u15 Z709 15),(R Z5339 u127 127),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6282,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R Z2713 u120 120) u124 124),Z7458,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),Z5527,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1961,Z6654,Z1961,Z1961⟩,⟨(R u121 Z2981 121),(R Z7783 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4712 u120 120) u124 124),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1180,(R Z5796 u112 112),Z1180,Z1180⟩,⟨Z2220,Z6973,Z2220,Z2220⟩,Z3471⟩,⟨⟨(R u4 Z554 4),(R Z5207 u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1415 u32 32),Z6030,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7274 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R u15 Z728 15),(R Z5393 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1762 u106 106),(R Z6334 u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2734 53),Z7513,(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z4166⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4623 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5565 u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2018 103),(R Z6789 u46 46),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7849 u46 46),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z5083,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z5823,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2255 42),Z7071,(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3546⟩,⟨⟨(R u68 Z592 68),Z5250,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1487,Z6114,Z1487,Z1487⟩,⟨Z2602,Z7367,Z2602,Z2602⟩,Z3787⟩,⟨⟨(R u65 Z854 65),(R (R Z5416 u124 124) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,Z6426,Z1805,Z1805⟩,⟨(R u53 Z2756 53),(R Z7561 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4653 u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1105,Z5672,Z1105,Z1105⟩,⟨(R u103 Z2057 103),Z6850,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3317⟩,⟨⟨(R u68 Z378 68),(R Z5134 u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1302,(R (R Z5846 u112 112) u127 127),Z1302,Z1302⟩,⟨Z2334,(R Z7167 u46 46),Z2334,Z2334⟩,Z3595⟩,⟨⟨(R u78 Z683 78),(R Z5303 u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1568,Z6213,Z1568,Z1568⟩,⟨Z2661,Z7431,Z2661,Z2661⟩,Z3837⟩,⟨⟨Z922,(R Z5473 u91 91),Z922,Z922⟩,⟨(R u68 Z1853 68),Z6498,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2819 53),Z7641,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4301 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4395 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z976 4),(R (R Z5496 u91 91) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1914 117),Z6578,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2932 121),(R (R Z7737 u46 46) u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4690 u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1156,(R Z5697 u127 127),Z1156,Z1156⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z6923,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,Z3384⟩,⟨⟨Z493,(R Z5184 u124 124),Z493,Z493⟩,⟨Z1346,Z5978,Z1346,Z1346⟩,⟨(R u15 Z2417 15),Z7229,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3708⟩,⟨⟨(R u15 Z713 15),Z5357,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1689 65),Z6301,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7479 u46 46),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4512 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),Z5551,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1966,Z6678,Z1966,Z1966⟩,⟨(R u57 Z3002 57),Z7789,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4726 u124 124) u127 127),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1203 u32 32),Z5802,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2233,Z6986,Z2233,Z2233⟩,Z3489⟩,⟨⟨(R u4 Z561 4),(R Z5214 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1432 96),Z6046,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7284,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3756⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5399 u112 112) u120 120),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1773,Z6354,Z1773,Z1773⟩,⟨(R u117 Z2738 117),(R Z7518 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4629,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5569 u112 112) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2025 103),Z6800,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u4 Z345 4),(R Z5093 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1254 57),(R Z5828 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z7085 u94 94),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3566⟩,⟨⟨(R u15 Z615 15),(R Z5278 u112 112),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6130 u94 94),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2610,Z7400,Z2610,Z2610⟩,Z3803⟩,⟨⟨Z885,(R Z5425 u91 91),Z885,Z885⟩,⟨(R u4 Z1822 4),(R Z6454 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2763 53),Z7576,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4258⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4660 u112 112) u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1124 u94 94),(R Z5677 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6861,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,Z3327⟩,⟨⟨(R u1 Z389 1),(R Z5158 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1312 u58 58),(R Z5853 u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2345 u125 125),Z7182,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3602⟩,⟨⟨(R u78 Z691 78),(R (R Z5311 u124 124) u127 127),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u15 Z1572 15),Z6234,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2666,Z7437,Z2666,Z2666⟩,Z3854⟩,⟨⟨Z930,(R (R Z5477 u91 91) u120 120),Z930,Z930⟩,⟨(R u68 Z1860 68),Z6514,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7656 u46 46),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,(R Z4310 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4418 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R (R Z5502 u91 91) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1937,Z6594,Z1937,Z1937⟩,⟨(R u121 Z2937 121),(R (R Z7755 u46 46) u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4696 u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1165,(R (R Z5702 u120 120) u124 124),Z1165,Z1165⟩,⟨Z2189,Z6937,Z2189,Z2189⟩,Z3417⟩,⟨⟨Z517,(R (R Z5191 u124 124) u127 127),Z517,Z517⟩,⟨Z1363,Z5994,Z1363,Z1363⟩,⟨Z2459,Z7243,Z2459,Z2459⟩,Z3715⟩,⟨⟨(R u15 Z717 15),(R Z5362 u127 127),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1700 65),(R Z6309 u94 94),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2724 53),(R Z7484 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z4126⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4602,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R Z5555 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1975,Z6702,Z1975,Z1975⟩,⟨(R u57 Z3012 57),(R Z7819 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z281,(R Z5066 u112 112),Z281,Z281⟩,⟨(R u96 Z1210 96),(R (R Z5811 u120 120) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2239,(R Z7005 u46 46),Z2239,Z2239⟩,Z3498⟩,⟨⟨(R u68 Z574 68),(R (R Z5219 u91 91) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1453,Z6070,Z1453,Z1453⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7296,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3763⟩,⟨⟨(R u1 Z814 1),(R Z5404 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,Z6378,Z1789,Z1789⟩,⟨(R u117 Z2744 117),Z7533,(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4188 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4636 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1079,(R Z5574 u124 124),Z1079,Z1079⟩,⟨(R u103 Z2029 103),Z6818,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u128 (R u126 Z3196 126) 128)⟩,⟨⟨(R u4 Z352 4),(R (R Z5101 u91 91) u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),(R (R Z5834 u120 120) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z7093,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3575⟩,⟨⟨(R u78 Z632 78),(R Z5291 u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),Z6150,(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨Z2634,(R Z7407 u46 46),Z2634,Z2634⟩,Z3826⟩,⟨⟨Z901,(R Z5445 u91 91),Z901,Z901⟩,⟨(R u4 Z1831 4),Z6473,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u126 (R u117 Z2787 117) 126),Z7599,(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩,Z4282⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4664 u112 112) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1128 u94 94),Z5682,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2095 57),(R Z6878 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3337⟩,⟨⟨(R u65 Z415 65),Z5166,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R (R Z5861 u124 124) u127 127),Z1322,Z1322⟩,⟨(R u78 Z2383 78),Z7189,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3642⟩,⟨⟨(R u78 Z700 78),(R (R Z5323 u91 91) u120 120),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 Z1637 96),Z6250,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2677,(R Z7448 u94 94),Z2677,Z2677⟩,Z3861⟩,⟨⟨Z940,(R Z5482 u91 91),Z940,Z940⟩,⟨Z1871,(R Z6533 u94 94),Z1871,Z1871⟩,⟨(R Z2881 u64 64),(R Z7689 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4344 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4488 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),Z5523,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1949 u46 46),(R Z6614 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2944 121),(R (R Z7763 u46 46) u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4708 u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1172,Z5790,Z1172,Z1172⟩,⟨Z2210,Z6943,Z2210,Z2210⟩,Z3427⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5201 u112 112),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1397,Z6010,Z1397,Z1397⟩,⟨(R (R Z2475 u46 46) u64 64),Z7259,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3721⟩,⟨⟨(R u15 Z721 15),(R Z5387 u124 124),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u42 Z1729 42),Z6322,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2728 53),Z7507,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z4142⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4612 u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1043 53),Z5560,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2010 103),Z6750,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u121 Z3039 121),(R Z7838 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u103 Z317 103),Z5076,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u96 Z1222 96),(R Z5818 u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u42 Z2245 42),(R Z7032 u46 46),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3536⟩,⟨⟨(R u68 Z586 68),Z5229,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1471,(R Z6086 u46 46),Z1471,Z1471⟩,⟨(R Z2581 u58 58),Z7304,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3780⟩,⟨⟨(R u65 Z843 65),(R Z5409 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1793,Z6402,Z1793,Z1793⟩,⟨(R u117 Z2751 117),Z7544,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4646 u127 127),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1093,(R Z5580 u127 127),Z1093,Z1093⟩,⟨Z2050,Z6831,Z2050,Z2050⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z366 68),(R Z5112 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1290,(R (R Z5840 u112 112) u124 124),Z1290,Z1290⟩,⟨(R Z2318 u46 46),(R Z7131 u94 94),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3586⟩,⟨⟨(R Z651 u79 79),(R (R Z5295 u112 112) u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1564,Z6182,Z1564,Z1564⟩,⟨Z2646,Z7426,Z2646,Z2646⟩,Z3830⟩,⟨⟨Z914,(R Z5449 u91 91),Z914,Z914⟩,⟨(R u4 Z1837 4),Z6482,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2807 53),Z7624,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4290⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4672 u112 112) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R Z5687 u112 112),Z1135,Z1135⟩,⟨(R u121 Z2125 121),Z6904,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3353⟩,⟨⟨(R u65 Z427 65),(R Z5172 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1336 u94 94),(R (R (R Z5870 u120 120) u124 124) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2402,Z7195,Z2402,Z2402⟩,Z3651⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5333 u112 112),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6266,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2684,Z7454,Z2684,Z2684⟩,Z3868⟩,⟨⟨Z956,(R (R Z5487 u91 91) u127 127),Z956,Z956⟩,⟨(R u53 Z1891 53),(R Z6546 u94 94),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2920 57),Z7699,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4354 u91 91) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4376,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z969 u91 91),(R (R (R Z5493 u91 91) u112 112) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6562 u94 94),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u57 Z2928 57),(R Z7733 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4680 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1152,Z5693,Z1152,Z1152⟩,⟨(R u42 Z2145 42),(R Z6913 u46 46),(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3375⟩,⟨⟨(R u78 Z472 78),(R Z5180 u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1342,Z5966,Z1342,Z1342⟩,⟨(R u15 Z2411 15),Z7210,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3691⟩,⟨⟨(R u15 Z710 15),Z5354,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6286,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R Z2714 u120 120) u124 124),Z7459,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4500 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),(R Z5528 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1962,Z6662,Z1962,Z1962⟩,⟨Z2999,Z7785,Z2999,Z2999⟩⟩,⟨⟨Z251,(R (R Z4718 u120 120) u127 127),Z251,Z251⟩,⟨Z1181,(R (R Z5798 u112 112) u120 120),Z1181,Z1181⟩,⟨Z2221,Z6976,Z2221,Z2221⟩,Z3472⟩,⟨⟨(R u4 Z555 4),(R Z5208 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1419 u32 32),Z6034,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2507,Z7278,Z2507,Z2507⟩,Z3738⟩,⟨⟨(R u15 Z729 15),(R Z5394 u124 124),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1763 u106 106),Z6338,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2735 53),Z7514,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z4168⟩⟩,⟨⟨⟨Z88,(R Z4624 u112 112),Z88,Z88⟩,⟨(R u117 Z1062 117),(R Z5566 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2021 103),Z6795,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u4 Z339 4),(R Z5084 u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1244 57),(R Z5824 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u42 Z2256 42),(R Z7072 u94 94),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3547⟩,⟨⟨Z599,(R Z5251 u112 112),Z599,Z599⟩,⟨(R (R Z1495 u94 94) u125 125),Z6118,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2607,Z7389,Z2607,Z2607⟩,Z3789⟩,⟨⟨Z859,(R Z5419 u91 91),Z859,Z859⟩,⟨(R u103 Z1808 103),Z6429,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2757 53),(R Z7562 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4655 u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1114,(R Z5673 u112 112),Z1114,Z1114⟩,⟨(R u103 Z2060 103),Z6851,(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3321⟩,⟨⟨(R u68 Z379 68),(R Z5135 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1305,(R (R (R Z5847 u112 112) u120 120) u124 124),Z1305,Z1305⟩,⟨Z2336,Z7173,Z2336,Z2336⟩,Z3596⟩,⟨⟨(R u78 Z685 78),(R Z5306 u127 127),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u15 Z1569 15),Z6214,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2662,Z7432,Z2662,Z2662⟩,Z3839⟩,⟨⟨Z924,(R (R Z5474 u91 91) u112 112),Z924,Z924⟩,⟨(R u68 Z1854 68),Z6502,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2821 53),(R Z7644 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4302 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4398,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z978 4),(R (R Z5498 u91 91) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1917 117),Z6581,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2933 121),(R (R Z7744 u46 46) u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4692 u127 127),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1158,(R Z5698 u120 120),Z1158,Z1158⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z6928 u46 46),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3412⟩,⟨⟨(R u15 Z500 15),(R Z5186 u127 127),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1347,Z5982,Z1347,Z1347⟩,⟨(R u15 Z2420 15),(R Z7234 u46 46),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3710⟩,⟨⟨(R u15 Z714 15),Z5358,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1692 65),Z6302,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2718 u120 120) u124 124),Z7480,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3954⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4592,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R Z5552 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1971,Z6682,Z1971,Z1971⟩,⟨(R u57 Z3003 57),(R Z7791 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4728 u124 124) u127 127),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1205,(R Z5804 u124 124),Z1205,Z1205⟩,⟨Z2234,Z6987,Z2234,Z2234⟩,Z3491⟩,⟨⟨(R u4 Z563 4),(R (R Z5215 u91 91) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6050,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7285,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3758⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z5400 u112 112) u124 124),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1779,Z6358,Z1779,Z1779⟩,⟨(R u117 Z2740 117),(R Z7523 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4633 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1070,(R (R Z5571 u112 112) u127 127),Z1070,Z1070⟩,⟨(R u103 Z2026 103),Z6801,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z346 4),(R Z5094 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),(R Z5829 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z7087,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3570⟩,⟨⟨Z618,(R Z5282 u124 124),Z618,Z618⟩,⟨(R Z1499 u125 125),Z6134,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2611,(R Z7401 u94 94),Z2611,Z2611⟩,Z3806⟩,⟨⟨Z888,(R (R Z5427 u91 91) u120 120),Z888,Z888⟩,⟨(R u4 Z1825 4),Z6457,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u126 (R u117 Z2784 117) 126),Z7582,(R u126 (R u117 Z2784 117) 126),(R u126 (R u117 Z2784 117) 126)⟩,Z4266⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4661 u112 112) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1125,(R Z5679 u127 127),Z1125,Z1125⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6865 u46 46),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,Z3331⟩,⟨⟨(R u1 Z392 1),(R Z5162 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1313 u58 58),(R Z5856 u127 127),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R Z2346 u125 125),(R Z7184 u46 46),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3603⟩,⟨⟨(R u78 Z693 78),(R Z5319 u91 91),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u15 Z1573 15),Z6238,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2667,Z7439,Z2667,Z2667⟩,Z3858⟩,⟨⟨Z932,(R (R Z5478 u91 91) u124 124),Z932,Z932⟩,⟨(R u68 Z1862 68),(R Z6517 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2865,(R Z7674 u46 46),Z2865,Z2865⟩,(R (R Z4341 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4480,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z986 4),(R (R (R Z5503 u91 91) u120 120) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1945 u46 46),Z6602,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2938 121),(R Z7756 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4697 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1166,(R (R Z5704 u120 120) u127 127),Z1166,Z1166⟩,⟨Z2194,Z6940,Z2194,Z2194⟩,Z3418⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5193 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1364,Z5998,Z1364,Z1364⟩,⟨Z2461,(R Z7244 u46 46),Z2461,Z2461⟩,Z3716⟩,⟨⟨(R u15 Z718 15),Z5382,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1706,(R Z6310 u94 94),Z1706,Z1706⟩,⟨(R u53 Z2725 53),Z7501,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z4127⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4604,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5556 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2007 103),Z6716,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z3013 57),Z7824,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z289 15),(R Z5072 u127 127),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1213 96),(R (R Z5813 u120 120) u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2241,(R Z7023 u46 46),Z2241,Z2241⟩,Z3501⟩,⟨⟨(R u68 Z577 68),(R (R Z5221 u91 91) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1464,Z6074,Z1464,Z1464⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7298,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3775⟩,⟨⟨(R u1 Z817 1),(R Z5405 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1790 u39 39),Z6382,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2745 117),Z7534,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z4190⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4637 u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,(R Z5576 u127 127),Z1087,Z1087⟩,⟨Z2030,Z6824,Z2030,Z2030⟩,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨(R u4 Z353 4),Z5103,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),(R (R Z5836 u124 124) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z7120,Z2295,Z2295⟩,Z3582⟩,⟨⟨(R u78 Z633 78),(R Z5292 u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),Z6162,(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨Z2635,Z7414,Z2635,Z2635⟩,Z3827⟩,⟨⟨Z908,(R Z5446 u91 91),Z908,Z908⟩,⟨(R u4 Z1833 4),Z6474,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u126 (R u117 Z2788 117) 126),Z7600,(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4669 u112 112) u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1129,(R Z5683 u120 120),Z1129,Z1129⟩,⟨(R u57 Z2097 57),(R Z6879 u46 46),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3341⟩,⟨⟨(R u65 Z418 65),(R Z5168 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,(R (R Z5863 u120 120) u124 124),Z1328,Z1328⟩,⟨(R u126 (R u78 Z2384 78) 126),Z7190,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3644⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5324 u91 91) u124 124),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 Z1638 96),(R Z6254 u94 94),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2679,(R (R Z7449 u46 46) u94 94),Z2679,Z2679⟩,Z3862⟩,⟨⟨Z941,(R Z5483 u91 91),Z941,Z941⟩,⟨(R u53 Z1879 53),(R Z6534 u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2883 u64 64),(R Z7691 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4346 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4490,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z5524,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1950 u46 46),Z6618,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R u121 Z2945 121) u125 125),Z7770,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z225,(R (R Z4709 u120 120) u124 124),Z225,Z225⟩,⟨Z1177,(R Z5792 u120 120),Z1177,Z1177⟩,⟨Z2212,Z6948,Z2212,Z2212⟩,Z3430⟩,⟨⟨Z546,Z5202,Z546,Z546⟩,⟨Z1398,(R Z6014 u46 46),Z1398,Z1398⟩,⟨(R (R Z2477 u46 46) u64 64),Z7260,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3722⟩,⟨⟨(R u15 Z722 15),(R Z5389 u127 127),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1744,Z6326,Z1744,Z1744⟩,⟨(R u53 Z2729 53),Z7509,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z4153⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4620 u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),Z5561,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2011 103),Z6779,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z7843 u46 46),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u103 Z323 103),Z5079,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R Z1231 u120 120),(R (R Z5819 u112 112) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2248,Z7038,Z2248,Z2248⟩,Z3538⟩,⟨⟨(R u68 Z587 68),(R Z5231 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1472,Z6094,Z1472,Z1472⟩,⟨(R Z2582 u58 58),Z7309,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3782⟩,⟨⟨(R u65 Z845 65),(R Z5411 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1797 103),Z6406,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7552,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4648 u127 127),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1098,(R (R Z5581 u120 120) u124 124),Z1098,Z1098⟩,⟨(R Z2052 u39 39),(R Z6840 u94 94),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z367 68),(R Z5114 u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1291,(R (R Z5842 u112 112) u127 127),Z1291,Z1291⟩,⟨(R Z2319 u46 46),(R Z7135 u94 94),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3589⟩,⟨⟨(R u78 Z679 78),(R (R Z5297 u112 112) u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u15 Z1565 15),Z6186,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2648,Z7428,Z2648,Z2648⟩,Z3831⟩,⟨⟨Z915,(R (R Z5450 u91 91) u120 120),Z915,Z915⟩,⟨(R u4 Z1838 4),Z6486,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2808 53),(R Z7633 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4293⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4673,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,(R Z5688 u112 112),Z1137,Z1137⟩,⟨(R u121 Z2126 121),Z6905,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3355⟩,⟨⟨(R u65 Z428 65),(R (R Z5174 u112 112) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1337 u94 94),Z5923,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2404,Z7196,Z2404,Z2404⟩,Z3671⟩,⟨⟨(R u15 Z706 15),Z5334,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6270,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2690,Z7455,Z2690,Z2690⟩,Z3875⟩,⟨⟨(R Z964 u91 91),(R (R Z5488 u91 91) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6549 u94 94),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u57 Z2921 57),(R Z7708 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4358 u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4385,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,(R Z5494 u91 91),Z970,Z970⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6570,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z7735 u94 94),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4682 u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1153,(R Z5694 u120 120),Z1153,Z1153⟩,⟨(R u42 Z2151 42),Z6914,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3376⟩,⟨⟨(R u78 Z478 78),(R Z5182 u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1343,Z5970,Z1343,Z1343⟩,⟨Z2413,Z7220,Z2413,Z2413⟩,Z3692⟩,⟨⟨(R u15 Z711 15),Z5355,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6294,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2715 u120 120),(R Z7464 u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4502 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R Z5529 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1963,Z6666,Z1963,Z1963⟩,⟨(R u57 Z3000 57),(R Z7787 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4720 u120 120) u127 127),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1182,(R (R Z5799 u112 112) u124 124),Z1182,Z1182⟩,⟨Z2222,(R Z6978 u46 46),Z2222,Z2222⟩,Z3479⟩,⟨⟨(R u4 Z557 4),(R Z5210 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1420 u32 32),Z6038,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7279 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3739⟩,⟨⟨Z758,(R Z5396 u127 127),Z758,Z758⟩,⟨(R Z1764 u106 106),Z6342,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2736 53),Z7516,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z4169⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4626,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5567 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2023 103),(R Z6796 u94 94),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R u4 Z340 4),(R Z5085 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1245 57),(R Z5825 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2261,Z7073,Z2261,Z2261⟩,Z3548⟩,⟨⟨(R u15 Z611 15),(R Z5255 u124 124),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6122,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2608,(R Z7392 u46 46),Z2608,Z2608⟩,Z3799⟩,⟨⟨Z864,(R Z5423 u91 91),Z864,Z864⟩,⟨Z1815,Z6442,Z1815,Z1815⟩,⟨(R u53 Z2759 53),Z7567,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4656 u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1118,Z5674,Z1118,Z1118⟩,⟨(R (R Z2082 u112 112) u120 120),Z6857,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3323⟩,⟨⟨Z384,(R Z5137 u127 127),Z384,Z384⟩,⟨(R Z1310 u58 58),(R (R (R Z5849 u112 112) u120 120) u127 127),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R Z2342 u125 125),Z7177,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3599⟩,⟨⟨(R u78 Z687 78),(R (R Z5307 u120 120) u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u15 Z1570 15),(R Z6218 u46 46),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2663,(R Z7434 u94 94),Z2663,Z2663⟩,Z3840⟩,⟨⟨Z926,(R Z5475 u91 91),Z926,Z926⟩,⟨(R u68 Z1857 68),Z6510,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7650 u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,(R Z4303 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4406 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R (R Z5499 u91 91) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1924,Z6582,Z1924,Z1924⟩,⟨(R u121 Z2934 121),(R Z7746 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4693 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1161,(R Z5699 u124 124),Z1161,Z1161⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6929,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,Z3413⟩,⟨⟨(R u15 Z506 15),(R (R Z5187 u120 120) u124 124),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1349,Z5986,Z1349,Z1349⟩,⟨(R u103 Z2438 103),Z7235,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3712⟩,⟨⟨(R u15 Z715 15),(R Z5359 u120 120),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u65 Z1694 65),Z6305,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2721 53),Z7481,(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R Z3970 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4596 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),Z5553,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1973,(R Z6689 u46 46),Z1973,Z1973⟩,⟨(R u57 Z3010 57),Z7809,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z274 78),(R Z5058 u91 91),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1207 u32 32),(R Z5806 u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2236,(R Z6988 u46 46),Z2236,Z2236⟩,Z3493⟩,⟨⟨(R u4 Z564 4),(R Z5216 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1447,Z6054,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7287 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3760⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z5402 u112 112) u127 127),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1787 u39 39),(R Z6362 u94 94),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2741 117),(R Z7525 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4634 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,Z5572,Z1076,Z1076⟩,⟨(R u103 Z2027 103),Z6803,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z347 4),(R Z5096 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),(R Z5831 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2292 u106 106) u124 124),Z7089,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3572⟩,⟨⟨Z619,(R Z5285 u112 112),Z619,Z619⟩,⟨Z1505,Z6138,Z1505,Z1505⟩,⟨Z2613,Z7402,Z2613,Z2613⟩,Z3808⟩,⟨⟨Z895,(R (R Z5428 u91 91) u124 124),Z895,Z895⟩,⟨(R u4 Z1827 4),Z6462,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2785 117),Z7586,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4268⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4662 u112 112) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1126 u94 94),(R Z5680 u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z6874 u46 46),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,Z3333⟩,⟨⟨(R u1 Z395 1),(R Z5164 u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1316,(R (R Z5857 u120 120) u124 124),Z1316,Z1316⟩,⟨(R Z2347 u125 125),Z7185,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3613⟩,⟨⟨(R u78 Z696 78),(R (R Z5320 u91 91) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1581 96),Z6242,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2668,Z7441,Z2668,Z2668⟩,Z3859⟩,⟨⟨Z935,(R (R Z5480 u91 91) u127 127),Z935,Z935⟩,⟨(R u68 Z1863 68),(R Z6519 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2878,(R Z7678 u46 46),Z2878,Z2878⟩,(R (R Z4342 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4484,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z987 4),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1946 u46 46),Z6606,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2942 121),(R (R Z7759 u46 46) u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4698 u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1167,(R (R Z5706 u124 124) u127 127),Z1167,Z1167⟩,⟨Z2198,Z6941,Z2198,Z2198⟩,Z3422⟩,⟨⟨(R Z543 u91 91),Z5194,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1367,Z6002,Z1367,Z1367⟩,⟨Z2463,Z7245,Z2463,Z2463⟩,Z3718⟩,⟨⟨(R u15 Z719 15),(R Z5383 u112 112),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1712,Z6314,Z1712,Z1712⟩,⟨(R u53 Z2726 53),(R Z7502 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4608 u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5558 u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2008 103),Z6719,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z3014 57),(R Z7833 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z295 15),(R Z5073 u91 91),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u96 Z1216 96),(R (R Z5815 u124 124) u127 127),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2242,Z7028,Z2242,Z2242⟩,Z3505⟩,⟨⟨(R u68 Z580 68),Z5227,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1469,Z6078,Z1469,Z1469⟩,⟨Z2560,Z7301,Z2560,Z2560⟩,Z3776⟩,⟨⟨Z833,(R Z5407 u127 127),Z833,Z833⟩,⟨(R Z1791 u39 39),Z6390,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u117 Z2747 117),(R Z7535 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4639 u124 124),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1088,(R Z5577 u120 120),Z1088,Z1088⟩,⟨Z2044,Z6826,Z2044,Z2044⟩,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨(R u68 Z361 68),Z5109,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1282 u91 91),(R Z5838 u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2310,Z7122,Z2310,Z2310⟩,Z3583⟩,⟨⟨(R u78 Z634 78),(R Z5293 u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z6170,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2639,(R Z7424 u94 94),Z2639,Z2639⟩,Z3828⟩,⟨⟨Z911,(R (R Z5447 u91 91) u112 112),Z911,Z911⟩,⟨(R u4 Z1834 4),(R Z6478 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2789 117),(R Z7601 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4287 u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4670 u112 112) u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1131,(R Z5684 u124 124),Z1131,Z1131⟩,⟨(R u121 Z2121 121),Z6901,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3351⟩,⟨⟨(R u65 Z422 65),(R Z5169 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1330,(R (R Z5865 u120 120) u127 127),Z1330,Z1330⟩,⟨(R u126 (R u78 Z2394 78) 126),Z7191,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3647⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z5326 u91 91) u127 127),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6258,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2680,(R Z7450 u94 94),Z2680,Z2680⟩,Z3863⟩,⟨⟨Z944,(R (R Z5484 u91 91) u120 120),Z944,Z944⟩,⟨(R u53 Z1881 53),(R Z6538 u94 94),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2884 u64 64),(R Z7692 u94 94),(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R Z4349 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4492,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z5525 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1954,Z6622,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2977 121) 126),Z7771,(R u126 (R u121 Z2977 121) 126),(R u126 (R u121 Z2977 121) 126)⟩⟩,⟨⟨Z228,(R (R Z4710 u120 120) u124 124),Z228,Z228⟩,⟨Z1178,(R Z5793 u124 124),Z1178,Z1178⟩,⟨Z2215,Z6954,Z2215,Z2215⟩,Z3465⟩,⟨⟨(R u4 Z548 4),(R Z5204 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1403,Z6018,Z1403,Z1403⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7261 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3733⟩,⟨⟨(R u15 Z723 15),(R Z5390 u112 112),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1760 u106 106),Z6329,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2731 53),Z7510,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z4158⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4621 u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5562 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2012 103),Z6781,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z3061,(R Z7844 u46 46),Z3061,Z3061⟩⟩,⟨⟨(R Z328 u79 79),(R Z5081 u112 112),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1235,(R (R Z5820 u112 112) u124 124),Z1235,Z1235⟩,⟨(R u42 Z2253 42),Z7042,(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3539⟩,⟨⟨(R u68 Z589 68),(R Z5232 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1473,Z6102,Z1473,Z1473⟩,⟨(R Z2584 u58 58),Z7350,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3784⟩,⟨⟨(R u65 Z849 65),(R (R Z5412 u120 120) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1802 103),(R Z6410 u94 94),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2753,(R Z7557 u46 46),Z2753,Z2753⟩,Z4230⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4651 u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1099,(R (R Z5583 u120 120) u127 127),Z1099,Z1099⟩,⟨(R Z2053 u39 39),(R Z6842 u94 94),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z372 68),(R Z5131 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1299,(R (R Z5843 u112 112) u120 120),Z1299,Z1299⟩,⟨(R Z2320 u46 46),Z7140,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3591⟩,⟨⟨(R u78 Z680 78),(R Z5300 u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1566,Z6202,Z1566,Z1566⟩,⟨Z2649,Z7429,Z2649,Z2649⟩,Z3833⟩,⟨⟨Z916,(R (R Z5451 u91 91) u124 124),Z916,Z916⟩,⟨(R u68 Z1848 68),(R Z6494 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2810 53),Z7635,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4674,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1141,(R (R Z5689 u112 112) u120 120),Z1141,Z1141⟩,⟨(R u121 Z2128 121),Z6908,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3357⟩,⟨⟨Z436,(R (R Z5175 u112 112) u124 124),Z436,Z436⟩,⟨Z1338,Z5954,Z1338,Z1338⟩,⟨(R u15 Z2405 15),Z7197,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3674⟩,⟨⟨(R u15 Z707 15),(R Z5336 u120 120),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1649 96),Z6274,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2691,Z7456,Z2691,Z2691⟩,Z3880⟩,⟨⟨Z966,(R (R Z5489 u91 91) u112 112),Z966,Z966⟩,⟨(R u117 Z1903 117),(R Z6550 u94 94),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2922 57),Z7724,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4359 u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4393 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),(R (R Z5495 u91 91) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6573,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u121 Z2930 121),(R Z7736 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4684 u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1155,(R Z5695 u124 124),Z1155,Z1155⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z6917,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,Z3378⟩,⟨⟨(R Z490 u106 106),(R Z5183 u120 120),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1344,Z5974,Z1344,Z1344⟩,⟨(R u15 Z2414 15),Z7221,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3707⟩,⟨⟨(R u15 Z712 15),(R Z5356 u112 112),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u1 Z1663 1),Z6298,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2716 u124 124),(R Z7475 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4504 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R Z5531 u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1965,(R Z6673 u46 46),Z1965,Z1965⟩,⟨(R u57 Z3001 57),Z7788,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4725 u124 124) u127 127),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1186,(R (R Z5801 u112 112) u127 127),Z1186,Z1186⟩,⟨Z2224,Z6979,Z2224,Z2224⟩,Z3488⟩,⟨⟨(R u4 Z560 4),(R Z5213 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1431 96),Z6042,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7283 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3741⟩,⟨⟨(R u15 Z767 15),(R Z5397 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1765,Z6350,Z1765,Z1765⟩,⟨(R u117 Z2737 117),Z7517,(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z4173 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4628,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5568 u112 112) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2024 103),Z6799,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R Z3076 u58 58)⟩,⟨⟨(R u4 Z341 4),(R Z5087 u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),(R Z5827 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z7083,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,Z3550⟩,⟨⟨(R u15 Z613 15),(R Z5257 u127 127),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6126,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2609,Z7399,Z2609,Z2609⟩,Z3801⟩,⟨⟨Z882,(R (R Z5424 u91 91) u112 112),Z882,Z882⟩,⟨Z1818,Z6449,Z1818,Z1818⟩,⟨(R u53 Z2760 53),(R Z7574 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4659 u112 112) u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1123 u94 94),(R Z5676 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,(R Z6859 u46 46),Z2083,Z2083⟩,Z3325⟩,⟨⟨Z387,Z5157,Z387,Z387⟩,⟨(R Z1311 u58 58),(R (R (R Z5851 u112 112) u124 124) u127 127),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R Z2344 u125 125),Z7179,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3601⟩,⟨⟨(R u78 Z689 78),(R (R Z5309 u120 120) u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1571,Z6226,Z1571,Z1571⟩,⟨Z2665,Z7435,Z2665,Z2665⟩,Z3841⟩,⟨⟨Z928,(R Z5476 u91 91),Z928,Z928⟩,⟨(R u68 Z1859 68),Z6513,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2845 117),Z7655,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4304 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4410 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R (R Z5500 u91 91) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1928,Z6590,Z1928,Z1928⟩,⟨(R u121 Z2936 121),(R Z7754 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4694 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1163,(R Z5701 u127 127),Z1163,Z1163⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6934,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,Z3415⟩,⟨⟨(R u15 Z512 15),(R (R Z5189 u120 120) u127 127),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1358,(R Z5990 u94 94),Z1358,Z1358⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z7242,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3713⟩,⟨⟨(R u15 Z716 15),(R Z5360 u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1698 65),Z6306,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2722 53),(R Z7483 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4600,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5554,Z1023,Z1023⟩,⟨Z1974,(R Z6690 u46 46),Z1974,Z1974⟩,⟨(R u57 Z3011 57),(R Z7812 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z277,Z5059,Z277,Z277⟩,⟨(R Z1208 u32 32),(R Z5808 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2238,Z7004,Z2238,Z2238⟩,Z3495⟩,⟨⟨(R u4 Z566 4),(R (R Z5218 u91 91) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1450,Z6058,Z1450,Z1450⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7288 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3762⟩,⟨⟨Z811,Z5403,Z811,Z811⟩,⟨(R Z1788 u39 39),Z6370,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2742 117),(R Z7526 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z4186 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4635 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1077,(R Z5573 u120 120),Z1077,Z1077⟩,⟨(R u103 Z2028 103),(R Z6814 u46 46),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z351 4),(R (R Z5099 u91 91) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),(R (R Z5832 u120 120) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2293 u112 112) u124 124),Z7090,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3574⟩,⟨⟨(R u78 Z631 78),(R Z5289 u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6146,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2623,Z7406,Z2623,Z2623⟩,Z3823⟩,⟨⟨Z899,(R (R Z5430 u91 91) u127 127),Z899,Z899⟩,⟨(R u4 Z1828 4),Z6470,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2786 117),(R Z7592 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4277⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4663 u112 112) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1127 u94 94),Z5681,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6875,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,Z3335⟩,⟨⟨(R u1 Z396 1),(R Z5165 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1317,(R (R Z5859 u120 120) u127 127),Z1317,Z1317⟩,⟨(R u126 Z2382 126),Z7188,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3620⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5321 u91 91),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),Z6246,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨Z2671,(R Z7447 u94 94),Z2671,Z2671⟩,Z3860⟩,⟨⟨Z938,(R (R Z5481 u91 91) u112 112),Z938,Z938⟩,⟨(R u68 Z1864 68),Z6526,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2880 u64 64),(R Z7682 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4343 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4486 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R (R (R Z5507 u91 91) u124 124) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1948 u46 46),Z6610,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2943 121),(R Z7760 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4705 u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1169,(R Z5789 u112 112),Z1169,Z1169⟩,⟨Z2207,(R Z6942 u46 46),Z2207,Z2207⟩,Z3424⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z5199,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1394,Z6006,Z1394,Z1394⟩,⟨Z2472,(R Z7252 u94 94),Z2472,Z2472⟩,Z3719⟩,⟨⟨(R u15 Z720 15),(R Z5386 u120 120),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u42 Z1726 42),Z6318,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u53 Z2727 53),Z7503,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z4134⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4610 u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5559 u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2009 103),(R Z6744 u46 46),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z3015 57),(R Z7837 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z304 u39 39),Z5074,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u96 Z1219 96),(R Z5817 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u42 Z2243 42),(R Z7031 u46 46),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3531⟩,⟨⟨(R u68 Z581 68),(R Z5228 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1470,Z6082,Z1470,Z1470⟩,⟨Z2576,(R Z7303 u46 46),Z2576,Z2576⟩,Z3778⟩,⟨⟨(R u65 Z840 65),(R Z5408 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1792 103),Z6394,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u117 Z2748 117),Z7540,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4198⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4640 u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1090,(R Z5578 u124 124),Z1090,Z1090⟩,⟨Z2047,Z6827,Z2047,Z2047⟩,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z365 68),(R Z5111 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,(R (R Z5839 u112 112) u120 120),Z1288,Z1288⟩,⟨(R Z2316 u46 46),Z7126,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3585⟩,⟨⟨(R u78 Z635 78),(R (R Z5294 u112 112) u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1553,Z6174,Z1553,Z1553⟩,⟨Z2645,Z7425,Z2645,Z2645⟩,Z3829⟩,⟨⟨Z913,(R Z5448 u91 91),Z913,Z913⟩,⟨(R u4 Z1836 4),Z6481,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2806,(R Z7619 u46 46),Z2806,Z2806⟩,Z4289⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4671 u112 112) u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,(R Z5686 u127 127),Z1134,Z1134⟩,⟨(R u121 Z2123 121),Z6902,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3352⟩,⟨⟨(R u65 Z424 65),(R Z5171 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1335 u94 94),(R (R Z5867 u124 124) u127 127),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2401,Z7193,Z2401,Z2401⟩,Z3649⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5328,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 Z1640 96),Z6262,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2681,Z7453,Z2681,Z2681⟩,Z3866⟩,⟨⟨Z947,(R (R Z5485 u91 91) u124 124),Z947,Z947⟩,⟨(R u53 Z1888 53),(R Z6545 u94 94),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2885 u64 64),(R Z7695 u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4493,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),Z5526,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1955,Z6646,Z1955,Z1955⟩,⟨(R u126 (R u121 Z2979 121) 126),(R Z7772 u46 46),(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4711 u120 120) u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1179,(R Z5795 u127 127),Z1179,Z1179⟩,⟨Z2216,(R Z6967 u46 46),Z2216,Z2216⟩,Z3470⟩,⟨⟨(R u4 Z551 4),(R Z5205 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1404,Z6022,Z1404,Z1404⟩,⟨(R Z2479 u64 64),Z7262,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3735⟩,⟨⟨(R u15 Z724 15),Z5391,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1761,Z6330,Z1761,Z1761⟩,⟨(R u53 Z2732 53),(R Z7512 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z4165⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4622 u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5563 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2013 103),Z6784,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z3072,Z7846,Z3072,Z3072⟩⟩,⟨⟨Z334,Z5082,Z334,Z334⟩,⟨(R u57 Z1239 57),(R (R Z5822 u112 112) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2254 42),Z7068,(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3540⟩,⟨⟨(R u68 Z590 68),(R Z5234 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1485,Z6110,Z1485,Z1485⟩,⟨(R Z2585 u58 58),Z7364,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3786⟩,⟨⟨(R u65 Z851 65),(R (R Z5414 u120 120) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1803 103),Z6418,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2754 53),Z7558,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4652 u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1101,(R (R Z5585 u124 124) u127 127),Z1101,Z1101⟩,⟨(R Z2055 u39 39),(R Z6846 u94 94),(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z3237⟩,⟨⟨(R u68 Z373 68),Z5132,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1300,(R (R Z5844 u112 112) u124 124),Z1300,Z1300⟩,⟨Z2321,Z7164,Z2321,Z2321⟩,Z3593⟩,⟨⟨(R u78 Z682 78),(R Z5302 u127 127),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u15 Z1567 15),Z6210,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2660,(R Z7430 u46 46),Z2660,Z2660⟩,Z3835⟩,⟨⟨Z917,(R (R Z5453 u91 91) u127 127),Z917,Z917⟩,⟨(R u68 Z1851 68),Z6497,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2817 53),(R Z7639 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4299 u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4676,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1146,(R (R Z5690 u112 112) u124 124),Z1146,Z1146⟩,⟨(R u42 Z2138 42),Z6910,(R u42 Z2138 42),(R u42 Z2138 42)⟩,Z3359⟩,⟨⟨Z440,(R (R Z5177 u112 112) u127 127),Z440,Z440⟩,⟨(R Z1339 u94 94),Z5958,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2407,(R Z7198 u46 46),Z2407,Z2407⟩,Z3675⟩,⟨⟨(R u15 Z708 15),(R Z5337 u124 124),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6278 u46 46),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2695,(R Z7457 u46 46),Z2695,Z2695⟩,Z3881⟩,⟨⟨(R Z967 u91 91),(R (R (R Z5490 u91 91) u112 112) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1905 117),(R (R Z6553 u46 46) u94 94),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2926 57),(R Z7727 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4366 u91 91) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24702 ok24702)
