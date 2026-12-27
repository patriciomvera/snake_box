import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s37422 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227907) (lf 6789122476433113088020) (lf 90117)) (node (lf 11476967587) (lf 136348502523958) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 1080976068271767606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805189808295) (lf 1044916484390543380) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1646761) (lf 3375413) (lf 846761398515499034) (lf 1646761)) (node (lf 12550758539) (lf 1144031961552699397) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 8486484160886587736122) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958091) (lf 140754333990944) (lf 1958091) (lf 1958091))) (node (node (lf 14027071633) (lf 3424613) (lf 1153035864956862502) (lf 14027071633)) (node (lf 450611) (lf 131951999451190) (lf 450611) (lf 450611)) (node (lf 14094467220) (lf 9372026966613175435342) (lf 14094467220) (lf 14094467220)) (node (lf 8892402629997261095088) (lf 1044938474623098940) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671579275) (lf 10603642885) (lf 936853188714823740) (lf 10671579275)) (node (lf 8389107771) (lf 1080959575597170734) (lf 8389107771) (lf 8389107771)) (node (lf 1576329145188302934) (lf 666609717308719116) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 13872496543863466164280) (lf 8191246158425383026700) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335431) (lf 3260685) (lf 6493974572352735019030) (lf 1335431)) (node (lf 56628540153895) (lf 1116994970222804997) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638012103) (lf 1117010363385823286) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738633) (lf 1022431474689376278) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 3375425) (lf 828750298272432160) (lf 1155085)) (node (lf 846773498378748044) (lf 1035953265466703877) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8781650092566125297862) (lf 9372026955618059157562) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980517101) (lf 140752723410980) (lf 16980517101) (lf 16980517101))) (node (node (lf 14161207443) (lf 3285391) (lf 140750240481328) (lf 14161207443)) (node (lf 11363716799950563344404) (lf 981896879556739148) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 103367511432038939215151126) (lf 9298194958719975735382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056437) (lf 124807858028614) (lf 2056437) (lf 2056437))) (node (node (lf 12684845197) (lf 126454441500774) (lf 1044943977952641094) (lf 12684845197)) (node (lf 4094107697) (lf 9150503890549486485550) (lf 4094107697) (lf 4094107697)) (node (lf 140202699612319) (lf 846753702403866636) (lf 140202699612319) (lf 140202699612319)) (node (lf 1024123) (lf 1153003977508569102) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1613957) (lf 3211543) (lf 1153022669743390742) (lf 1613957)) (node (lf 2751782949) (lf 1080976068271767559) (lf 2751782949) (lf 2751782949)) (node (lf 14698504387) (lf 1135033558256894006) (lf 14698504387) (lf 14698504387)) (node (lf 132506789388489) (lf 846761398985261082) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 81605370723237347941498886) (lf 3457357) (lf 1153029267484344352) (lf 81605370723237347941498886)) (node (lf 97318524510351) (lf 1144040758115811430) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448525) (lf 9371927886321861476428) (lf 14027448525) (lf 14027448525)) (node (lf 7449927727) (lf 104465416609840) (lf 7449927727) (lf 7449927727))) (node (node (lf 118208171548823) (lf 3424633) (lf 846777890921480248) (lf 118208171548823)) (node (lf 66524279136281) (lf 1035945572643422294) (lf 66524279136281) (lf 66524279136281)) (node (lf 1549304248486510664) (lf 9298239996915272777818) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8389599349) (lf 127558583386204) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014166282391) (lf 918829990555516974) (lf 8560226107782356140102) (lf 105014166282391)) (node (lf 14161633475) (lf 9150566940944269787182) (lf 14161633475) (lf 14161633475)) (node (lf 827491) (lf 720654012348891150) (lf 827491) (lf 827491)) (node (lf 1153060609606975676) (lf 6936804512115580141582) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 598021) (lf 3227941) (lf 1044917583902081046) (lf 598021)) (node (lf 15637749925) (lf 1117005966346223694) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323589) (lf 9371864826031473524794) (lf 130306155323589) (lf 130306155323589)) (node (lf 892971) (lf 1022418281220735008) (lf 892971) (lf 892971))) (node (node (lf 3288473615) (lf 3293529) (lf 1153029267752779812) (lf 3288473615)) (node (lf 1450033) (lf 918829992099020846) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 9298122896727891165262) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992464) (lf 101161714253880) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972959257) (lf 3441023) (lf 8560181064089500958776) (lf 5972959257)) (node (lf 11585104750433446215706) (lf 1117019162029260902) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 122610245066955) (lf 9298276032309361573990) (lf 122610245066955) (lf 122610245066955)) (node (lf 8121147447) (lf 720652912099065868) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191210140627843104918) (lf 112159246352438) (lf 17180622936) (lf 8191210140627843104918)) (node (lf 47834057990211) (lf 9372080992216517935150) (lf 47834057990211) (lf 47834057990211)) (node (lf 134705812644005) (lf 675621314609987604) (lf 134705812644005) (lf 134705812644005)) (node (lf 9445881521099733975230) (lf 8560181040999756775438) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 90119) (lf 3514795) (lf 828743701202665492) (lf 90119)) (node (lf 12013887651) (lf 139646432886789) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 963883575726948406) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 693636812631130134) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812062219) (lf 3359031) (lf 891797394520850458) (lf 1812062219)) (node (lf 12684976293) (lf 1026940570868416602) (lf 12684976293) (lf 12684976293)) (node (lf 114912858300559) (lf 9371927876426256826426) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056395) (lf 1022418281489170468) (lf 2056395) (lf 2056395))) (node (node (lf 1543675923) (lf 3424615) (lf 855785096081768496) (lf 1543675923)) (node (lf 12550824099) (lf 918836589168787514) (lf 12550824099) (lf 12550824099)) (node (lf 16376168596) (lf 8412697199984778100822) (lf 16376168596) (lf 16376168596)) (node (lf 974965) (lf 140754334220348) (lf 974965) (lf 974965))) (node (node (lf 14698111123) (lf 102265185058823) (lf 1153029269363392572) (lf 14698111123)) (node (lf 16980091067) (lf 7527109347266800336942) (lf 16980091067) (lf 16980091067)) (node (lf 14967070879) (lf 693631315072991244) (lf 14967070879) (lf 14967070879)) (node (lf 136905775456441) (lf 1044912086343942156) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1597579) (lf 3211535) (lf 8560009908611962896406) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 1144016568389681159) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1035947767908483126) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 1044959918186889238) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1207006482650996740) (lf 3522881) (lf 1153022670414479392) (lf 1207006482650996740)) (node (lf 1062952877562298508) (lf 1117018059967332357) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8781650092566125265038) (lf 8855365009061525962828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676941) (lf 1022420480646676518) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 3457393) (lf 8560181059691454447664) (lf 1220629)) (node (lf 11437233557518980268054) (lf 1117004868378099788) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 135804653068487) (lf 9372026971011221946454) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056439) (lf 140752723689542) (lf 2056439) (lf 2056439))) (node (node (lf 12684796045) (lf 136350046027781) (lf 140751448555600) (lf 12684796045)) (node (lf 175925887434800) (lf 8043708253324154880046) (lf 175925887434800) (lf 175925887434800)) (node (lf 140202699514015) (lf 138001461116940) (lf 140202699514015) (lf 140202699514015)) (node (lf 2072827) (lf 6789122473134578204686) (lf 2072827) (lf 2072827)))) (node (node (node (lf 319495) (lf 3162395) (lf 8191201127926667378710) (lf 319495)) (node (lf 3288670245) (lf 1135019264605519877) (lf 3288670245) (lf 3288670245)) (node (lf 51132727140421) (lf 1144046255204073526) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905372803273) (lf 124804905238554) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938911371) (lf 3457359) (lf 1153030366995988512) (lf 96217938911371)) (node (lf 105015240155279) (lf 1144046255204073477) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948559) (lf 8855473095452583051340) (lf 16174948559) (lf 16174948559)) (node (lf 16175194343) (lf 96763667742768) (lf 16175194343) (lf 16175194343))) (node (node (lf 963853893275631750) (lf 3187075) (lf 1153024871048380472) (lf 963853893275631750)) (node (lf 8120639513) (lf 1144031963700510806) (lf 8120639513) (lf 8120639513)) (node (lf 12691900403601495359512) (lf 9372081016405773746266) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1024117) (lf 140754334580840) (lf 1024117) (lf 1024117))) (node (node (lf 87421577519247) (lf 963865983540641799) (lf 140750776631366) (lf 87421577519247)) (node (lf 11953832472922519257092) (lf 8855464071760653877294) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876195) (lf 747675610113163278) (lf 1876195) (lf 1876195)) (node (lf 1720444884832141422) (lf 8191183109130111352846) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 598041) (lf 3162407) (lf 1153043560464629782) (lf 598041)) (node (lf 1400875) (lf 1135020364855738446) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 8855364999165921312826) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811083) (lf 882793494539173920) (lf 811083) (lf 811083))) (node (node (lf 5435957261) (lf 3440987) (lf 8560081975002093977638) (lf 5435957261)) (node (lf 7583703081) (lf 1035923582410866734) (lf 7583703081) (lf 7583703081)) (node (lf 1761491) (lf 8855419053356566134862) (lf 1761491) (lf 1761491)) (node (lf 13577312604388730732592) (lf 1044936275599843384) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12416393367) (lf 10604306437) (lf 8560226100085774745656) (lf 12416393367)) (node (lf 105016045559963) (lf 1135039058096914544) (lf 105016045559963) (lf 105016045559963)) (node (lf 1126021967331803290) (lf 9372063014101892137072) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 7986798679) (lf 1153018271025725452) (lf 7986798679) (lf 7986798679))) (node (node (lf 1318945) (lf 119852807667717) (lf 1153049062854688862) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 981886979388424246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003056068993060733092) (lf 738671709393289236) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304359002353) (lf 8560226076996030562318) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 548875) (lf 3211529) (lf 1044939577087557652) (lf 548875)) (node (lf 6778331173) (lf 918836587625283642) (lf 6778331173) (lf 6778331173)) (node (lf 5436416069) (lf 1080977167783411766) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 747680008159674390) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476770955) (lf 3522871) (lf 7305703374689027883040) (lf 11476770955)) (node (lf 15906250917) (lf 1080983766396960858) (lf 15906250917) (lf 15906250917)) (node (lf 131406606508239) (lf 9298185936127558189114) (lf 131406606508239) (lf 131406606508239)) (node (lf 1941613) (lf 882795693562429476) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 3211625) (lf 1153022671488221232) (lf 1812127763)) (node (lf 4094107685) (lf 1026922980225876026) (lf 4094107685) (lf 4094107685)) (node (lf 48934106587159) (lf 9371927891819419615318) (lf 48934106587159) (lf 48934106587159)) (node (lf 974947) (lf 17181728958) (lf 974947) (lf 974947))) (node (node (lf 102815008776339) (lf 113260301500421) (lf 1153035866433257532) (lf 102815008776339)) (node (lf 140200551866527) (lf 8412553062806469427246) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114587343) (lf 738667311346778124) (lf 17114587343) (lf 17114587343)) (node (lf 141303956185273) (lf 1153002877996924942) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 7158066364012550996100) (lf 3326223) (lf 1153018271696814102) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 963882476215304197) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107553867) (lf 1144034160575987766) (lf 6107553867) (lf 6107553867)) (node (lf 136904835916005) (lf 1022405086678351898) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13758472331) (lf 3227973) (lf 891817190561988640) (lf 13758472331)) (node (lf 26941189316623) (lf 1135032459483644004) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434569) (lf 8855401037858544992332) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941709) (lf 124805710544934) (lf 1941709) (lf 1941709))) (node (node (lf 1253525) (lf 3359091) (lf 140749300236336) (lf 1253525)) (node (lf 11437512781245968597014) (lf 981897979068366926) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1108007568553951430) (lf 8486529214475047567450) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056419) (lf 140752723771472) (lf 2056419) (lf 2056419))) (node (node (lf 103364831690892) (lf 138549069406332) (lf 140752388079710) (lf 103364831690892)) (node (lf 1441184869865881632) (lf 9371873826633658515502) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 17248805025) (lf 124803965714444) (lf 17248805025) (lf 17248805025)) (node (lf 2072701) (lf 1153011674090078222) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1368199) (lf 3178785) (lf 7674737329858134196246) (lf 1368199)) (node (lf 7046832169) (lf 1144026464598868044) (lf 7046832169) (lf 7046832169)) (node (lf 51132458639373) (lf 7600977394952135344186) (lf 51132458639373) (lf 51132458639373)) (node (lf 8855486620552901755048) (lf 140754333941786) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 6420178585566483398790) (lf 3244369) (lf 140748226494496) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 1144050653250650117) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579145) (lf 9372026965513663807564) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718439) (lf 140754334122032) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910037) (lf 3416479) (lf 104465953423416) (lf 1677910037)) (node (lf 136351858360472) (lf 1117012564959494234) (lf 136351858360472) (lf 136351858360472)) (node (lf 52233044189211) (lf 9298240002412830916708) (lf 52233044189211) (lf 52233044189211)) (node (lf 2040053) (lf 1152999579327774732) (lf 2040053) (lf 2040053))) (node (node (lf 122606218076303) (lf 1080959577141149742) (lf 1153043563685855302) (lf 122606218076303)) (node (lf 15369543875) (lf 8855473078959908634670) (lf 15369543875) (lf 15369543875)) (node (lf 1876069) (lf 846754801915494414) (lf 1876069) (lf 1876069)) (node (lf 141304358953183) (lf 1153024868229808142) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1253511) (lf 3326247) (lf 855780696558796826) (lf 1253511)) (node (lf 1433771) (lf 981902375571374166) (lf 1433771) (lf 1433771)) (node (lf 1695823) (lf 8043744288718243676218) (lf 1695823) (lf 1695823)) (node (lf 109412288176133264657432618) (lf 87967574720544) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9731956877) (lf 3195229) (lf 8560118003799113007142) (lf 9731956877)) (node (lf 11879702673) (lf 1144009973467955246) (lf 11879702673) (lf 11879702673)) (node (lf 14698602707) (lf 9150611994532729618510) (lf 14698602707) (lf 14698602707)) (node (lf 132507057856689) (lf 140754334187576) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 828750302635278484) (lf 117656804573189) (lf 1044936275599753272) (lf 828750302635278484)) (node (lf 9224227824150620029098) (lf 1144052854421438588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 191321265094732) (lf 137998642208788) (lf 191321265094732) (lf 191321265094732)) (node (lf 16712130791) (lf 8560117989505461846028) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319071) (lf 125353386082358) (lf 1319071) (lf 1319071)) (node (lf 127007486189767) (lf 1116994970222805046) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798918) (lf 828743701940862996) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 17249067249) (lf 140747018534926) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 8191291198819703324692) (lf 1204357)) (node (lf 15369314469) (lf 981886982408585274) (lf 15369314469) (lf 15369314469)) (node (lf 7047094345) (lf 981902372551442486) (lf 7047094345) (lf 7047094345)) (node (lf 66527500754985) (lf 846759199962005526) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624270987) (lf 3473723) (lf 6936804522011184791584) (lf 13624270987)) (node (lf 12684927117) (lf 1135026961925505114) (lf 12684927117) (lf 12684927117)) (node (lf 113813078204559) (lf 9298194943326812946490) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501029) (lf 90166597976100) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013707411) (lf 3342697) (lf 104465416519728) (lf 12013707411)) (node (lf 11363464596172407341076) (lf 1135009371282964538) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 48934106488855) (lf 9298185951520720978006) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 999906876060319812) (lf 811059) (lf 811059))) (node (node (lf 10805797005) (lf 117658348478550) (lf 1153043563014766652) (lf 10805797005)) (node (lf 139650796044446) (lf 9297996778346138517550) (lf 139650796044446) (lf 139650796044446)) (node (lf 140202699612375) (lf 792710506875322380) (lf 140202699612375) (lf 140202699612375)) (node (lf 1121531563521933496) (lf 7305586271203111387150) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 565253) (lf 3277077) (lf 7674674279463350894614) (lf 565253)) (node (lf 1035920284480454790) (lf 1026932874287022156) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 1135032458745249846) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404841) (lf 792718203456716826) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1171471) (lf 3211591) (lf 999903581619077152) (lf 1171471)) (node (lf 11142328842871013457934) (lf 1080990363466727526) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12396576851988690042896) (lf 8486484170782192386124) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7584211023) (lf 828759095103651888) (lf 7584211023) (lf 7584211023))) (node (node (lf 10256777027746147745798) (lf 3539315) (lf 1153043562209460272) (lf 10256777027746147745798)) (node (lf 8120639543) (lf 1117005967889727566) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568553853078) (lf 9371972930014716657754) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1859763) (lf 127550328954968) (lf 1859763) (lf 1859763))) (node (node (lf 88521357615247) (lf 95666571755566) (lf 140750642446404) (lf 88521357615247)) (node (lf 13624713411) (lf 9150548926545760272430) (lf 13624713411) (lf 13624713411)) (node (lf 17181687968) (lf 666610816820346894) (lf 17181687968) (lf 17181687968)) (node (lf 14020088513050138345532) (lf 6789194530728616263694) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 335879) (lf 3293473) (lf 1153030366324899862) (lf 335879)) (node (lf 12416524455) (lf 1035941173053407310) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939107644646129676) (lf 8486421110491804434490) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909421) (lf 1022408385615937568) (lf 909421) (lf 909421))) (node (node (lf 7600842271574514024582) (lf 3178841) (lf 1153018272636338212) (lf 7600842271574514024582)) (node (lf 8781442908838841073806) (lf 1144052852273938439) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948553) (lf 8412679181188222074958) (lf 16174948553) (lf 16174948553)) (node (lf 17114718383) (lf 124807321944120) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214797333) (lf 3539325) (lf 1153029269094957112) (lf 2214797333)) (node (lf 33539064487979) (lf 1117018062517633124) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357961242) (lf 9372081021903331885156) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023543) (lf 6493974566855176880140) (lf 2023543) (lf 2023543))) (node (node (lf 122608365592727) (lf 1135002772669693998) (lf 140751447752784) (lf 122608365592727)) (node (lf 8412634141899923931268) (lf 9298239972726016966702) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598382910851810972958756) (lf 124804099932174) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 140204310388927) (lf 7674737325460087685134) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1384593) (lf 3211569) (lf 7674674281662374150170) (lf 1384593)) (node (lf 11745452195) (lf 1080981567373705302) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784527) (lf 9150548933142830039098) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941707) (lf 1130525562998865952) (lf 1941707) (lf 1941707))) (node (node (lf 10805715085) (lf 3318163) (lf 936853187238428710) (lf 10805715085)) (node (lf 16174686377) (lf 117658348077110) (lf 16174686377) (lf 16174686377)) (node (lf 14698569875) (lf 9298194954321929224270) (lf 14698569875) (lf 14698569875)) (node (lf 132506789224625) (lf 891816086956720188) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1270064574753816586) (lf 136348502523909) (lf 140749837140024) (lf 1270064574753816586)) (node (lf 9224227823600260169882) (lf 963865983540707374) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909938767) (lf 138001326563388) (lf 52232909938767) (lf 52232909938767)) (node (lf 16577781975) (lf 936853185493598220) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319057) (lf 131948911968263) (lf 1319057) (lf 1319057)) (node (lf 127008023044291) (lf 963882476215304246) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 882786897469407252) (lf 131407277777063) (lf 131407277777063)) (node (lf 17249018097) (lf 1153043559927758862) (lf 17249018097) (lf 17249018097)))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 720657310145576980) (lf 155653)) (node (lf 12013838499) (lf 138546787041285) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 1117004865827602486) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870068535266394310) (lf 1044959918052671508) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7379454317793767374980) (lf 3391797) (lf 1153024869035114522) (lf 7379454317793767374980)) (node (lf 11879669925) (lf 1144031962157006934) (lf 11879669925) (lf 11879669925)) (node (lf 100949364644899552838074382) (lf 8855419042361449857082) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958059) (lf 1022408385884373028) (lf 1958059) (lf 1958059))) (node (node (lf 14027202705) (lf 3457381) (lf 1044926379995103270) (lf 14027202705)) (node (lf 483379) (lf 136350046027830) (lf 483379) (lf 483379)) (node (lf 16376283284) (lf 9298276019115222040654) (lf 16376283284) (lf 16376283284)) (node (lf 9445818464107209818288) (lf 1044959920737026108) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12550660251) (lf 10603642887) (lf 104466221826108) (lf 12550660251)) (node (lf 1024061) (lf 1116988373153005614) (lf 1024061) (lf 1024061)) (node (lf 14967070935) (lf 1022398488668962828) (lf 14967070935) (lf 14967070935)) (node (lf 13872496543863466033208) (lf 8560181039900245147660) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597575) (lf 3293453) (lf 6789122477532624715798) (lf 1597575)) (node (lf 56628540203047) (lf 1116994971229945914) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 1135024762163740726) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738601) (lf 82470016581654) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1206973497100812292) (lf 3408193) (lf 828750298540867616) (lf 1206973497100812292)) (node (lf 1062952877965000868) (lf 1035953267681312868) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8191291231262545068174) (lf 9298276008120105762874) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177933) (lf 828753597545512998) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013756563) (lf 3375473) (lf 7305793455477668479024) (lf 12013756563)) (node (lf 11363716799950965997588) (lf 1026932875830526028) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 103367511432038389123694614) (lf 9371981935014948159574) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007267) (lf 1022439174492110918) (lf 2007267) (lf 2007267))) (node (node (lf 10805747853) (lf 131951999451141) (lf 140750777466950) (lf 10805747853)) (node (lf 4094107681) (lf 9298077843139431333934) (lf 4094107681) (lf 4094107681)) (node (lf 140202699579599) (lf 1022420478901846028) (lf 140202699579599) (lf 140202699579599)) (node (lf 1040507) (lf 5903651735997144842254) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1105927) (lf 3227927) (lf 7305757412386998288406) (lf 1105927)) (node (lf 3288670247) (lf 1080976069815566412) (lf 3288670247) (lf 3288670247)) (node (lf 14698504331) (lf 1144040757645852726) (lf 14698504331) (lf 14698504331)) (node (lf 132506789388457) (lf 882790196004290586) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961593105863866925062) (lf 3490125) (lf 7674737335355692335136) (lf 9961593105863866925062)) (node (lf 105015240155303) (lf 1144040758250029158) (lf 105015240155303) (lf 105015240155303)) (node (lf 132505178595533) (lf 8486529206778466173004) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523735119) (lf 138001461411888) (lf 8523735119) (lf 8523735119))) (node (node (lf 118208171532435) (lf 3449251) (lf 846777891189915704) (lf 118208171532435)) (node (lf 991289) (lf 1080981568917209174) (lf 991289) (lf 991289)) (node (lf 1549287205854838808) (lf 9372026973210245202010) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8121131109) (lf 17181925468) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606352326807) (lf 927837185984806917) (lf 1153035867104346182) (lf 122606352326807)) (node (lf 8338874188302428700867) (lf 9298140893534214635566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 1022405085873045518) (lf 843875) (lf 843875)) (node (lf 1139548161054703804) (lf 855785093800067086) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 204817) (lf 3260709) (lf 140747555405846) (lf 204817)) (node (lf 12416589993) (lf 1135020364117164037) (lf 12416589993) (lf 12416589993)) (node (lf 114912724033677) (lf 7896134307331279798330) (lf 114912724033677) (lf 114912724033677)) (node (lf 909411) (lf 846764697520144416) (lf 909411) (lf 909411))) (node (node (lf 5435957263) (lf 3342681) (lf 1153030367264423972) (lf 5435957263)) (node (lf 3288719401) (lf 927837191353778222) (lf 3288719401) (lf 3288719401)) (node (lf 5839151171) (lf 9371909873022863589454) (lf 5839151171) (lf 5839151171)) (node (lf 13577312605488510992432) (lf 124806918504504) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5973155865) (lf 3473791) (lf 1153030368606601272) (lf 5973155865)) (node (lf 94905178115550791936065562) (lf 1135033560538775654) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066907) (lf 9372063008604333998182) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800679) (lf 1153009474932572172) (lf 8523800679) (lf 8523800679))) (node (node (lf 8191210140627843104910) (lf 113254932594693) (lf 140752387293272) (lf 8191210140627843104910)) (node (lf 56630687883331) (lf 918836583665713206) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108474179749) (lf 693635713119502356) (lf 128108474179749) (lf 128108474179749)) (node (lf 9445881521099197104318) (lf 1153030365788028942) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 8560117993903508357140) (lf 155655)) (node (lf 8338730055520019054755) (lf 139646903238710) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 981897974504865846) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 720658410395402262) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2885902347) (lf 3408183) (lf 8560181047596826542106) (lf 2885902347)) (node (lf 12684976269) (lf 1035947770123173978) (lf 12684976269) (lf 12684976269)) (node (lf 122609573945543) (lf 8486529196882861523002) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056363) (lf 846766896543399972) (lf 2056363) (lf 2056363))) (node (node (lf 1812111379) (lf 3457383) (lf 828759094633889840) (lf 1812111379)) (node (lf 12550824083) (lf 927843788423544890) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 8855419057754612645974) (lf 1761367) (lf 1761367)) (node (lf 958563) (lf 108864402645062) (lf 958563) (lf 958563))) (node (node (lf 12550627467) (lf 102265185689658) (lf 891816086218522684) (lf 12550627467)) (node (lf 2072765) (lf 7600896323561772761134) (lf 2072765) (lf 2072765)) (node (lf 14967038159) (lf 1022401787203895308) (lf 14967038159) (lf 14967038159)) (node (lf 141303956283625) (lf 140746884317196) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1335443) (lf 3244303) (lf 7305658333195195957270) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 1144016568994218042) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302231115) (lf 1080983764853276726) (lf 5302231115) (lf 5302231115)) (node (lf 108807751456828358694338600) (lf 140752723296278) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731940491) (lf 3547567) (lf 846764697050382368) (lf 9731940491)) (node (lf 1062952877964951692) (lf 1117018059967332359) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 8781650092016033906830) (lf 9298086866831360507980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941733) (lf 124807321796646) (lf 1941733) (lf 1941733))) (node (node (lf 1243006692703223812) (lf 3482023) (lf 1153030368069730352) (lf 1243006692703223812)) (node (lf 11437512781245968695334) (lf 1135019266887614540) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122609976533143) (lf 9298276023513268551766) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023651) (lf 140754334302278) (lf 2023651) (lf 2023651))) (node (node (lf 846764701211852940) (lf 136350046150776) (lf 17181425752) (lf 846764701211852940)) (node (lf 175925887434784) (lf 8486430111093989425198) (lf 175925887434784) (lf 175925887434784)) (node (lf 9371950412022486253726) (lf 882782499422896140) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2089211) (lf 855771899660337166) (lf 2089211) (lf 2089211)))) (node (node (node (lf 581639) (lf 3195163) (lf 1153024868766679062) (lf 581639)) (node (lf 3825541157) (lf 1135019264605519879) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 1135043453861691446) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 84669039869978) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124955787) (lf 3490127) (lf 936836689329520672) (lf 113810124955787)) (node (lf 131404458762415) (lf 1144046255808168048) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027448465) (lf 9298194953222417596492) (lf 14027448465) (lf 14027448465)) (node (lf 17114734831) (lf 96763667775536) (lf 17114734831) (lf 17114734831))) (node (node (lf 963857191877664902) (lf 3219847) (lf 891817192172601400) (lf 963857191877664902)) (node (lf 12416516248) (lf 1026940572411920474) (lf 12416516248) (lf 12416516248)) (node (lf 1549304248486395928) (lf 9298194966416557129828) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 958565) (lf 5903597691702104670220) (lf 958565) (lf 958565))) (node (node (lf 105014032031895) (lf 963865986829303854) (lf 999907975236386886) (lf 105014032031895)) (node (lf 11953940559313576148996) (lf 9150611976940543574062) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892579) (lf 792711606386950158) (lf 1892579) (lf 1892579)) (node (lf 1720444884832141406) (lf 8560117990604973473806) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 598057) (lf 3211559) (lf 1153049058022850582) (lf 598057)) (node (lf 3959808043) (lf 1144027563506122757) (lf 3959808043) (lf 3959808043)) (node (lf 1062963875027697804) (lf 9150512904345811009594) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811051) (lf 891800693793931296) (lf 811051) (lf 811051))) (node (node (lf 3288604689) (lf 3473755) (lf 1153018272770555942) (lf 3288604689)) (node (lf 7583703057) (lf 1080959578684653614) (lf 7583703057) (lf 7583703057)) (node (lf 1794259) (lf 9150566958536455831630) (lf 1794259) (lf 1794259)) (node (lf 132507192074449) (lf 1044959920468590648) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10805780629) (lf 9060139013) (lf 1153035866164822072) (lf 10805780629)) (node (lf 103916399583387) (lf 1144046257351671920) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126020317460381850) (lf 9372081028500401651824) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 7986798647) (lf 6936804511016068513804) (lf 7986798647) (lf 7986798647))) (node (node (lf 158331889188880) (lf 119855827861558) (lf 158331889188880) (lf 158331889188880)) (node (lf 98531217821732469624815622) (lf 1026922976333217846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074083391570215076) (lf 1022407285298987028) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 17249067261) (lf 1153035863346249742) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 548883) (lf 3227913) (lf 1153029266679037972) (lf 548883)) (node (lf 10773348921001831055364) (lf 927843786880041018) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973286981) (lf 1117005965339246646) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642343) (lf 792716004433461270) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 3359035) (lf 792721501253402656) (lf 13624254603)) (node (lf 12685025421) (lf 1117012562409111557) (lf 12685025421) (lf 12685025421)) (node (lf 122609573945487) (lf 9371972912422530613306) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584194661) (lf 891802892817186852) (lf 7584194661) (lf 7584194661))) (node (node (lf 5570256915) (lf 3228009) (lf 8191201142220318539824) (lf 5570256915)) (node (lf 4094107669) (lf 1035930179480633402) (lf 4094107669) (lf 4094107669)) (node (lf 52232775721031) (lf 8486529212276024311894) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 17181925566) (lf 974931) (lf 974931))) (node (node (lf 120409073901723) (lf 113260301500423) (lf 999902477678215228) (lf 120409073901723)) (node (lf 140200551768223) (lf 8486340039101441851438) (lf 140200551768223) (lf 140200551768223)) (node (lf 14966972575) (lf 1022407284762116108) (lf 14966972575) (lf 14966972575)) (node (lf 1153058410315284712) (lf 5903633721598635327502) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 106501) (lf 3178773) (lf 6936804516513626652694) (lf 106501)) (node (lf 127005338427555) (lf 963882479503720524) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893214411) (lf 1035953265466703926) (lf 13893214411) (lf 13893214411)) (node (lf 128108608659625) (lf 738675007928172570) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1187981) (lf 3260741) (lf 936853186835775520) (lf 1187981)) (node (lf 25841409253391) (lf 1144039658134208517) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434513) (lf 9150548943038434689100) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 1044959919260631078) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 3391859) (lf 999895880608481328) (lf 1237015)) (node (lf 11437512780695877238806) (lf 1026933975342153806) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999917328870719638) (lf 8855464095949909688410) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056403) (lf 140754334384208) (lf 2056403) (lf 2056403))) (node (node (lf 103364428988556) (lf 139648580960261) (lf 140753059168360) (lf 103364428988556)) (node (lf 1597507) (lf 8043744282121173909550) (lf 1597507) (lf 1597507)) (node (lf 17248690337) (lf 1044912086344032268) (lf 17248690337) (lf 17248690337)) (node (lf 14020088513050675347548) (lf 855775198195269646) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1630343) (lf 3211553) (lf 891795195497594902) (lf 1630343)) (node (lf 7046897705) (lf 963883579015348302) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114947140) (lf 7896125300132025040954) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150634525732254580904) (lf 738678306463055904) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7600770206283894702214) (lf 3260753) (lf 999887084515459104) (lf 7600770206283894702214)) (node (lf 131404458745999) (lf 1144050653854679160) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948557) (lf 9298276018015710412876) (lf 16174948557) (lf 16174948557)) (node (lf 16040911055) (lf 846777891659677752) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214797335) (lf 3441021) (lf 999903583229689912) (lf 2214797335)) (node (lf 136351858360472) (lf 1135026963469008986) (lf 136351858360472) (lf 136351858360472)) (node (lf 51133398278171) (lf 9372026978707803340900) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980549861) (lf 8191020978444014092300) (lf 16980549861) (lf 16980549861))) (node (node (lf 122608365592731) (lf 1116988374160179246) (lf 1153049061244076102) (lf 122608365592731)) (node (lf 13758963909) (lf 9150620984139798331438) (lf 13758963909) (lf 13758963909)) (node (lf 57731139018789) (lf 882783598934523918) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358953151) (lf 104463134851086) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1384583) (lf 3408175) (lf 1153018271965249562) (lf 1384583)) (node (lf 1400995) (lf 1026938371845161046) (lf 1400995) (lf 1400995)) (node (lf 44535523139599) (lf 8412679170193105797178) (lf 44535523139599) (lf 44535523139599)) (node (lf 1958125) (lf 124805307891744) (lf 1958125) (lf 1958125))) (node (node (lf 10805715087) (lf 3293533) (lf 1153022670817132582) (lf 10805715087)) (node (lf 16174686383) (lf 102265185058870) (lf 16174686383) (lf 16174686383)) (node (lf 14430134467) (lf 9298185947122674466894) (lf 14430134467) (lf 14430134467)) (node (lf 141303419347153) (lf 104466221916220) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1269787) (lf 119855827861509) (lf 140749837107256) (lf 1269787)) (node (lf 9224227824150620029082) (lf 837765192095285294) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 191323345494106) (lf 137999715950628) (lf 191323345494106) (lf 191323345494106)) (node (lf 16712130775) (lf 1153022669072302092) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805829785) (lf 126450682740741) (lf 10805829785) (lf 10805829785)) (node (lf 127008023060679) (lf 1135009369000722486) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798886) (lf 1022418280415428628) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224751857) (lf 999877188910809102) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1153035863748902932) (lf 1335429)) (node (lf 1026913085091496068) (lf 1035930177802911802) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047159881) (lf 1026938369496236086) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642341) (lf 124807321665558) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476885643) (lf 3506491) (lf 855785095008026656) (lf 11476885643)) (node (lf 15906349221) (lf 1144034160575987717) (lf 15906349221) (lf 15906349221)) (node (lf 122609439694991) (lf 9371981919621785370682) (lf 122609439694991) (lf 122609439694991)) (node (lf 7315693645) (lf 124805576327204) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161191059) (lf 3359083) (lf 104465416552496) (lf 14161191059)) (node (lf 11363716799950966112292) (lf 1144016570537721914) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 47834326425623) (lf 9371972927815693402198) (lf 47834326425623) (lf 47834326425623)) (node (lf 679987) (lf 1044942872669610052) (lf 679987) (lf 679987))) (node (node (lf 12684894363) (lf 119857371365381) (lf 1153049060572987452) (lf 12684894363)) (node (lf 1144019321196232862) (lf 9371783754641110941742) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 122610245099679) (lf 1022413881831981068) (lf 122610245099679) (lf 122610245099679)) (node (lf 1153058410315186360) (lf 7674521152677973508110) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1155205) (lf 3293461) (lf 828744800714293270) (lf 1155205)) (node (lf 1035923583082487942) (lf 1035940071326973957) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13893198019) (lf 1144039658134208566) (lf 13893198019) (lf 13893198019)) (node (lf 136904835915977) (lf 828747000475746330) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 43433863553039) (lf 3260743) (lf 140750240350240) (lf 43433863553039)) (node (lf 11142328842871013425166) (lf 1117019160485757030) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 101553901283135817486237712) (lf 8855419052257054507084) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584210991) (lf 1022418282294476848) (lf 7584210991) (lf 7584210991))) (node (node (lf 84023517546404981246148614) (lf 3252619) (lf 1153049059767681072) (lf 84023517546404981246148614)) (node (lf 3825655849) (lf 1135020366399242318) (lf 3825655849) (lf 3825655849)) (node (lf 9076798001593970114710) (lf 9298194960918998990938) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 127558583386200) (lf 1728691) (lf 1728691))) (node (node (lf 105014166282395) (lf 837765192095219719) (lf 936857580050448454) (lf 105014166282395)) (node (lf 14161584323) (lf 9298122879135705120814) (lf 14161584323) (lf 14161584323)) (node (lf 140752388227232) (lf 675618016075104270) (lf 140752388227232) (lf 140752388227232)) (node (lf 114852565098911132447113276) (lf 6936768483318561112078) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 598023) (lf 3326241) (lf 936831191771381782) (lf 598023)) (node (lf 15637749927) (lf 1080977169192976462) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082885) (lf 8855355991966666555450) (lf 114912724082885) (lf 114912724082885)) (node (lf 893027) (lf 792721501991600160) (lf 893027) (lf 893027))) (node (node (lf 1187857) (lf 3211609) (lf 1153024869706203172) (lf 1187857)) (node (lf 8781505959783715651726) (lf 1144052852877934716) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948497) (lf 8486466157483194499150) (lf 16174948497) (lf 16174948497)) (node (lf 16040714415) (lf 882806688678707256) (lf 16040714415) (lf 16040714415))) (node (node (lf 3825410069) (lf 3359103) (lf 7674737348549831868472) (lf 3825410069)) (node (lf 32439015923739) (lf 1135032461027147876) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357895706) (lf 9150666050922397696102) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523817079) (lf 6789122472035066576908) (lf 8523817079) (lf 8523817079))) (node (node (lf 122608365592719) (lf 1144009971924451374) (lf 8560289163674697580624) (lf 122608365592719)) (node (lf 1630279) (lf 9372026949020989390894) (lf 1630279) (lf 1630279)) (node (lf 107598678058756990325784612) (lf 1044959917650018318) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 140204310257855) (lf 891790797451083790) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1646737) (lf 3244337) (lf 828746999737548826) (lf 1646737)) (node (lf 12550791339) (lf 1117010364392734806) (lf 12550791339) (lf 12550791339)) (node (lf 52232104501263) (lf 9298122885732774887482) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941675) (lf 1044923081460310048) (lf 1941675) (lf 1941675))) (node (node (lf 11879456909) (lf 3514795) (lf 140750240399398) (lf 11879456909)) (node (lf 16174686353) (lf 119857371365430) (lf 16174686353) (lf 16174686353)) (node (lf 14161584277) (lf 9371981930616901648462) (lf 14161584277) (lf 14161584277)) (node (lf 141303419117745) (lf 936852083230507068) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1270064576834265106) (lf 138547525812229) (lf 8560289150480558047288) (lf 1270064576834265106)) (node (lf 1548349) (lf 981880382318624814) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 16845881443) (lf 69825364451415) (lf 69825364451415)) (node (lf 2039929) (lf 140750240186380) (lf 2039929) (lf 2039929))) (node (node (lf 2617548835) (lf 131950455947318) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 981896874993221686) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805324288167) (lf 891794096724164628) (lf 135805324288167) (lf 135805324288167)) (node (lf 1157564759124410608) (lf 1153049057485979662) (lf 1157564759124410608) (lf 1157564759124410608)))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 1153018271562596372) (lf 286725)) (node (lf 11476983971) (lf 138546787041287) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 1135019264605519926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394278) (lf 140747421278228) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1006739467) (lf 3424565) (lf 936853186433122330) (lf 1006739467)) (node (lf 12685025451) (lf 1026940568519524357) (lf 12685025451) (lf 12685025451)) (node (lf 114912858300615) (lf 9150566947541339553850) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859787) (lf 792723701014855716) (lf 1859787) (lf 1859787))) (node (node (lf 7674638256168252850316) (lf 3359079) (lf 140748629147686) (lf 7674638256168252850316)) (node (lf 3959873587) (lf 138549069316150) (lf 3959873587) (lf 3959873587)) (node (lf 134154513055892) (lf 9372062995410194464846) (lf 134154513055892) (lf 134154513055892)) (node (lf 9445818464106941382832) (lf 140750105632828) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14698143899) (lf 10604306486) (lf 1044939579771912252) (lf 14698143899)) (node (lf 1548475) (lf 1135002771930923054) (lf 1548475) (lf 1548475)) (node (lf 14967070927) (lf 675616916563476492) (lf 14967070927) (lf 14967070927)) (node (lf 141303956300009) (lf 1153030365653811212) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1204363) (lf 3326221) (lf 7674566193072293806102) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 1135009369000722437) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012101) (lf 1144031961552699446) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642313) (lf 124804636803094) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797105876965343236) (lf 3440961) (lf 8191183119025716002848) (lf 9887797105876965343236)) (node (lf 1062946280492531852) (lf 1080989262411497477) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8781587041621250719886) (lf 9372062984415078187066) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974509) (lf 1022418281623388198) (lf 1974509) (lf 1974509))) (node (node (lf 14161240211) (lf 3408241) (lf 8560172052492199690288) (lf 14161240211)) (node (lf 31339772796967) (lf 1035940075085283404) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609976631495) (lf 9150666042126304673878) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007251) (lf 1044959921408114758) (lf 2007251) (lf 2007251))) (node (node (lf 12684894357) (lf 131951999623280) (lf 114361960693840) (lf 12684894357)) (node (lf 4094042145) (lf 9371864819434403758126) (lf 4094042145) (lf 4094042145)) (node (lf 122609976598687) (lf 104463000690700) (lf 122609976598687) (lf 122609976598687)) (node (lf 1007707) (lf 1153006176531857422) (lf 1007707) (lf 1007707)))) (node (node (node (lf 122887) (lf 3277079) (lf 846759199223808022) (lf 122887)) (node (lf 3825541159) (lf 1117004865827602437) (lf 3825541159) (lf 3825541159)) (node (lf 8043708269824413548682) (lf 1117024657037197366) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835899593) (lf 1022431474957811738) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 96217938927759) (lf 3359055) (lf 891800693055733792) (lf 96217938927759)) (node (lf 97318524477583) (lf 1135039055815114757) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448521) (lf 9298185946023162839116) (lf 14027448521) (lf 14027448521)) (node (lf 8523735087) (lf 882802290632196144) (lf 8523735087) (lf 8523735087))) (node (node (lf 711652314142883974) (lf 3473785) (lf 8191201146618365050936) (lf 711652314142883974)) (node (lf 8120639529) (lf 1117010365936238678) (lf 8120639529) (lf 8120639529)) (node (lf 1549304248486510616) (lf 9298276025712291807322) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 991349) (lf 140754334498910) (lf 991349) (lf 991349))) (node (node (lf 122606352326799) (lf 927837185984806919) (lf 999907975236354118) (lf 122606352326799)) (node (lf 1613893) (lf 9371927869829187059758) (lf 1613893) (lf 1613893)) (node (lf 811075) (lf 738668410858405902) (lf 811075) (lf 811075)) (node (lf 2089087) (lf 7305739393590442262542) (lf 2089087) (lf 2089087)))) (node (node (node (lf 598033) (lf 3309861) (lf 140747555438614) (lf 598033)) (node (lf 15637815465) (lf 1135020364721520718) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323533) (lf 8043708259921224646714) (lf 130306155323533) (lf 130306155323533)) (node (lf 909387) (lf 1022420480244023328) (lf 909387) (lf 909387))) (node (node (lf 2214731789) (lf 3359067) (lf 1153049058962374692) (lf 2214731789)) (node (lf 3288719377) (lf 963865988372807726) (lf 3288719377) (lf 3288719377)) (node (lf 5839151123) (lf 8412697195586731589710) (lf 5839151123) (lf 5839151123)) (node (lf 13577312605488510795824) (lf 138001058070584) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268893333) (lf 3506559) (lf 936849883469054008) (lf 10268893333)) (node (lf 11585104749883086422042) (lf 1144040759793533030) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1126021967331868874) (lf 9372081023002843512934) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8523800663) (lf 6789194529629104635916) (lf 8523800663) (lf 8523800663))) (node (node (lf 8191210140627843072142) (lf 113258757996598) (lf 140753058463832) (lf 8191210140627843072142)) (node (lf 56630687948871) (lf 927843783054671926) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229124) (lf 720657310883774484) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 9408965512754617893054) (lf 936826793724870670) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 548871) (lf 3383707) (lf 1153022669609173012) (lf 548871)) (node (lf 1351717) (lf 139646432886791) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 1026933971449659446) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 1022405086409916438) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3424567) (lf 7305658338692754096160) (lf 9597722763)) (node (lf 12685025445) (lf 1080983764853276677) (lf 12685025445) (lf 12685025445)) (node (lf 131405666967751) (lf 8855464078357723643962) (lf 131405666967751) (lf 131405666967751)) (node (lf 1663147) (lf 1022420480512458788) (lf 1663147) (lf 1663147))) (node (node (lf 3422724115) (lf 3539303) (lf 8191183127821809025072) (lf 3422724115)) (node (lf 102266595197074) (lf 963872585442574394) (lf 102266595197074) (lf 102266595197074)) (node (lf 52232775721043) (lf 9150566962934502342742) (lf 52232775721043) (lf 52232775721043)) (node (lf 958547) (lf 12751495256) (lf 958547) (lf 958547))) (node (node (lf 14698111115) (lf 112160789856261) (lf 8191246184813662093372) (lf 14698111115)) (node (lf 105015911243935) (lf 7896044228741662457902) (lf 105015911243935) (lf 105015911243935)) (node (lf 17114587351) (lf 720652912837263372) (lf 17114587351) (lf 17114587351)) (node (lf 141303956283577) (lf 140746884349964) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1597587) (lf 3260687) (lf 8191102048734865047574) (lf 1597587)) (node (lf 96218610196643) (lf 927853678659469317) (lf 96218610196643) (lf 96218610196643)) (node (lf 6107537483) (lf 1117012562409111606) (lf 6107537483) (lf 6107537483)) (node (lf 108807751488355205487591464) (lf 140754333909014) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1155211) (lf 3178821) (lf 8191201133424225517600) (lf 1155211)) (node (lf 1433647) (lf 1117018060974129252) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 8412679180088710447180) (lf 1712209) (lf 1712209)) (node (lf 16980484301) (lf 138001461329958) (lf 16980484301) (lf 16980484301))) (node (node (lf 10268876947) (lf 3506545) (lf 1153035865627951152) (lf 10268876947)) (node (lf 11437512781245968695318) (lf 1144026466142371916) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 135804653068439) (lf 9372062999808240975958) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023635) (lf 124808529117264) (lf 2023635) (lf 2023635))) (node (node (lf 87971266199692) (lf 138549069316101) (lf 122058542137436) (lf 87971266199692)) (node (lf 175925887369248) (lf 8855364992568851546158) (lf 175925887369248) (lf 175925887369248)) (node (lf 17248805073) (lf 1022425976460066828) (lf 17248805073) (lf 17248805073)) (node (lf 2056411) (lf 7305631307199385174030) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1171591) (lf 3244315) (lf 104463671722006) (lf 1171591)) (node (lf 7046766629) (lf 1135019265344110668) (lf 7046766629) (lf 7046766629)) (node (lf 59929625501773) (lf 1144050653250650166) (lf 59929625501773) (lf 59929625501773)) (node (lf 9150666052579048063176) (lf 1044919782925426714) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113811198697611) (lf 3178833) (lf 1153035864554209312) (lf 113811198697611)) (node (lf 131403519221903) (lf 1135043453861691397) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178595473) (lf 9371981929517390020684) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194319) (lf 1044931877553332272) (lf 16175194319) (lf 16175194319))) (node (node (lf 963857191810515078) (lf 3375485) (lf 936853188446388280) (lf 963857191810515078)) (node (lf 16644513960) (lf 1035947771666677850) (lf 16644513960) (lf 16644513960)) (node (lf 1794139) (lf 9371981942711529554020) (lf 1794139) (lf 1794139)) (node (lf 16980582645) (lf 6493893502061884063756) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606218076311) (lf 981880385338818606) (lf 140750776664134) (lf 122606218076311)) (node (lf 11953940561512800755716) (lf 9298185929530488422446) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1859779) (lf 828740403405979662) (lf 1859779) (lf 1859779)) (node (lf 1720444884832075870) (lf 1153022669206519822) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 79791760605869320014184452) (lf 3227943) (lf 6789122479731647971354) (lf 79791760605869320014184452)) (node (lf 3959775267) (lf 1144027564110495822) (lf 3959775267) (lf 3959775267)) (node (lf 1062962225558880396) (lf 9298086856935755857978) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1007659) (lf 1022425977802244128) (lf 1007659) (lf 1007659))) (node (node (lf 5436088337) (lf 3490139) (lf 6936804525309719674918) (lf 5436088337)) (node (lf 11216124826914795094032) (lf 1116988375703683118) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728707) (lf 9298140911126400680014) (lf 1728707) (lf 1728707)) (node (lf 132507192074417) (lf 140749837197368) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416393365) (lf 112159246352389) (lf 101161244491832) (lf 12416393365)) (node (lf 105015911276699) (lf 1135043456143425656) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956382669815962) (lf 9372081032898448162936) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7986667575) (lf 855785093665849356) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805829785) (lf 125351036895237) (lf 10805829785) (lf 10805829785)) (node (lf 98531217821735768226848774) (lf 1035930175722176566) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 747678908648046612) (lf 1892455) (lf 1892455)) (node (lf 141304358969585) (lf 999877188910776334) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 8191246162823429537812) (lf 77978150488493595035746308)) (node (lf 11342749859) (lf 963872580610506757) (lf 11342749859) (lf 11342749859)) (node (lf 7047028805) (lf 1135020364117164086) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243913) (lf 828744801452490774) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403045515) (lf 3391803) (lf 8191147090228696973344) (lf 10403045515)) (node (lf 15906349233) (lf 1117012563415990362) (lf 15906349233) (lf 15906349233)) (node (lf 131405666967695) (lf 8855473085556978401338) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389533805) (lf 1022425978070679588) (lf 8389533805) (lf 8389533805))) (node (node (lf 10134659219) (lf 3260777) (lf 1153024870511509552) (lf 10134659219)) (node (lf 3825508373) (lf 1080966175754420282) (lf 3825508373) (lf 3825508373)) (node (lf 65427317923927) (lf 8855464093750886432854) (lf 65427317923927) (lf 65427317923927)) (node (lf 974899) (lf 891820485003231300) (lf 974899) (lf 974899))) (node (node (lf 8043618172539877081226) (lf 113260301967438) (lf 140750105542716) (lf 8043618172539877081226)) (node (lf 105015844126878) (lf 8855274920576303972398) (lf 105015844126878) (lf 105015844126878)) (node (lf 17114587295) (lf 747674510601535500) (lf 17114587295) (lf 17114587295)) (node (lf 9445854497302812360888) (lf 6124994650483552600078) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 172037) (lf 3195157) (lf 855785094336938006) (lf 172037)) (node (lf 783718705347707014) (lf 981896878013235276) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13758980291) (lf 1080989262411497526) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803303) (lf 1022407285701640218) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13758505101) (lf 3342661) (lf 104464342777888) (lf 13758505101)) (node (lf 11142049619144025096206) (lf 1144039658738401380) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 62127843418185) (lf 9298122895628379537484) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211047) (lf 140752723427366) (lf 7584211047) (lf 7584211047))) (node (node (lf 47832447000599) (lf 3424627) (lf 140749300269104) (lf 47832447000599)) (node (lf 1515577) (lf 1035941174596911182) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 9150612001129799385178) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056371) (lf 6644531288) (lf 2056371) (lf 2056371))) (node (node (lf 103364831641740) (lf 139648581017726) (lf 1153035866970128452) (lf 103364831641740)) (node (lf 4765294659) (lf 8486466139891008454702) (lf 4765294659) (lf 4765294659)) (node (lf 17181688016) (lf 1044959917515800588) (lf 17181688016) (lf 17181688016)) (node (lf 14020088513050675347516) (lf 7674593210272011567118) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 139271) (lf 3244321) (lf 8191246163922941165590) (lf 139271)) (node (lf 11342766245) (lf 981897977524863054) (lf 11342766245) (lf 11342766245)) (node (lf 100344827885064449117683724) (lf 8043699252721969889338) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579047833768) (lf 1022407286104293408) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7600842263877932630150) (lf 3342673) (lf 1153043561135718432) (lf 7600842263877932630150)) (node (lf 7010555477762724118670) (lf 1144052852273938437) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432081) (lf 9372062994310682837068) (lf 14027432081) (lf 14027432081)) (node (lf 16040911023) (lf 1022420481854636088) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410071) (lf 3473789) (lf 1044939579503476792) (lf 3825410071)) (node (lf 136351858360472) (lf 1144034162723766362) (lf 136351858360472) (lf 136351858360472)) (node (lf 52232909905947) (lf 9298276031209849946212) (lf 52232909905947) (lf 52232909905947)) (node (lf 2072821) (lf 5903633720499123699724) (lf 2072821) (lf 2072821))) (node (node (lf 105014031999119) (lf 1135002771930857477) (lf 999913472794493008) (lf 105014031999119)) (node (lf 15369576645) (lf 9298194936729743179822) (lf 15369576645) (lf 15369576645)) (node (lf 107598678076773038304280644) (lf 1022425976594284558) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358887615) (lf 140750240202766) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1646727) (lf 3457327) (lf 6936804518712649908250) (lf 1646727)) (node (lf 1532075) (lf 1035945571099918422) (lf 1532075) (lf 1532075)) (node (lf 52232238784583) (lf 8486466146488078221370) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941731) (lf 87967574753312) (lf 1941731) (lf 1941731))) (node (node (lf 11879456911) (lf 3342685) (lf 1153024869840420902) (lf 11879456911)) (node (lf 132503030849705) (lf 112160789856310) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 9371972923417646891086) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314385) (lf 124807321976892) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 50031738707987) (lf 125353386082309) (lf 999900278654992440) (lf 50031738707987)) (node (lf 9224227824150619963546) (lf 918829986595913774) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 191323345494092) (lf 138000521257008) (lf 191323345494092) (lf 191323345494092)) (node (lf 17114783975) (lf 855787292689137676) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805829777) (lf 126452897726518) (lf 10805829777) (lf 10805829777)) (node (lf 118211393151171) (lf 1144016568389681206) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563297027211302) (lf 846758100450377748) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 17249050873) (lf 140747018567694) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138823) (lf 3195149) (lf 140747421220884) (lf 1138823)) (node (lf 1368103) (lf 1035930177937129530) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1035945568885194806) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227529) (lf 882787996981035030) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624369291) (lf 3522875) (lf 7305739403486046912544) (lf 13624369291)) (node (lf 15906152589) (lf 1144034160575987719) (lf 15906152589) (lf 15906152589)) (node (lf 122609439662223) (lf 9150666026733141884986) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389501005) (lf 90166598008868) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403111059) (lf 3391851) (lf 999903582692818992) (lf 10403111059)) (node (lf 11363716799950966112276) (lf 927853684028194892) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 52232641372183) (lf 8855473100950141190230) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 140754334285892) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094669) (lf 119857371734106) (lf 108864402587718) (lf 10403094669)) (node (lf 139650795946142) (lf 7896125293534955274286) (lf 139650795946142) (lf 139650795946142)) (node (lf 140202699612367) (lf 828739303894351884) (lf 140202699612367) (lf 140202699612367)) (node (lf 1153058410180968632) (lf 8191029986742780477454) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 1220741) (lf 3326229) (lf 8191183113528157863958) (lf 1220741)) (node (lf 1035923583015338118) (lf 1035940073541779532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698537163) (lf 1080990361923141686) (lf 14698537163) (lf 14698537163)) (node (lf 136904835915945) (lf 1022418280818081818) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961448974183116652550) (lf 3342663) (lf 7305793446681575456800) (lf 9961448974183116652550)) (node (lf 97318524510375) (lf 1135033558256893957) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396716465226540187664) (lf 9150566957436944203852) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523735143) (lf 846773493613166640) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256777044238889312262) (lf 3375481) (lf 855787295641927736) (lf 10256777044238889312262)) (node (lf 8120639543) (lf 1144027565653999694) (lf 8120639543) (lf 8120639543)) (node (lf 66526426882121) (lf 9371981937213971415130) (lf 66526426882121) (lf 66526426882121)) (node (lf 9224480056518695862450) (lf 17181728856) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606352326811) (lf 837765197262700590) (lf 936857580318883910) (lf 122606352326811)) (node (lf 13624729795) (lf 9371909855430677545006) (lf 13624729795) (lf 13624729795)) (node (lf 140752388227232) (lf 1022399588314824718) (lf 140752388227232) (lf 140752388227232)) (node (lf 1153060609606975724) (lf 8560081961807954444302) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 139269) (lf 3178789) (lf 8191291199919214952470) (lf 139269)) (node (lf 11879653541) (lf 1080977169327194190) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082829) (lf 9150503897146556252218) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007725) (lf 1022413883174158368) (lf 1007725) (lf 1007725))) (node (node (lf 1140973581) (lf 3227993) (lf 1044939578161299492) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 95668115259438) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855378520966094717072) (lf 8855401038958056620110) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974385) (lf 891813887933464632) (lf 1974385) (lf 1974385))) (node (node (lf 5972893717) (lf 3383707) (lf 891813887195267128) (lf 5972893717)) (node (lf 11585104750433446281258) (lf 1144039660281905252) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 104576584816600607743361050) (lf 9298240003512342544486) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147495) (lf 6936696424625011425292) (lf 8121147495) (lf 8121147495))) (node (node (lf 7010483411371519295630) (lf 102263641554998) (lf 1153043564356943952) (lf 7010483411371519295630)) (node (lf 47834058006599) (lf 9298276001523035996206) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076771388835266596) (lf 140752723230734) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 9445881521099734106334) (lf 891790797719519246) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1384601) (lf 3260721) (lf 8191183115727181119514) (lf 1384601)) (node (lf 11745452171) (lf 1135024762163740677) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465414) (lf 9371909862027747311674) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958115) (lf 1044959918857977888) (lf 1958115) (lf 1958115))) (node (node (lf 14026940557) (lf 3375461) (lf 8560181054193896308774) (lf 14026940557)) (node (lf 1080961229026295952) (lf 125354929586230) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16443285653) (lf 9150666037728258162766) (lf 16443285653) (lf 16443285653)) (node (lf 9445818464107210014928) (lf 103360737509436) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1270064576834265098) (lf 139647037456389) (lf 1153043562746331192) (lf 1270064576834265098)) (node (lf 499771) (lf 1026916379263418414) (lf 499771) (lf 499771)) (node (lf 69825364451407) (lf 639588119544446988) (lf 69825364451407) (lf 69825364451407)) (node (lf 66527500640313) (lf 1153029266142167052) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2886000675) (lf 136347495350277) (lf 2886000675) (lf 2886000675)) (node (lf 7896134315035445444742) (lf 1026932871938015286) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608413863) (lf 81370504953876) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162371) (lf 5903633724897170210836) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 855785094202720276) (lf 548869)) (node (lf 12013854883) (lf 138547525812278) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1144026463994478646) (lf 1646665) (lf 1646665)) (node (lf 8781695141208057757862) (lf 140754333892628) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812045835) (lf 3522869) (lf 140750240301082) (lf 1812045835)) (node (lf 11879669901) (lf 1026940570734198874) (lf 11879669901) (lf 11879669901)) (node (lf 122609573945547) (lf 9298140900131284402234) (lf 122609573945547) (lf 122609573945547)) (node (lf 1859755) (lf 828752498033885220) (lf 1859755) (lf 1859755))) (node (node (lf 1204243) (lf 3408231) (lf 1153043561538371622) (lf 1204243)) (node (lf 3691405347) (lf 139648580960310) (lf 3691405347) (lf 3691405347)) (node (lf 134154513055892) (lf 9372081009808703979598) (lf 134154513055892) (lf 134154513055892)) (node (lf 9445818463007429755056) (lf 140752723607612) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12550627475) (lf 102265185058821) (lf 140750240579644) (lf 12550627475)) (node (lf 16980091067) (lf 1144009971319881774) (lf 16980091067) (lf 16980091067)) (node (lf 17114587355) (lf 1022399588180606988) (lf 17114587355) (lf 17114587355)) (node (lf 141303956299961) (lf 1153035863212032012) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1335435) (lf 3162383) (lf 720658409657204758) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1135009369739460666) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077641) (lf 1026940568519524406) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642281) (lf 1022439171270885398) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1207006482449645572) (lf 3473729) (lf 8560118000500578123808) (lf 1207006482449645572)) (node (lf 1062952877965000844) (lf 1080989263955099748) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8781650092566125297806) (lf 9372080998813587701818) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484325) (lf 846767996055027750) (lf 16980484325) (lf 16980484325))) (node (node (lf 7748434236364146507923) (lf 3441009) (lf 1153029268558086192) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 1080976071359070284) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 9298239994716249522262) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007219) (lf 140750776721478) (lf 2007219) (lf 2007219))) (node (node (lf 12684894349) (lf 131951999639664) (lf 1044949475510779984) (lf 12684894349)) (node (lf 3825606689) (lf 7896134300734210031662) (lf 3825606689) (lf 3825606689)) (node (lf 140202699579551) (lf 124807321583628) (lf 140202699579551) (lf 140202699579551)) (node (lf 1007675) (lf 6493974567954688507918) (lf 1007675) (lf 1007675)))) (node (node (node (lf 188423) (lf 3326231) (lf 846759199492243478) (lf 188423)) (node (lf 7046766631) (lf 1117004866834595916) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 1135039055815114806) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 84669039837210) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113810124972175) (lf 3440975) (lf 8560181050895361425440) (lf 113810124972175)) (node (lf 131403519221927) (lf 1135039056553410672) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178595529) (lf 9371972922318135263308) (lf 132505178595529) (lf 132505178595529)) (node (lf 7449731119) (lf 891809489886953520) (lf 7449731119) (lf 7449731119))) (node (node (lf 7895918115861830975622) (lf 3539321) (lf 8560136028093227171896) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 1135024764445753430) (lf 8120639529) (lf 8120639529)) (node (lf 12691900403601495359512) (lf 9372063002007264231514) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8389566565) (lf 140753059471464) (lf 8389566565) (lf 8389566565))) (node (node (lf 122608365609119) (lf 927837189810274350) (lf 1044943972181147718) (lf 122608365609119)) (node (lf 55530505183301) (lf 8486529190285791756334) (lf 55530505183301) (lf 55530505183301)) (node (lf 811043) (lf 1022407284896333838) (lf 811043) (lf 811043)) (node (lf 14093884496544902529118) (lf 7674674275065304383502) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 335897) (lf 3326245) (lf 8560289131788860375062) (lf 335897)) (node (lf 15637881001) (lf 1135020364117164039) (lf 15637881001) (lf 15637881001)) (node (lf 1062963875027697860) (lf 8486430117691059191866) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 909355) (lf 124807321747488) (lf 909355) (lf 909355))) (node (node (lf 3288473613) (lf 3391835) (lf 6789194543922755797030) (lf 3288473613)) (node (lf 7583703087) (lf 981880386882322478) (lf 7583703087) (lf 7583703087)) (node (lf 6107586579) (lf 8486484171881704013902) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488242360368) (lf 1130525564609478712) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805780631) (lf 3539327) (lf 8191291218610912624696) (lf 10805780631)) (node (lf 105016045559987) (lf 1117024659587399792) (lf 105016045559987) (lf 105016045559987)) (node (lf 1126021967331868826) (lf 9298276037806919712880) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8523800631) (lf 6936768482219049484300) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191210140077751713934) (lf 117656804573238) (lf 140752387293276) (lf 8191210140077751713934)) (node (lf 98530627489893313900199942) (lf 963872580610506806) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229092) (lf 1022405086275698708) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304359002361) (lf 936826793993306126) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 155659) (lf 3178761) (lf 1153024868632461332) (lf 155659)) (node (lf 6778298403) (lf 139647037456438) (lf 6778298403) (lf 6778298403)) (node (lf 7047028807) (lf 1035941170838618166) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 738672808904917014) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403029131) (lf 3473719) (lf 747685504979615776) (lf 10403029131)) (node (lf 11879620749) (lf 1080983764853276679) (lf 11879620749) (lf 11879620749)) (node (lf 114912858267791) (lf 9150611983537613340730) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224444023323630321834) (lf 104464611303460) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5570207763) (lf 3178857) (lf 8560118009296671146032) (lf 5570207763)) (node (lf 3825623077) (lf 981886983952089146) (lf 3825623077) (lf 3825623077)) (node (lf 48934106587207) (lf 9298140915524447191126) (lf 48934106587207) (lf 48934106587207)) (node (lf 958515) (lf 16845881436) (lf 958515) (lf 958515))) (node (node (lf 14698373275) (lf 112160790339660) (lf 1153030368875036732) (lf 14698373275)) (node (lf 140200551866543) (lf 8043618181331607306286) (lf 140200551866543) (lf 140200551866543)) (node (lf 14967038111) (lf 1022405085738827788) (lf 14967038111) (lf 14967038111)) (node (lf 136905641238713) (lf 8191020979543525720078) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1597603) (lf 3293455) (lf 1153012774138593302) (lf 1597603)) (node (lf 127004935774371) (lf 927853682484691020) (lf 127004935774371) (lf 127004935774371)) (node (lf 5167996939) (lf 1135026961187029046) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404901) (lf 720660609418657818) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13758472331) (lf 3195205) (lf 1153024869437767712) (lf 13758472331)) (node (lf 26941189349391) (lf 1135032458745249797) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434573) (lf 8486466156383682871372) (lf 62127843434573) (lf 62127843434573)) (node (lf 2072813) (lf 882796793074057254) (lf 2072813) (lf 2072813))) (node (node (lf 1220755) (lf 3539313) (lf 1044931877553242160) (lf 1220755)) (node (lf 93696104703966975552176150) (lf 963883580558852174) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116066455) (lf 9372081014206750490710) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023603) (lf 1044959922079203408) (lf 2023603) (lf 2023603))) (node (node (lf 103364831690900) (lf 138549069316103) (lf 17181425756) (lf 103364831690900)) (node (lf 175925618933792) (lf 9298086850338686091310) (lf 175925618933792) (lf 175925618933792)) (node (lf 14966988961) (lf 76972458442764) (lf 14966988961) (lf 14966988961)) (node (lf 2056379) (lf 1153009475066789902) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1237127) (lf 3277083) (lf 140750240268310) (lf 1237127)) (node (lf 3825606697) (lf 1144026463994478597) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140365) (lf 1144052852273938486) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150666052579048063144) (lf 1044959918455324698) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113811198828687) (lf 3211601) (lf 1044923081460219936) (lf 113811198828687)) (node (lf 105015105904783) (lf 1135043454599921784) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432137) (lf 9150666036628746534988) (lf 14027432137) (lf 14027432137)) (node (lf 16175194287) (lf 140752723509296) (lf 16175194287) (lf 16175194287))) (node (node (lf 1253401) (lf 3391869) (lf 104465953390648) (lf 1253401)) (node (lf 16644513944) (lf 1080983767940464730) (lf 16644513944) (lf 16644513944)) (node (lf 52233044189267) (lf 9150666049822886068324) (lf 52233044189267) (lf 52233044189267)) (node (lf 16712114405) (lf 7674485122781442850828) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014032031887) (lf 1026916381612605486) (lf 8560289158177139441734) (lf 105014032031887)) (node (lf 13758931139) (lf 9371972905825460846638) (lf 13758931139) (lf 13758931139)) (node (lf 1859747) (lf 1022418280012775438) (lf 1859747) (lf 1859747)) (node (lf 14093884496544902529118) (lf 7674692289463813898254) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1187975) (lf 3309863) (lf 6789194537325686030362) (lf 1187975)) (node (lf 3959775243) (lf 981902372551442437) (lf 3959775243) (lf 3959775243)) (node (lf 1062963875027648652) (lf 9371873833230728282170) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 614443) (lf 1022431475360464928) (lf 614443) (lf 614443))) (node (node (lf 5436219409) (lf 3539291) (lf 855785095410679846) (lf 5436219409)) (node (lf 11879702697) (lf 1135002774213197870) (lf 11879702697) (lf 11879702697)) (node (lf 1728659) (lf 8855464089352839921742) (lf 1728659) (lf 1728659)) (node (lf 141303419363537) (lf 140752723574840) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12416458905) (lf 113258757996549) (lf 999900278654959672) (lf 12416458905)) (node (lf 105015911211163) (lf 1144050655398183032) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725718605901) (lf 137998105337868) (lf 68725718605901) (lf 68725718605901)) (node (lf 17114800375) (lf 8191183108030599725068) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805829777) (lf 125351036895239) (lf 10805829777) (lf 10805829777)) (node (lf 118211393167559) (lf 1080966172666970166) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273252903) (lf 792714904921833492) (lf 57731273252903) (lf 57731273252903)) (node (lf 17249067257) (lf 1044913185855569934) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1153030366190682132) (lf 1138821)) (node (lf 15369281699) (lf 963872583899070522) (lf 15369281699) (lf 15369281699)) (node (lf 5973352521) (lf 1144027563506122806) (lf 5973352521) (lf 5973352521)) (node (lf 66527500755017) (lf 1022418280549646358) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476787339) (lf 3440955) (lf 1153018272367902752) (lf 11476787339)) (node (lf 15906250893) (lf 1135026961187028997) (lf 15906250893) (lf 15906250893)) (node (lf 122609439695047) (lf 9150620990736868098106) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194637) (lf 1022431475628900388) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403094675) (lf 3309929) (lf 936853187909517360) (lf 10403094675)) (node (lf 4093943829) (lf 1116994972773449786) (lf 4093943829) (lf 4093943829)) (node (lf 52232775720983) (lf 9150611998930776129622) (lf 52232775720983) (lf 52232775720983)) (node (lf 811091) (lf 107758784020548) (lf 811091) (lf 811091))) (node (node (lf 10805797013) (lf 117658348077061) (lf 140750105575484) (lf 10805797013)) (node (lf 139650796044462) (lf 9150422825756193669166) (lf 139650796044462) (lf 139650796044462)) (node (lf 122610245099727) (lf 1022408384273760268) (lf 122610245099727) (lf 122610245099727)) (node (lf 1153058410315284664) (lf 6789077437138304417806) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 303109) (lf 3227925) (lf 7305739397988488773654) (lf 303109)) (node (lf 8486285992611741450374) (lf 1026932871938015237) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698520779) (lf 1117018059967332406) (lf 14698520779) (lf 14698520779)) (node (lf 132506789404873) (lf 747682207182929946) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1679501) (lf 3162439) (lf 104464342810656) (lf 1679501)) (node (lf 11142328842871013457958) (lf 1080990361923141637) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 62127843418129) (lf 9371909871923351961676) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523751535) (lf 140754334040102) (lf 8523751535) (lf 8523751535))) (node (node (lf 10256632912558071889926) (lf 3473779) (lf 8560289146082511536176) (lf 10256632912558071889926)) (node (lf 466999) (lf 1080977170870698062) (lf 466999) (lf 466999)) (node (lf 1108003719927611542) (lf 9298185953719744233562) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859795) (lf 124809468690520) (lf 1859795) (lf 1859795))) (node (node (lf 88521357615255) (lf 139648581034110) (lf 140750642413636) (lf 88521357615255)) (node (lf 13356277955) (lf 8855401021365870575662) (lf 13356277955) (lf 13356277955)) (node (lf 14899871904) (lf 140754333827084) (lf 14899871904) (lf 14899871904)) (node (lf 14020088513050675216444) (lf 1153012773601722382) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 204807) (lf 3277089) (lf 8560181045397803286550) (lf 204807)) (node (lf 11879653543) (lf 1026933973798649934) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947084) (lf 8412634134196832010298) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052578913616040) (lf 747685505717813280) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7600842271574581174406) (lf 3424599) (lf 1153012775078117412) (lf 7600842271574581174406)) (node (lf 8781505959783715651750) (lf 1144052852743716988) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579089) (lf 9372081008709192351820) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718415) (lf 104465953480760) (lf 17114718415) (lf 17114718415))) (node (node (lf 5972893719) (lf 3506557) (lf 140750240546872) (lf 5972893719)) (node (lf 1531963) (lf 1080989265498603620) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 9372063007504822370404) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2007269) (lf 1153003977374351372) (lf 2007269) (lf 2007269))) (node (node (lf 122606218043535) (lf 1135002771930857479) (lf 999913472794525776) (lf 122606218043535)) (node (lf 15369609413) (lf 9150666020136072118318) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076773038304280612) (lf 1022431474152505358) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358756543) (lf 1153029266276384782) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1253521) (lf 3522863) (lf 855785094605373466) (lf 1253521)) (node (lf 1400971) (lf 1080981565829988357) (lf 1400971) (lf 1400971)) (node (lf 44535523106831) (lf 8855401027962940342330) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056429) (lf 124805307924512) (lf 2056429) (lf 2056429))) (node (node (lf 14026940559) (lf 3162463) (lf 891817190964641830) (lf 14026940559)) (node (lf 132503030849681) (lf 113260301500470) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698569923) (lf 8855473096552094679118) (lf 14698569923) (lf 14698569923)) (node (lf 141303419314353) (lf 882808887701962812) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1270046982567772170) (lf 131950455947269) (lf 1044936275599786040) (lf 1270046982567772170)) (node (lf 9224218816401005428890) (lf 927837185984872494) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826911) (lf 138001058127928) (lf 1826911) (lf 1826911)) (node (lf 17114783959) (lf 1153024868095590412) (lf 17114783959) (lf 17114783959))) (node (node (lf 1319065) (lf 131948911968261) (lf 1319065) (lf 1319065)) (node (lf 127007486173379) (lf 927853678659469366) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777095) (lf 1022420479438716948) (lf 131407277777095) (lf 131407277777095)) (node (lf 17249050865) (lf 8560289127390813863950) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 6125039690877872898070) (lf 1204359)) (node (lf 30239724216359) (lf 1080966174210916410) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399367) (lf 1080981565829988406) (lf 14027399367) (lf 14027399367)) (node (lf 62129454227497) (lf 1022425977131155478) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7453250302387237781643) (lf 3350935) (lf 7674674284960909033504) (lf 7453250302387237781643)) (node (lf 15906349197) (lf 1144034161180262490) (lf 15906349197) (lf 15906349197)) (node (lf 131405532684431) (lf 9298239979323086733370) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177957) (lf 1044959919126413348) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013723795) (lf 3457387) (lf 1044939578966605872) (lf 12013723795)) (node (lf 11363716797751540088852) (lf 963882481047224396) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 103367511432038939215151174) (lf 9150621006130030886998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023669) (lf 1022431477910601798) (lf 2023669) (lf 2023669))) (node (node (lf 12684845205) (lf 125354929872996) (lf 999907981678854214) (lf 12684845205)) (node (lf 1144019321196232862) (lf 8855355985369596788782) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 122610245034143) (lf 1022418279878557708) (lf 122610245034143) (lf 122610245034143)) (node (lf 2056315) (lf 8559964868217642598414) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1351813) (lf 3162391) (lf 8560117995003019984918) (lf 1351813)) (node (lf 1384489) (lf 1080976068271767557) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 1117019159478976566) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803301) (lf 1130504671874973722) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9961593089371192508422) (lf 3375437) (lf 8560172043696106668064) (lf 9961593089371192508422)) (node (lf 105015240155307) (lf 1135033558995271782) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396716465226405969936) (lf 9298140910026889052236) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7449927759) (lf 1022420481317765168) (lf 7449927759) (lf 7449927759))) (node (node (lf 87421443301523) (lf 3408249) (lf 7231970454783723536440) (lf 87421443301523)) (node (lf 66524279136297) (lf 981902377114878038) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882073) (lf 9150666044325327929434) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007157) (lf 17181925464) (lf 2007157) (lf 2007157))) (node (node (lf 88521357582479) (lf 918829986595848197) (lf 8191291226307494019142) (lf 88521357582479)) (node (lf 14161600707) (lf 8855419035764380090414) (lf 14161600707) (lf 14161600707)) (node (lf 17181573280) (lf 693632414584619022) (lf 17181573280) (lf 17181573280)) (node (lf 9445872513900345131196) (lf 1153018271159943182) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 335877) (lf 3195173) (lf 1153035863883120662) (lf 335877)) (node (lf 12416524453) (lf 1117005965339246597) (lf 12416524453) (lf 12416524453)) (node (lf 112713566560397) (lf 9298077849736501100602) (lf 112713566560397) (lf 112713566560397)) (node (lf 893003) (lf 828750299010629664) (lf 893003) (lf 893003))) (node (node (lf 2214731791) (lf 3277145) (lf 140750240383012) (lf 2214731791)) (node (lf 8781505959233624260750) (lf 837765198806204462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 9150548944137946316878) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 1022425979412856888) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825475609) (lf 3408255) (lf 8191246182614638837816) (lf 3825475609)) (node (lf 11585104750433446281242) (lf 1080990365010231398) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 104576584825607806998102042) (lf 9372026979807314968678) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147479) (lf 7305631306099873546252) (lf 8121147479) (lf 8121147479))) (node (node (lf 8191075032088930599054) (lf 112155286749189) (lf 1153049061915164752) (lf 8191075032088930599054)) (node (lf 56630151028807) (lf 9372062977818008420398) (lf 56630151028807) (lf 56630151028807)) (node (lf 130307766132933) (lf 140754333843470) (lf 130307766132933) (lf 130307766132933)) (node (lf 9445881521099734106302) (lf 8191246159524894654478) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1646745) (lf 3309873) (lf 1153022670011826202) (lf 1646745)) (node (lf 12550758563) (lf 1135024762902249558) (lf 12550758563) (lf 12550758563)) (node (lf 100949364581849158054887438) (lf 8412697184591615311930) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056431) (lf 140752723378208) (lf 2056431) (lf 2056431))) (node (node (lf 11879587985) (lf 3391845) (lf 1153030367398641702) (lf 11879587985)) (node (lf 1466419) (lf 126454441230390) (lf 1466419) (lf 1466419)) (node (lf 16376283332) (lf 9298239990318203011150) (lf 16376283332) (lf 16376283332)) (node (lf 9445818464107210014896) (lf 999902478013808700) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671579283) (lf 95668115922990) (lf 1153049060304551992) (lf 10671579283)) (node (lf 8389107771) (lf 1035923578652377134) (lf 8389107771) (lf 8389107771)) (node (lf 69825364418639) (lf 1022395190134030348) (lf 69825364418639) (lf 69825364418639)) (node (lf 13872496543863466164312) (lf 891789697939456012) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11208532131) (lf 136347495350279) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 1035940071326974006) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 999880487781253140) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195139) (lf 675621313871790100) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p37422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d0432482670e6236dc93f534d8e661c842814815902a04ac4908838a69710349a1c54b24e301b493888dea4ff19fc38187330d161c8427f850302da01040d482a5043600bc01083d909ae020a6dbc7330e4249fc39893410df23ccc1708635066a0dec3448db708d64d0a9a2d34510254d2620b81610a9612fc9a3c8dd268b24ec4685343a686113c7a153438f56330c663933f25a14d0639487210f25218649d88608e631cc433f87210c7e1bfc14685e6a67f47e41d4533d8afa338299dc2f326731b3c16d51f582aa058c29045098f5247d2280c5010e4a1422992c7ad0ad2159c3409324a66f0efc1db84fea66b060c900c38524014cce185830908694b1e3d586d9258d227644e88ab11dd4cc63d587750da21f7a997c7a725cd4a063d4928091af250c46b532d89d61592960c6b70af61d94960532b91562272945c88f121724ac48546718ce24a2c44c495b92b6224c3e4c7a30f921c541ae5329a45e2532993c2e105ad4c9639687e4a50f1e9c94348c592ba2312946c5c325194c8e3b186bd0f8d4c8607a80d2a63f1a1439b856aa63b0f942f8531b8e4e0c2427f83cf00614c6630786e2a3e31ebc8f8531784c60d5295cc4c3094947be2128082a3db1ebc8f6837723de0c2418592b8909325244245315a4e201b28f6c7af0d1a09fc14091eca627138429053118d461bf2987c6b70f8d247e48f8670a61b1b2c3ee530b8d9e0b5a90dc18f24354c263bb87dca56f1e843b287ca929f1ebc39d830906164adc2b64807900e253a983c4af0dc9486e3d7921aa60b1a94269846aa53f1e94216869d253d2036406894d0f694c0e13d868ea603033c25352ff87ae119a97ec7b10ff54bee26985b6a5f313542db52f78e4e1cec28152f58f5e09ec1c786d906e21cbc3f252f18d624bc2979c275070a4bc605b82a691cb257447247cd8f461f32977c3890f5e1d543e052ed8d861f32975c6cb0fc54ba64a7895111454b9e3b387caa5cb13a429a52e3823a0532970c7550a054b7e27684ef00614b763d783910fc914e649186e4845b08b416f45338a721cb429952db8d8a4b663d187670f914b5e21f843b00614b563d187b325a721dc968c7a30ec61af43e445f58b8617d2967c5cb0da60fec3bc860aa59b07c4965c4c10b6d4b2621992a2a58f0e3c3ef52c584b609542f352c38b96173c11b52c1923a1f1a48dc80d123619c2476c671129a257448d4809901223b295fc69d257b15bc2be87a325761ecc4a6880d11ca256c90b52bb8afa10c436187a30e121c343e3922b0aad239e4a888e6a573110c95bc44100611f0e35587af070e1d4c3e14435887210d4018522ba456239a95ad29112c14ace2e685cf00614ac63b2857f0f8d4abe4aa88c192562302956c4ad094d4aae37192a9929e254449252a7a3ee248a952c4e90a6d4a8e358925ca5431614253529f92be201c473895b101a25342b787b30e1a155a94ec6b725371e8c3e452998b921d4c35385e6a52f1724355925ca52b02dc1524877a4f2256a405c80b10ed4a4e1d0832aa523250c484528f84d60ada1a7c34f0ce14a361f285f4a4eb1f3c93a82b6a51724ac48f5289816e0aa2943c30506b94a1627885308f8f1e8c3e35283895a1b82940c7550f7949fe0d48502a4fb09ac17382b6a4f7239493cc95d129949de3d187cf24ea0aea43ac92b10e949d643a892b12c549ce06c80d7004a01dc0a35271924220522fcc3b707fd0b1e02885f9058e08da937c03f04aa07fc10d526d80a2095c1618234a4d720d4934c94b10a505f6278856682f705f4007817a8237046c08c873ca4cf107c24684dca4cb16c42d78702a187430c862840b2195430e20684172185498e01e816d010549862fe842124a517fe2e585ff0d1d497e02983bd08660ff285fc25704aa0a8a85ed0bd218e102485f50bd881e105485e4497892e0ef41fe525d8f5e09d4347524f84e2493a929c05124a5496e0288259010549661ca86d90731495e13886b124ab10dc3475253847200bc20052518a52149439e524f8daa0b62926c0530842020a925c5cb0f561dd439e5249884e1e4437a865490bf252c42f401b80a2006a923c25500a207fc11c52458586490a00dc2390036020a921c05104ae08ea45bc949116d49062678082a47f07c491ec5950b7148ee2138082a47348d43dd9237929a2034449893106ba19ac38e52358cb6198438e835d126a250c44b523389d648463d68585242148c636d84aaa45f2574449522d8f460c143b38365241a1f22915c80712bd47ae8f5856ca4530fd40185227866e0eaa912c6af24471ea43e152218f520e2c3e1521f83c20b240ef521d8b92179290dc4eb0acd48663d684370ad5485e3d186c308621f1c3898556a42b259c909c3ad1153202c45445978f5a13c42cb9211887a1592907c5c907ae17aa904c7a3241d22563d19209101a25349028895100e257c907c7cb0f9a1c2432c87b4a40b0d7c3879204a41b257c905c951112948263d1889312b60d7c38a87caa40f0c0c1ae520586c219843da5203884a1952900c27506e947fe413894911992476338895f069f254448e434d869e01f41a651fd8e821a743da51fb8e8a0d0c3c151f9914247de4ae895aa3eb1d543e151f3901225928f8c18f23df15ac39d8376a3db15ac8f5c4f709f200c2327c3bd0809193632680810c9d) (ReplayFast.packedGroup 6 0x4c363d5930ca6131eac98442c784ae0b1a962c5c9258917e602985f8a5c7013c97152b18d864ac20bec7ad02f9125e0298496a4c3096c930524984ce492211ac051046908de02882368473014411c423d80a208f2200c05308011016029840487ff014c1ff43fd80a60ff2201c0530805193e029864e8fc31eac3f047df8f561f7a3f1c7ab0fc51f763d587dc8fcb1eac3f2423b80a208ea2b4c7ad0ad1159e3d6856686f31ebc1bc456d8f5a15b22b2c7ad0ac915ae3d6856a8f831eb4996460b8f521f02105c5cf04150f0e2e683c281ab013406a40d9809a0362304c5cb0c15051e02781468293013c0a4414d809e05320a5c04f0295035e02680d681a3013406840d3809a034a0a2c04f0289179e2e485e68bd317242f446078b961822302c5cb0c0d180e2e586048437172c301403f807e086a1ecc04107b10dc63d7837086e71ebc1b943758f5e0dd21bbc7af06ed17ae2e485ea8f7f1ea43df47bd8f521ef29e0c04d27814ed63d093b4a75f1e849d750b1807e42c22f2c69f0bc94c7e3d6931ea587014496147fd8ffa00529e6c0d1012e4f2e04c868ea7932f741738d66877f10042e683bf0e794f1e343828104fe1cf4279c4f309ea00c29e2c6870d0a027c95953c3a15e45241d39114a3e700b4012844491971af42f947cf8f461b0c24087cf23e6232a9e0c0f709124ee29dfc27101ee03f416c924705494ef624283bd07fd4eee391872b0f254ee604c80d2a76f013402882d8a76b1e943d38c86a7672cec2bf8b46a7631d3c31f8792a75f1e943d18d48a75b014c29953ab8b82170c6a5539585f64e5286ad17d074e43529d4c7630eca34829d3cfd5056243ea9d2c77327471d443cb53a18d8a1af45ea479d8ea214123cdc79b0e3e1e729cfc43f0196027a9cec1690f2d4e6e3668433094d4e663a884eb0e7942c6039802104353eae8588fab08ee42ca9cbc7510f254e5636684cd0e0520363d0880ca72747dc47e53918b861b043b582230be5256e3d0895aa71f1d1c34c87b58f421ed29c3c5cb270d4e3636684c9095147e68fc83aaa7170cdc8ab538984d64a1a3dbc7a10f6d481e1359206a70f18d43b88f3ea70b0a1434752798d9a1324381455989c215ec2ac495b8f6a49e44ad48c992562322449c57b0f8d20364068892a70725649c0c8a907514b4e3d092d30f694dfe181831aa6fb0c3439e50ef866e43ba9bdd28b26cd4dde01e80410a014dd613882a4a6cf0c0419b832aa6c321d444c4eb384823aca9aad36100d94d16036936101514d0636587de9e7f1b243024f33a45e2282795c6cd09921bf2703c7730f2517962e485e4921324244a188c68bcb1d3c31f85e48a93152439987211c0d240e49589029c0f00f40208504904f01144a48827017d216e35e85f0902724ec409806c8e6323540f5889f10b519fe9a2806c8a9315249aa93410c9619fc398870326ce1b7470349019202250c4a94f1d810a011405f8e81904e2524716c85103d5381e79987210e524de474080ed0ef63cfc20b8161097a234446ec93b11ba152a2a4c7210e524d549a0864b0cfe1cc4381936726f218d436e877b08e23ccc74080ed0f2e3cfc20b81610a92100c9ba8f2b01ea012c041926302d2381c9bb8e2c8a933ccc79f841708e21ccc394850b0a92237449d88d1097e3c749ba853701ea3d0e0b480829e3b17e478e84491e854de69ab8796a6ef042428c854902724dce46c883f929220fa9abc16f26ad4d9e33f8689009a014c252936726ea4dca499c95112661c729bacf331e5611dc6ef53738e66013c02987290a6e294c79f85191e554d9e0278e2c9ca311dc28c8a528e634d0432593550df21cc472887290e421e5c39992630a05205640a806c9d6f07ac9b388429ca33cfc76887330e521a2c33f804f009a01440298e2d1bbe3adc16c8f2b0a6e0ac428c89ca906b236c3cfc94b10691cc639893411ca21be430681010f3d4d96209854a8f3f3b443cf8e80a6c701b40519361a6b220423cfc7470d3217043cf87330e4213fc1e285d51202250c4a983a50f6949a608481389ca31ca43908e510f2d2076934881ca6bf136c0414f458ec61dac6274f13865a3ab64b0888d92862232728d3410cfe4d8438186350c961cc49aa93751d5a01c40a7816f02da05a49af9365047200bc78993631ca13c4e2e887330e42130c9b94e51a6be4d943d787ab1e260e647a281d31ca14dd633f936109b61c0a9b1c7330e5215dc29a9362a6e70f642824ead8d1619fc041925b009a0b6475653718e9624d64a189350e39220e4a888829ca30ab478982d11ca23a029b7c93b11b939467688ddf1ca203ac9b6c045011207ac05e885126d72524413536991ba4d9e49d8854a6cb1eac39987290d1619fc3d782d905ae0e640ed80cf0a6a3d149b1c7ad0f564cf46a48d070af234ba99ed363267a343a9b1c57b0afe33b29afc7ab0f5e4d7a9b0c7ab0f5e0bcc9afc3971e254d763b186bd0a6e14d42bb83db0f9e4ad42f84ead8f561ebc1cb8abf13b23ab4503535b919e4d664a5881ca6af03fc0414f499e923adc2f78f2a9d5b088c75653558e521c843248792a6a70404041535181660a9a398c7310f5e4d04784863f07060df464847318e621ca43908796951320744a58840950f2a245438082a69f15ec2be8cd8a4ff01b4109885f102136de905888a8e63)) (q (ReplayFast.packedGroup 6 0x9ac15c5275883a49d2a72c76325a2501ca71c8f512c119fe1bb867f06e5538632d8934a9bf21dc3dc54dd82ce052aa6dc0f301ad5366369868ea9af1b143e354d5910a0c72a42c3012909534e1269314a9a31d043db54cf86e60dd439786830fbd53364108838a9970c0c1be835ea99301dc17e54c7a6e6151aa62c75b0f95530e0b98376a983237c2a354bf8d3a1ee2a5ec11d028d52ee19b94b986020cb2a5bc275070a0dc2a5ac96512ae1f343e586590e121ecaa59c68306f152c61bf8948a95f083419152078d8a481aa56c6d30ef20fec10d54ab860224d2a54c66f06c9529e1c08936a94b1b143e654a38eba24d2a50c6610f75527e13882a6a93b09c416d549b84e21a3aa4cc76f0f25525e36c838f0fc9489e1c19226a92b0cf43c15493a5ae1a3aa48c7b310ee1f2a9e3d3c706ed50de3a79436a91f1dc4304548d8d8a2f42a45c7670ec235a2a44c3010e925212a43c76b04464e44945d28b065552162e1876b1269520e3068602a90323d43c1547f902e2532a3ed27b277d51ee34682a6a8f30c141af5477910e1c72a3ac6630f8d51ce281850128e31d5c1ec546f89d2140aa36c16f06a551ae1e784fea80b0e14a02429b85361a3aa34c1670289519e35585eaa8cb063c8f65463886e5122a30c6af2441517e36d868ea8bb23d444b545b84ea0dc233fc27b073912ee33f84baa82704c4a0954598d321d1c3d95457812e0362a2ac27f28a70a0496f54518ef20fec2748530a89f05bc04154378ee250daa26c4370f814c6e318931aa8971dd436887dca8931ac405b846aa88f065c28154458cb21f1aa21d1f70aae19943e354418c1a0f6c10d54378c6250daa1fd1630a324102a1bc21b0c0e19cc36a92c5286e08d2a1ec4eb09fd50ee43b87b4a8731b5410d543783fe179aa1ac303070250c2a19c3b707f950c63da932906bd50be36887750c12086c12d8656a85b07e42df50cd89d213fa864d0cd219211dc7d7542b89d21cf2a14c25b0469509e0b6834aa84b0f6427f542391560f32a10c8e70aad507e1e488b500d950763a185d4a837241449e54199266257aa0bc27b05bd505604a80d0a82704540a25411900e24faa07c4c10b69503608e940b82d205129e6c74d279950261338650a80f1d0c3088780a80b09d41bb540384c60d2aa00c2db05ba09e411c53ff84f60dc29fec30306bd4fee04a80d8a6371aa498d508fa11e17bc86750d5a1aa44e29fcc6810ac94fde129824511954fd627593f387ae13fa9f8c7ff10514fbe41f8802a7db1d5c90e53eb87ae13a43ab84fea7d3130421992ff8d524bfa9f3c09501a54f963b787dca7c7096c16b53e1886e15929efc6d926114f7636c87e2a7b71a743d9531d8d524c729ecc6ad25014f5e3539280a7ab1d049e9c69d0ade4efc93d87b2a7a303dc06b53cf8dae4c229e6c6ad0f794efe27093bd8ade4e662168556a6bb1b5c2c887dca6af099432853498862155a9a2c11d02894c763ab931b87ae4872973c6990f754b061328654a5131b5c3ee451f91ae147a93bc0f501ad128e34084a2a20b44142f791c8a4eb0edc20052738ffa200a934c7a326b948e6185931aa46b00cc9a252178f464b02903c7a324e948163d09238a3d701349e6495d85e24efa4a8c6c524ed252e3d691ea8cbb197491a49498f4248124a1c0ed269125063b4931c927715f490b48cb8b86232a49cc7ad273124de3d392069263011c934485b8b86216a495c26326ad15663d18558925305a41a54921809e49ca48ac6b1251108b613c822c92271e8c97343618f4e0d822eac5c10ba917c62e185f0842700dc10943c980720f221e5c0390795029e01980a6814700cc05140a580660292054c033015104ee023813a8273011c09c413d808e04f209bc047026d02f602280bc8183011406040bf808a02fa061c0450185089e0248226845301241144225809208921e6c039079908ae024822a825700d409543e980960fa21f5c04b07d50f9e02583e687db012c1f647cb8f461f2a2f9c5c30be523fe4a888fe902f257440b490592ba2412444c95d1111005649080149167248445948639242218a410c921104123ee490891490fb248443e482d924220b2469c92111a522ee49088ba900324ec40048b19276244a455c93b116121b649d886c908724ec4214837927620da448c8ab1121221e4558886918723ec461491f9256247a48cc92b125123d64a18940910b250c442489f913e23d245ac89f1169245e44f891891c7227c47148d5913e235245ec89f117923e647c891690ff23e443f486f91f221ba432c8f910c91ffe4a587fe91e3252c47848af929622ba425c94b10951ff64a487fc91ef252447b4869929221a238ec9390e39206649b871c902f24c438e406d903201b2408c81700d9203e408806c9007203c036401590060052402c8050029200640080148fff1ffc00a52ed8f464bb21aec7a706b90d963d3836486bf1e9c1af43638f4e0d8a3d9c7a10f651eee3d087ba8f731e843dc51fd8f4247f22adc7a50ab5157e3d2855e8aaf1e942ab455d8f4a15722ebc5c10bad176e2e085da8bb317042ec45dd8b8217729dcc05327794e6e02693b8a72b1a949ca53418f564d02990c04d26413cfe2e58f3ea677130c9cd52f38d624bca2a4c7a90a9148063d79200a66b1ebc99a532d84e24cea975c7ab25d5) (q (ReplayFast.packedGroup 6 0x58ee41c812aac7303c404680d0ac6f0394aa6c08701453a362e485cf2a1137de2e485cb1a4a553468b4deb9d1a37dc1888dea9d1b0c4c18a8e8c9d0709341238e82ac6b538c9685633811a0352b18d5bf0dc558be4228138ac5b247c44c8362ac5701e403b83549a3b01fc04083549a2717242e58d131a3e186c68e537382724dcc2a1562981ba4c52b13c0e52c4b021cb11c0a3103b20740f556218b92173c791561fa45e2202b0ec1530271586e02580471c3d586639587370b96173429b853509160ffab0bcf471e7a1df477756158b92173c130803eac27124ca89561185f61c0ab07c8f910215836905835ca6f71dac9c8822326f5582e21183d8ac130be413386feabfb00f4afe4e039d3e380c18a8eeaac0f257c905835eac0b192437e4f3790d2200a791c25f007d3b3e73f8eef074e3b3a713cf231e6e1464713560385e61bfab00c32b05e6087416c55ff84ce0d2aafec117011e4acaafdc7e9261957de1c592718ea6488a929c18d031200c26efc6b70eb64a6a02bc04700ae3e82555d2710a851806339867b05b5016e45d88de80af012c0248fe31f6e494c2fe86012bee1e4c7f88aab0ba201247db83511f9a012c7f192530bfa3fec2f6805b00b21df431588fb11be015a555c0491f6e0d447e68ddd1bbe012c7f192530c0257dcaba85fd24de3ec47f88aab062a0c447c88fd109f60e1439e95f9840e0c32afbc04b1fc601247db92530bfa3fec3a8875706a249bc7e68fb12bee3fc2afac6ab24392aae7fd8fd71f6217a4555525380923edc0258fe31bbe3774afa82390056081cafc852724a60522afcc04b1fc601247db95f51fe2491c7d887510eae0d447e695f71ff6108432955f78eae1d445558fd709fa0c547c855f59fe201247db82591f9a096c7fd877d0f360cdc4ff405780ae016c2a58ff095571df42e98aaa8a5f22cc46f45278a4e14bc39e55f39f7e0e9c7e6525380fe01f492955f1807e49bc1308602abdf0c2413f8370a8531824a14821aabdb17ac130921cabd71ac415455878e86561aaf4c0f32829253e21b856892971cec4a742818d1a09fc140894aabcf13842af548192260cf4a408960ab03560449e55e58abe20244b292b08e0f50ec3e347058e0e19cc38255e38d46134c37e49418b862502af0c167028d577e93d855cabbb1ecca08877eabb70c043b688168c3b093430e55d982d2052aaebc905129957564aa89190dc1253e2b68443129d574e1fd87790a61224e3b28892aba3201c3da55cf8d560a9aae6d32b12ce4a6a907c757241d572e2c1817cab93160c9f0487984a2039c05182ed26b221e2ae3d41b0be1571694d95c38cce0d72ae0c7812b7f23d4493537f86864dfaadec779043556ee335835b126556e631786c90df956de3659308ab6b247c40c55b3a9c64a6aad8c591289556be1a18303126656b649f8780ab57540c1809476ab53161c3ee55a78602205aad2c72d09da1e4cad1c42507b1467e1f2919eab4318c43cc559f87ca4ac42bf959d92c6566e464847cab333ccc1d4559787ae1792acac60d2639485e2169216ab271fac940559183fe08d2ac7c26706a5514e39d957128a60ddaac6d4fd12c1562e30d85d72b1323fc3c055878c36175247fc8ff127d56168fb929aab071cb43cc5581a3ee1f1aabfc74907021ed2abed2a70f8d55ee95386e0aaf3192ca6cd3770105497e20083fd24be5362abbc1492aeb048408f873c917b004c0078477017e0f9c45e8830aae71b5416b5565aaca200a237c651291e195a234c46f0cf211a2398c0ed0e6212e2ab8c30904fe0ddaab7c409076a04acaa883c8aadb17bc113556b842e55a635585e6aacf21540f5435182d209641a843ed8bde089c1f68871917a21c2ab2c83f026d558e2ef846107b155860728033008e042440a44a98cf61a3423544a3894612a293fc6d10fc921fe408887f05d91876024803703f649fc113886910ba200c30e8212a3cb0f2445a8824a20b44148f254c980fa5322aafd5510255557617e826304ca1e6aaadc4eb030a159aaacc4210805555e38f872d0a05555636c83930fc5554e339868108d5526e358949aaaa322d441e554f82ba5492aa6c60f1a3d552e917954991420eaaaa3c1a7054949fe01b86150c1e49faaa2c089104d541e34a9506aa87103c409554181020bf2a9fd22725d254f634a87492a770e0c3da5539891e0352a9bc90b1031048e091873caa6b0424095551f8212547aa99c83710f554c6101803e8bc3178401f552f8bc6195aa96c863042554ae109882390ca208aa94c81f0145549ea66812aaa4b042c095552380ca01ac1588085044e02949ac886aaa43122c29583fcaa3f24c4420879f0255547600780a4aa3721a442e5519864e07ec1145515810a5452a8bd3591051545605f95151051213608881790272210c4265515a6b20292a89c08d01e2034a3e4d1f7245e1f22a88c7110e32543e94d950da41a0d72914c4f329da14c40a19228aa1709d4a02838506120a9c154950984ba00faa83d2ab0f65541696b94d8aa070c0419b831aa3df01048f7550188665122a7fc397019e0e62a7ec8f50f0153ee32c929aa9f31d843af8c22a9ef205c49e54f592021752a79c71506b953c604480be9e5f105c79744bb848212eaa77c16906a553b62798534a9d71d8c96892b510b553a60938030a9cf) (ReplayFast.packedGroup 6 0x10841fe531985ce4c62a80c4c12a015cde3a595eb8c365ccaae4c4f12b91542635895eb2a120a9a90ac6c505ce48543e655c1ab821b8aa1dd43b25354d7e26c935eae6b55fc99494a6ae670ce43b08780aaf31924abc55058b965412914c5a524514f1e3d793c6a4d3170c93452398e7648e248ec7a312395c8634a9720adb3104cb6c536982c24da2928c41d24a152063ad9480a4d7056493543bf80a60efaae6c7672b995c761be971caddb106cb7656cb8d2a5b2a75bc1111d6d47563ad91d4ace70394b3955bb82a607aa45ec0e3117955860a99560ab3f1b0cacf466d8cda56eaa88c6632a215c9e3689726ae631adc96c5705881a5c12455c41b11554d4e0279352ad4f038cb53565f81c6597ab30c0e32cc1593e0ab964eae5f054cb1356098d4a5822b7cc1590255545606e9514aadb091cab654078eba501aa4cc7ef293113f613084fcaddf1084b7c569784c25bbaab1c4272ac517de21085f68bc309842f0567981e259e2a97c2612a5d598e2129662ac83096cb4b4499887a1262ac3c6932b0d57de35395f69d1319d474441d183a259024a0c6bf128156e634f95b8aa43107ca9053f78ec64fda98dc74f26354fd63ab93f491971d8c465493182a224c242dc76310b55c260789708a79b1fd49e6572d8fee0b72ac8c2552b21015e0228056ac6703c4b19527f8eea49fab95c6ad0a1150ce20e9432a773107c9dc45498cee15222fcc41d0bf15ca636d80cf05bd5736ae69286ae4f1dd4a14491d8b862474968572586fa0b9cb8e572387060b9c9c1953ca66710d4999818706ed5c86a1d92d8a6ff1d149bf571f883620d2b8ed5992ca55c6e179949e8fdb1dbc3f6571983de07b40415717a45e0d722adc57d0ab55c5691587c6ae271964330950eae231d043c0570f8daa1812b86c4270df2099432b45459266222c19545418a8201a42a245e98eae17a2b0fc37d2c3d5c2e47d88dead33107c245840289fb1094b4c44fb89f613f439e5709811a544c36d80d0ae0f07249f386db28294f9e0e493e680b7016c2a157058a2611d41f35703808e055c4095701848e174cb7fc1fb04255bf63a785e6adf7169429956f98bfa0ffab7bc0f709265bd60e893e6ade71b343808679094d5bc636d84a4addf178c01f56ed84a6058c40956a58d4a1c02455c1632d49003601c88ab102600341e456eb81ea5052b74c6830d1a12aab73d3592d555b961588f74adc71b7426e56e18ce61a0c151487d90fa215ab6fc0f701a948ee132923a813b027404d868e8bef17dc24683feadbb11c4a78561f8606594cb0f831cadb71a74216856f08a54d4e0b39352adb314bc1e447ed8fda4c32b6bc6d907261f7ab6ac38306864e3ca089406ada7062c0c392b2ada30b0407a91eaad9f10ac22956cda5521b92b65c2e70dc55b26392872d0f2d5b1e2e685cb0e6e1cac29896c5883e0ffab61cb49167a15e45aa42dd8d424a0216ac2dd0d060b52b60c6bb057149c63539270ad7f259c3e656bd8e921c1ab5dc21704155ae69598751076e1cf41848030ad6f255448185dcad6b03cc9f356b389e216642b2522d8d2a55fa8eac7410e0d4716135922c9fdb3fb48ea847723895ac6364821aaa6b0544a9a5251a4a250cab57c52b028d599e34f85e687db034c0688471055a0fb2092c3fd2cce1002091c12502455ab622796ab810a5aaa907c6a9241d5aae06e80a4ad53207405256a78112597ab09c1d72c255a963be854aad47107c24783fcad4312740e29512ad3f4c5442b81ea892b544c9e08494ad3b124c07b80d2a3cb112c8f2968e85571dec1a642a1854219ec155569b90a607aab4cc5e30ca514be297854291730fac45c83caad2f17f411c5695883e122c1fe569388421002b48d5f5007d5a3e074844b01495a360e1814aad1706dc0a2568981d2113c0525687810e0292b3dc1592cf5168e3bb85a32ca93ade0a98eb702715a161338082ad0713ac2b5568184b20d2aa5ec1b7297959fe04280dd017d59f631f869f0dfd59ee084926aacf3544c1c69632ace74d644579672936f13ac2b349b5936e26d404156778dae1f8ab3ac51d2c7d59ce22883c900220292aa1c04b2a85006600c801f010559c6101830c802f005c00e8082acdf1144052566d87720f62b35c7730ee21002b34c2712991599e3698602accb0564a9240918122024c34756638bc60f62b30c479017d597e23b80be902b00d440a565d806a057420b8814ac231a94b08565b807603e404156598912125624a868eacaf10241da83e7079222e645788b8acab1b5c3f2565386fa24dab28c7410f694f3e2d193ce8b3f1d9c19b933f2535127e34f8f2a8933167c2b242cd8932127c34742c185820b34347556f821655ba0e6c1cd2979593e28c8138ac9b01f403f85fd0ca954be212952ea6d307ac9b48542ac97054c0888eb7026d5926085883582ba04ac41a85428937126c9cd564780520352b22c49d07f9590e133825f0bcd590624e93e68f3b13a43ce563f82a2547a935c1eb24d604aab1ec41d093a50ca91dc1032475488601c841326293dd604480bc9d7f3db41d18f749d7714647144e8d9d1a3afc1d38ed49d1b0e8c1d28eba9d131a1c7464df3809e04749598181028937ae6f58e891daa0c5c6f94dd781be375a746c2a91d1a0a9a759c6df1cdd3a7e357872324413a0e7418eb31d3d)))) (q (q (ReplayFast.packedGroup 6 0x622e3928564adc30c142b2856b0aee05ccc4587caac13097cb709608b12b088c44b888d0655624e40b988ca88310ac370944108f96246aba814ca943482c40394a106b9623e0b48148b0fb1a7cc3e588d91020c72bb5c3892ed5622e90683648477096c11d588984465f7ac43c7a1126624d44af895330e5621630985f0b1071d6c987522ba456224ac40c6b7112561fe1818320aa1f1b14135950e861f175c1878780898f131c041587d8c5e1bfabf8c4312fe1147e28f8960b0f71a0c15358798d8a5612c3bc69f243961d635282a4b0e753ec3d955c5a3ee48bcae258718d4a0a9ac37c6bd0be961b61819717ae265c5cabf586b860651fcabf58698d26247aba5c5c32e955b9607980d2ad670384b72459b830a166a860c3a521811666b5986810b31619e8ca919b0efa45223f4c6a10fd21ef22cdc59b02f95d7e0b2975eb0cb0cb40998534b0c70fec3bc86d32851247635e891cb0c30de4c2fc72f0fc961764ab93dab0b718bca565859819e0b52c25c7a33095615eb899740b0831e9c9059840b0ab1b1494d58538d6e1a54a1d5851ab0a2532c27d22b2691613695a85f4aa23225ca88584b8cd61c7449a932b2a232584ae2466b8cd65442981c6cf26055cee367973ab093108429958478f561b64981554180f65502c22c59d2511610e1a197228b331664984436b86d61a3ac20d80b126560fe3178700a5bb1ddc2d392dc89871a8c26197aab07b0e4cb2ac5a92ca95176a3c945d292960ee0b9812903d206b2c1cd495127a569e3b095a6a9ef1e9c182876129ee5252c1bc6d104355e1e1739786b06b12b425158218eee1b64c105833872660c62d4927eb0570b9cc15582f91ea5252c16c3432e4960862d39820b0571aec37258298eee14c2c13c0f323d560961c89334b0471b64c10c3930fc952563b09494b03f1a8cc0ec43708d5528e2e194a2b037005441c5819906e2342c0bd405296e060c1ce581581d6604e128969eb0230cf4b9983a90c1a0b84380523786fe1e84182876d0cba48dc3da580fa45e602ac02c6b1016e6012bc4c5932f1160360b09626b01719ac38c835cb01312b42db5807aa060ea4106980585c20a9228ac5151269600e20c969ea6b74d6c05255838e4a560ac00c41910255ffe30683c524395e26260978886eb0e341ba57fd841a540abfdc77104355fe61c69768afef012402282baafeb1c9c3978798afe710ac48f57f18d8e247abf7c33706395fb602880530c115fae34682a4af2f1ad4bcb57e9909605dabf3c42d08ad5f960b9855ca6b74d6c25c57e3870a5192bf0c1ff046d5f7e35a86130eba17cabeed4112a790c1e1968331060e012479b8226afb7063cae556a9810e0394b5450b7874e42dabecc6130eba1e02bebcb8b171a52b45c957d58d721b8abe0c5c32f815f4e4378804afa310f42c28568a6fb00b4017937cad9f12bcb6757cf830a16242b457cd830a16242b352858b064a12b06c1f10b6d570e1d495c311461984b0655c38752229c45189192416570c37143618aba19bc1b057cb8d725f129bfc37d26fd5f26076964aaf8f1a4c30d86e0af8b12bc370494f8b1206144a7577187325dc2ba4c37d2e915f0e2bc8d2aaf831da449a5327843a4c9c1d4575582e65d52b18c6930c3658c4b9b548390ea246415b86e3043a520a992c1852649566613582e72b320d72bdfc6d10eea180abdec0ad03615eee2c89654af7319e434682a8a64b161c992494b8866252aaa5d54b28f15ede13c823304155ed6af588ff2b0d5ece10e8602af63129c214891eaf5f1a5c3498cc4af5b1304bd5c43308d55ea60168194af4f048c0ca52558d464952a55c76129555e963bc8f3eaf47067415457a187721112bcfcb6905ce2bbabcec21d26cd5e6e05b81b4a60f1ae49835799867a480e1119202af2f184c371510b86860cdc625506fa0de44342a8910a9297130425342818502252c1bb57959ace35443088d5caf27186c6b0456d8e5a15b2bc8cb63160a088c577578f8b861dac1118544af1b1dcc29a558b8d26562a884d13d22120e9484d578b911224f2bc4c43326015e1e35d86e2af0b220c18e57838c625e063b88602aeff0d0c5b7577d8c1a08342f3577b86860cdc62655c7ab8e1e02bbcc60f1ac95dde48289229f7b3ef423d9128a2bb45bc81d851d22b935363098d4caeeb351c68285791a595dce2bc8d2899f734f4691857919f55dc616b932105bd5dbe01480d2aedb57b432a921caed7060c1ba52038eba1ad430985f328361e022f5c5e7240617aabb4c593019e078a980c6db26015d9e13d838d06f1508644984e10af650844af57658e8657aca2e9478aec71a94381576186560adc43a888e828f05a40a340c7818e128abafc115028d4f7e2c693deaebb02dc0f881b0aeb71d9c8fb922f2536199c94357598d321d1c2eb57578eb61d0445188a1100e47dca7d87b4aeab04cc0ef56cb8d765b2a27cc4f724a6159c2b484f9088600c227bc4f708821592920c4d524814a8636692a0aea71a94ba8c27505455d3e30d974dab1a377aba5c26b0d8258b63d3962cae930cdc89e574786fe09ac9c79329250d5d163f7876f0fbd5d0e111928b0c224e42ba0c37f0f6a25349178767250e199ca1d573f8d9e09c417986a505ae49bc1515717a87625343339716ae7b09d435290beae7709c4352868eae73) (q (ReplayFast.packedGroup 6 0x222445494cb065a3adc1d544fd8b92183430985e71aca1b543bc94ad0d1e1cf48f9967089a306346b5877b0ff60cf43b0830506ae57ac49e8889065a04ccc8598e4893701e432b4119823206343d484d1031a4f64274877b06ae495c6a484fd093635aa27ec18d067a1d843bd834d06fa45e47769785127e57acc808d5889a34f640c68d65067a2b6c56b877b060a0d5c05b86b104e233346b586cf05e613f437f82a5069a639426884d704c20e64041813103da640a666c0b72fb224fc4a3920b110622a41be94cb063a60ec1d54119999a063408c87a999ae0e2e1c588fe82331dec1ab81190ff6126e26986a30daa02dc1798271054a60fc93798df05b20e640ea990a82331fdc35687a90ef21b542e5877b06ae13a4b95875527e61cf427f850302320c3410483d3034a08cc347860308b6195c2db807904ca163c24d82d8af0b0c143d3920b1266154ca3c4ccd831a649c66b8ccd031a0c1419e972d09d21d54668837d2fb2140c49f81292f09649e3bd992709a613f635186cf016e0bcc13882a508d213f4b5259278ef61fec356838b0a1164960ac8814a7e713a49f959238c22354ac90cbbb17aa0f945d75895860a62549c458878b0e64843de98870e3e1a04ad459218b0e19cc33c991fab521cb42b2467184d619c49c4591d8b2a5552984c58d261133d667a85791a35646e3579280b06f1dd4c1b591989a61c0ac8bc58d0eee644ac8ac1f10b2a62d29f0c58727c1644e3ee92590fc1643e03f990ea463033c918590f80ee1372c7dd329271163a635a86e0b1ab0224426532f8fe24cbac62cb630c262da2c32c7610092011c19c832eaee3162c96556e1825206baadbc18503bd4cbe2c695b6a60f09ac1ae51c58d2e4c1a532c41b26e50636c87818c91ff1abc284471d88362aaa0c6d8d5238a4cbc2bb87612536377cc62818d0e8a63543b091c525361accc2a92d11bbe631453295010e3a32fc69d8bc31a8209c417986a509920a8cc1f8701041a34dc306973311fe63a2532d8d50ec247141829865111a0df4a88418d8d861acc33387c506ae5b84c5d8a6914ca33fc4db827105e613e43528185031a0a8c0ff9770b0a324043d9471d8ec2471494d86630cb2199cc2a932f060a1e9c38e53a185e65a9238ec71d06ca225c995888d126a25642a787b327411c763b091c52536198cc2a932f060a1e9c2aa85510e3a614444893a1a74263eac88c37d063547168e2990f8d5e631428451c5a38a63561bf98d4b21b09cc11a571f876e0f62a54d20b11ce52a28e2c961238a23d41828761111a6432afac7572be947168e2971eb21713a41cc83970b1e07c42db85330a6a16e4394872b0ef21fec9dc973aa38b258447a888d110a1d8418283390e8a5ccc196832b0f06106c12381570a86238446c88db107e1e7ca9a831f2c0247140ba8138ae3f258447a888d0ec20c14b8f990b1a1e643619e832d0ec20c143a2837d292a1444c25590b92c22234c6287c50ec21dec1828357067a0cac10e990b072e0d341be913cb21713ac3e2877b06ae5f341cc98df0ff66392b8fc33d0a16257c905896111ea221418287452e660df4a659495063a042cb8f590982e6532ab01c6a50d9e580ac72c77b31c9641e36684a4b20b1adc37052578f5a172c36a9256b07f1b24c1f5873927e24f440391f730e5640e0a08170b2031d5c9f954938d9a524a9b9c15726e50cce024804706655ffe37097ff08a963fe3ab8502a95352a42af58fd83fe5a5abf9c69d2fe563ee99792d1318615dc2bd8b47167651445b158f98f4e1b14135891eb13f627c44b58f78e8a5ccac7ad587078a13fac79c8f52a2163c626485930b7563be0b981deb09f630c2be984eb1db013c0a0935eb1d70614c6558e98e861a6c2eb58e78b1616d2c67c6db319d63961a698c9867a455ab00c1fb3191574e20d8812a743164c3b083051bbe4a6c99792d10d6615ecc7284e92ba64e846ae833d019e09c4b0058e58ec22eec6938d21067a033c17998a1249d61963b0830525364cbc96886c30aee4cf419e8cf909d26192c71c33d0659638694d92d10d8633e2c6fc2710d9e0bcc16b58dda656259c44d880909c215ec3e398db8cca157ac6cc5350ef217e2c0dd81b2a69635e34682d8b1ab1d843a09856b18b1d14c6258d38c262502c68c4e9314d633e06782d8adc313ac21e96e0b19b1a843fb9278b19716244db58c990de219411394070425631e0948502b18b0dec3b083053096544447a888d110a0ce4b99831d0f060cb4084841b0a2220d2be8c4c90b0a5f440cd85bab1871b0c2be87c6b18303ac75b58bb8d8a62eac2bc30530ad62fe13882d8b17b19e434086fe85231de436a860285070a0c148868eb1771b0c5d758b98d921812c5bd4330c090fce31b87790d920fcc10d58b589a616eac32c77930c962ce35b86c3166d471636291c4b1630f6c23e583587b660d437258af830203240f158ad815e06040d858abb0121b82c54c0af087211aaae7c2752b9d629e3bc8534b14b184c42d58a382ca0522a5cc3392971622e36786fcab7b1b54ade5887b1161ef2c22c2b3090515b62ce843d0ada6112c3ec6c930f96146c43865b0cc661443d958a1843a0caab90c6b72e415ece36887752f65627e442831ab13b1a543d9589b88ce109cbb6589984c6498aa3fc5c128fe5162c4bd4d512a5) (ReplayFast.packedGroup 6 0x4f5c64b5289b0422e4c17387770b4e4a2463391c5124a562e403953ca7af0cf4b9152458eee1fac3ee86732b25149ec108b9305ce2fb4103852719324f343f58c9727ae58c4645452797da60845c984c7866e5c8a103c207192a1adc35d8c9b30422e4a103c20717261b14116d32f1935081e103822d030a3202116d82119361b0c63380cf0b4a1acc50d8a1d098e09e42939245099207c425181e507de0504116524597da1d9c3618c67019e4cec62c86b3248a1324c6684a72de6326433c860d0ade1c0c3fc8c970e8261ccb994527898e09e4103982119361b0c63380cf0b4a1acc16f81bb099b13242db44c7b042326c3618c670992081cc108c9b0d86319c06785a50d66286c50e84a702fe4b5a103d82119361b0c63385a50d66081c26482f5019e129cb79868d04b6633a103d82119361b0c63385a5019e287450d820703be5bec1f784c703de020a263c0cf0b4a07cc0ef4207b042326c3618c67019e169450d8a1d0282081c25184cd098d081e0a181410266608464d86c318ce16940678bed0ece287450d86b307de562c04184a705ee19e4344868d0d0a4b5cb798703319e183410e82070a4e1cfc3c58c97067a5cccbc58330845b08b416d82f70105562ec108c9b0d861324633443b894e10ecb49556589d21d543fa877327ae4e942da87930a62107ca0454f7810a02f2a55c14b028a1dccaba549d8e9a1ef2a4cc38506e923fe3a2888511ea540cbbe98f6870f0e1c47f545f878a1402a2ec1832ecd4fbe35184d30e014d261eb846886eb09ec0c18374a6671ac413a8385122a02dc1eb8217266611b2803c10f24d5331e13d945e91132024c2e488389c215e49a4487baeb22404a2c45d18826105cb6d44e58252141a001d37300062aaa08cc6a33231044e08c874106ae044c1cb83050ec21dec19e837f09c656f444588a3127e0ccc196832b07560ea4b99815301d6090c20d820f069a44f480381a9033e3db4b979076841f042440a41198e8a0634089833d06fa0c143b0838b17c22b549c48897245e223447a88a1065a0caca4a973307560ea40a9821f083603acb819566822704643a081130dba0ab41828761067a0dfcade84e31116228c49f832d06560ea4b998243083661941d5815301d60bb443f887b0006210c10785110271138e1bf9564841f0dfc3a083050f4e1d8432e87b512a62534c0794aa82331d143bd834d067a044c36e82ad031a04644448d2f15aa2b641078d590eae174427084e309ca35244419233198d220e1be833d060a1d844414cc79a5e13846a484df0a22143c28184ff025e50ccbe6814d206d17461be833d060a1d84c20888b114624fc196832b07560ea4a4a8153048603ac29e887e841f063408c88891a5e044c36783570ba2083c26f84e11a920bcc13886a50d9e5f34919839931be527493795130549083e2e0837d067a0c143d3820f2b4e04a4c464889ae5a044a441d49528ba24fc49e920b11062224943831d26ce0cb404581fd3035083e2e0833d031a0c143d387611266151449f821d2e66501c3068d652aae180a089ccc7041e1ec41ab877b0ff6063419e837f069a3bb43a083050f4e1d84ade91570732526434a87b52862254c4ac888d11ea24d44549865065a5ccc08983ab075214440ab86250c4e58741758a8127dd52663a0818d31d634a46a1900d89c248da107c18d067a1dec1a68cc7055a0d5c107838b0ff634bc56a8ad91ad6356477698e50732526426f900ca9331d141be83050f4e1d8449994f72b561514451893f0a7a14fc120960107520bac408500d86fa45243ab87451dda06341c587a7201a60e427097cd1a9140368068502841f063419e8cc7060a1e9c3b085c10e860e2c6978ad515b235acb9b893f1266138c2729737127a222449f888324161d843a1958b041e0c141be976506ba0c74196808b3035331ea4c95c30ef61ec43fd834d031a0cf41bf84e90e820d5cade91570732166c8a49179201a140c66387570ade34e2806c1a50352067c8548f73301a41fa663c305201a140c0ae87571aa6331ca9f8695016e50c4b548f72ab8706341bf833d0e821d849c78953111a23d43c094070c1a186c6af979d052156f63a09495127e55969058807250e19843da54998e8a0462a28c2f92c114c0e3d79302a4ab1eb492a52a189924a8245ec40b11794f662c59450a3e71a7cc1f51598ec661ba791c6952f5d3bc63a89498999b1facc43494784063c8a27ec0492ac9134602996b887db091c1f643f983e20f1e2c785b8823306341c581191ab21d5c19e84e90a161d84182850306fa04a418e8881110a222491788a509f9046626886cf031a04641c5833d088e1d843bd830506ae17042e8869b0d4a09c4179834d06fa0fe437f870331ca3bbc778860d095a109c1cc868f0f02166c214966d128a24fc49e89471a92456448188c1110622244549785078e175c22b831d065a0eac108956087f3063408c838b088e0cf426882f306fa1a942858761060a0fe43c0893f127a251c9058889115213f6a65832d075663041d443f98ba21b3c2748ad70c1a18443808d650b5a13643bc95bd2f4a14d41fc823107b263b4a09850089a3063408c838b067a13a4223850b0ec21dec18283570ff635ac13884d11ab21d5c355834d31ca0df477883990b3613f43c095c3127e24f44a382eb2416))) (q (ReplayFast.packedGroup 6 0x34fc1bf8749066e1a9c5eb9821201a3492353d389313e4cac10689590d4d333e36099488d4f356c69f86a7271e15bc6a7920f199d52a6362895aa9171d94c6e46b38716359c3e28387193a0dfcc9b87490606612ca458c44870f1acca5483871acd1ace6b4839119fa1acaa54cc450f8a1ec43fd8385069a0e0cc9e50ef8ade4f6a6adc4eb2f9a2d9a27cc58709f112ae36b84aa86cb15ec27098dd29520d944af86670f8d33f639794b68d6735a48778c9d32aa1e9c6b497bb19fa1f8493f87e50fd6356c33986810d661b646b385c317ae0dfc135995312aa2534bf9922f199e4c1ca26989b0e1e34fc6a786991019654e1358d5b0b861e9c9c78d4f3136333c34e97f30f6a22643879306b1371d5c1eb989b263943be6b490ef03062d9a877d94732a62f5ccaa927f1ab6311411e8223069a43bacaac59516cd654ec958b66b12b2214a88528d8ed24a32c34c43d0b3a1f022b1c72d0ac61f72c07c76b3129481690692b0887f10fc06584aa91db1704c34480d8f4e1ed44aa894d301e615a38cc5c10d3223b49c74363901a0d8a38bc7170e161c4438c9204afcf172c2e48652ae831a742b797e6aa1b1d1cba0495b92b6654c387950cb2a74a6c384895ab2a31a543da594f8d361d1c2b787bab29b20244b288ef265653caca5c6090c060ef4b9c5949a712088c9b082b6b13f0c0ca5383810e92627aca3c30904fe0de2ca2c67b0a11650e1e88506b1b747dc47284e10af6636c449528d8d7e4a32ca0c4e1126964fe3b287068ab710c42ad593d866e4522047c08f006164ee106993982520c82c9bc71b0e261c341bf9716af0b1824bc28602b26b1fc4986592d867a64b2c99c75d0ec23102c96c6930c3664b29a0c7f126814c463659310ab7b0dfcade59318c222502c97c6b1252964b617386bb2b8164ae2ca9822b2531c6c2af5927929a4e3abe2c6b92f8964663649428ae371a94b8d4467886e119ab5ac1b92d69642ea089650b11b623410359038c22216a941d283260163d6643818d185d63a61bf943aac6b58d4b994ba9976615fc5d458e5929a47dc6ef57c58c365f12bb2c9192ec963361259758b1830dfc63258ab98da063460a588d831a3102a21c8e52885621e623818d193d4a8636186c517153cde21e92a084573cdc11558738d921b545ec586fa5b630b243bc8770f9961962be8b38a9e71f343e5866729e5617617082dab0af09acbf856fb8fe25beac1fc4d30b7d60ee3f88595261960e62c984a2b03715f497657e58d6e1f32bdac60f12815ebeaa097a782061372bcec60f31d10fde1fb9428af171d9cc2b57858842098432b577d86fe1eda378c6f10d1d4566025804922b15d961d086e2ae57242c2f857158d061f92b7dc6cb2b515bce392871f0b0e4fe4ad456b9867a5a4ebab83aaabbb1d7434a86132bb9575e34a97df2bae1eca2acc57b2e2a1562b42c3910b2a1f82ac6c75b2b1a620aafdc6dd0ff557ae4aa89192d95570e309860f1aa9564e03f807d0ca21e6aab2c76f2761527636b84a0a7e70b9c8e253d7887a16742b253518ee61e629a4c6a526a14a2604e97a6a47b5334a9a4c9b823a02540ca4c998262140264bc75711fd325623b905e991716fc231850099031d5c1eb84692bda490263ac4d318cf02dc9a44c5989a611a2589c4272d09081e589838b040d2e4e35795928fe70d0c3a287808d431a843f9949c8ea71d949874207840e326224cc4eb0931081e0f887531936165464087f10fde325464b8c8b247a2e4c36c87e50e3e1cb41038c592a7a25544819288840f1d4c64d8c810fe232543f78c971916165491e8b930db21f9439695c3190248f45c9875319361fc464a87ef192e322c3a0820718ea1384216856f14364f6c633894d2ed22394bf2523d8ea6326c3f78c970fe24f5c64a4c8b87264f5c5c94c818ea648f464d4a1b8af24f4a3a9ca1b18b21d4c4a78c808ea71d4c9f98c668ea7081c63a876509c21d4c64587470af6286c62c86990d8610c4958870712be0dec473855f02e65d729f9ca1b2a02316250dca1b0ea6322c3a3820718ea28762bd93d28ea7081c63a87650ea6319c2c99233190215ec9f48c59253e15bc98791e7192a1fe49ea8c968ea71d4c62c92bf143763ac64047538eae0f5c35495ed0a02286c50e81312482149e05b8468840f081cb498c9b0a4e322c2cd8c810eae1d4c64c92bf2bf51d4e2938c8b0eae5cb49f98c9518b21a5c3a94bed8ff24ec22f3c75b0f8d149e27495c30a4e3264af596931936163c10392bf18b2134cb06452797da13a42c7972d0eaa13fc64a9565078a325c3a197b4840f149c10395ea845b1d5c2f34207845a2fb43b385271932081c94d895f100e166c6408383271e322c3ab86a70ade57ee9f98c588d4f1d243db4527ae5a32546338bed0b4a149c64d87670eaa13a41039565192e4a6c4b1890331ea1a9a293c7772bf6149ab49d32f0a4d58c617383acac130dec191820d25311d4eaf5858f2aca07c464b858f192a081cb0486a70c3662aa353cc97191657ac938837b0ea61a9cb18896111fe2fb2b18c52719361d6c103929aac13149c64d8c970eb6081cac2d585124557ae64a8c992a7a149c64d8bed192a25348fb9730ab875f3464053d7a7ae2fb2944d8f53202322a922c77725c9149e5f698211726169c64a852718b2491464c92890fde) (q (ReplayFast.packedGroup 6 0x3c4620580e3097223349b596a69e0f038c2e585f908e212e4aa288cc9e07361c9b98db09deb0c9c4f34eef8b92173421199709dd71d1c34c98509c4f389c70fceeb0a26145c70f4eeb9e4214747124ed982ce52f2755c04f023a00ea728ce6f1ce602e433e8685009e014c7558e0d094a39447364ed5aa2e028a767c4772a293ad628c8eb69d571cac39b8ea9809e014c29b4ea5822204e2750c11525653a360eb8536811f0134754403b8b9e173401d808e9c07095c16292c29bd7021c07380a29a9b1e7ca9a4ad7820e623a560c0850145283622780a89417142c0a54a0985fa1fc4560487b832e045402793c485531a1c33a82a8807b00f4cb447bf807a65823dec6110c1e0e1a3cac04d00a20b7a284c6e3255265420ddc6750e4621ec3de85c9037630ec62787950a1221ec6f5860d271e25544819759041a4a547838ecf0d0e19d4aa3479590f606ec5058a0f0cea1c8c1bd87bf15ae313a284c87b1e0e06ec701887b0376172c62185c918764a5439587230a121e54cac8c4c8a1321ec28486f90c1a17240dd8c3b0e8e1a641468eab05c2282450692951e223bbc7508eb5271e3cc412581fb12aa256448188a90baa0eb4208815f01da20444378225055a2b061c2839690f7172c0dd8c430b9230ec6a6860d10f60dec74f8c4f0d324e3c4aa891915820b8437b8ea518912b0634386750b9206ec61d8e9f189e3534306887b06f64e3c4aa89032eb2083415287470d3217541e287370e4606a4283487b9a9a06ec7468e030c1a172c62185c918761d1c43d820d15820b8437b8c490d6a541a746cd4d0c1a06ec2e58c431416283c2e48c3b252a19d43919223189e1a64cb5931f17ea30c41bf856f1dea4e3c6038399072e25540f8978912323a3460b82e10dee1afc3718c489a9b172c0dd8c430b9230ec6a6860f0c2231243fc8c4c9a9b06ec6a68e039d3e313a6a6c1bb0b9230ec34c87471a9a0dec9c7895512065d642ea820d1daa4a547014ed5878a1a1433a81a91e8236d42368451180d35360dd8a0b141e3c0c56bc37f32d62fd2560c6870cea0a8a0ddcac115ae06ec1798509a52a17242e585090c9a3532284c72b0e461e5a0ddc509070a06ea755c5cb0b9e095c11c41bb95ae06ec94a85c90b963aac5cd811317be1fe4caf954126ad3aae56b8e9f0a1206ec39b85c90b961c8c76a82ef1d56194421284fe9d573aac3fd4ed585c20dec1798bcf17c20cdc9c14eaba52a657a56bce9f252a2b5ccaf8deb0cfa19d43fd870109b265ba6f5d2950e5619f433a87230f2a1bfc6a64ad78c1a37ac56b4ea9807a173c2e68095022e00c256bc50915820cdc343867d276e4a5433a8ed91dd60e64b0a8ad7054a0b6401d81d529d12b065608deb870a142256bc5cb0b9e096c11c45098a124a5419b8ed48a134a542e4867515ae42c46f5850915b60e04cbf8a2a95af3a7c1c18ad706fa65ac6534ea58d6a1b8a0ddc2ad03762b061cb9295047b0cdc76c41bb8e7250142e585cf055a08f494a8ac11d4a3aac1ce836903763aa41d18e5895830ab42e5998104462b04b694e1b9c360c9c76c4d4d9a9a3d1a94ac7370e464a54281598d8b1e504a94ad98b0b9a05b41a582630b92660c1ec96210d0e19d494a598b80fe02041a559878e8e286ac91d9871cd935366a685c90b960e1cc918d5e9e5f3cbc20d84191e593cbe7978f3ab313103c2068f3ab30f39642f78e7cb30b66147a356b78d321d1cb5b9458b30b3ad42f78f28b3071cdc39184feb303283c561822313b565fe34387390cea5e8c1bb596b8d0e1ce4cb5597d82de16facbdc37d194d65e66da8e292e5e393ac85d90b0f015b563ae96d4b2ef096c11b54e98e6e1a1c39c86750b9e173415281a9015a0684a7442a9815a0aa2cbac257258565ce75285ef1dbd65c623183d8b2df19f439b85c90b9a1c8c9f79424b2db1cdc391931702da140a9c1d383271d65aeb698376b2d3068c0cb93c4b2cf12742fc5779aef23562cb2c7690be54c7e2e785cd263d6146c2885d4b2c70c0c1c0831a9a9b172c6a6531fa4a64c7acb0c19f025e06a49e24d4d9a9a186c3078d629a9b17242e58d4d1aad3a367468e651cc20e8472e4eb39cfa3acc72e595f8e561c8c3cc595d8e6e1c8c281595b801e5be2cacc6111e8d655e180832ab2ab19ec34186feb2a716343f059498b1e14caa7ed4fd12a564f635586312df9625ec4b87bab1cb0dfc3dc51d78ede1fbcad451cb8d3a1d0430995d527b53fce8eb8ff308ee472ac6ecfeb08f6470aaeec7412bb9627e8ee91d108ee3fe2255c43d09554ae63668053009a10cc95c589b8856567a2f3c6c30bcd5d96159834ea7e31b443ba97ec890f1b3433c84870df94a4e83487410d2a1adc3ad8ddf2e9a5d944b150698d2a6394b284d698c6a5fea6b3c76726cd296e52e8a5b0061356e9f880be850363ac14049a5af061aac31895912df90a0658a818f0aee269c4d282809a9f34943ee4d3f8fde1f72140c3850501349634087c0993b144c28c9068988b055c426490d874a461a448c41f24ce1374242868e84530c9c114480b8d8e0c143b68223251a241c486920b101622449c49293251d2f5e1ab839496cf05a40e646b386021384be04387870e2d9a15dc3c50252140215ac2bb0cce0ad2353c3370a890e1e3598d69070e2e4c6b343879ad231141c38c9d1ab6) (ReplayFast.packedGroup 6 0x4f4c3fb910a825b04b40dd877d1dbe146470b41bb9e5a5f2471240a7811a06c439587390e6e14dc040807b0e461e6479786870b9628241bc80a70b6e06ec60e8c21068665ca0ddc577017206ec4a880cd019232e43f885aa997337dc689833932e52546aa08bb9171a1fc408941bb85c20ab4aa087f103761d9c70d895094130b24504487b809a660c097883700fe20bc43d81d7282521ee39587370a62052241bc0410e6e172433a85cd0e460f6428198a9025e4aca417c04d00821cac39b85c90cea172c2e687230bf2107493a849d07b214d428198a91d4100ee01d995d034a068c74444fd811a02540d9412d9c92393c3be8e3c814f3cec7278e29007b04449b9403bb30600f401d8dc332ba17242e680a7084a0f6402680410d0a19d42e78e73105e39bc235841701e202340188107022a04b470691ef2c2a055c11f826704b6099472a8e611cb2397401b832701de13f2417c5cd0b92029c739842507b2111c2e58eef0dea03049248e511b1e19447368e611cba08fc025840d02c620ba053c04d106e108c07b887b32ba62640538e7c90f73bbc43d48379cfa20dc72a824d006e013402086870cea39bc20c995d1ce632e472e8eb301de336cb818e0d022a4acc04682a499b703bc026804111a239dc09784bf2566113c0468d8e997365747398e6f1cfa0134020872b0b96173c2e687231c06396465c80e91b1e023401881151c1a336c73087990efa0c9c61f85b732ce648a66dd95d009a17342e780411cde32e40748d8f011a00c408a8e0d1ce620dc72a8e031cb207ec07a8e7d0832098c931841d1cda14641f685b703b6399a65cc8371caa380c72c80f532ba39cc0478e7d1cde10641268037009a01042e785cd1972363c0468031020e0454706815709fa0c9c6648e60997339640248e731cfa39bc20c8e55049a00dc65c931511be33244558e609993098ca134cb99cb207ec7398e7d02c639841319263083a39b4c9183d31c62021c05086850e6e172c73b856b089e32e405281b10aa265b43f7881f06f61fe40dd886d19924854ab6487b906e1a1c33a82a4906f6574b108e611cfa20dc3958723011e39cc3cc877d10f60a3c14681b090f719f433a8eb30e020e1a41bd621014f029c730482f81ce48d2053c5c90b9a108c1ec84471dde363c39b87231ce6140c0478e31010e029c40f936f115500f601d803d1cfd151e13392628183123c2fc403db3063c44cc185470b6a37740e293bb007a03042c5849d1a3a4eec33a867d0dfa585c7948f3d1e8e37dc28c94dd1c55030634287370b9219d42e687230181151e9dd99830a8e1cdc2e486750b96173439184231dde0f6428197ad0b5e17e4b638ddd105e389c66c8cdb32b2337a417c1bf2ebd151e238803c81830f6428181a308d500f66ee81f12a2665740d28e888077660c01d80c1330602e467287370e46140ccc18eef0172010443d99830b9611c42fc87370e5614dc2e485cd08460f6405c85af1c4e16cc798803d00a2661453a40c18b9611c42fc8e6d08ee39bc2e485cd08460f642238eef1b1e5aac40f87370e46140c9b78eef1b1e03740198423008217242e78e73081a030470685192e06055c11f8547007e1dec72a97e7049a39f2060c12f026202e40278df3278900eecc185c90b96173401d80c11cda17e420e83d9098217242e6841d07b2111c02987370e4639bc7398417105e140cafe8f071c6120be342867508d50306cc185c90b9a03042118eef07b2111c41795151b5920be2e485cd08460f642e584c10bf10306cc180b919c900ee05c998300763aac78880c119c9030e0e0940a818303042e485cd084639941ec40c19dde36d40618d9b018220bc0cb8d82905f1cdc39198c6841f054410740c181c2108c77780411b1603046c394f11056210c7a040c19b16022412880e1081e040402280b9009e4d4c0b393c5020e04546c1881502b6367c92d825f1b2e364c15881fb018255b4437882e81873bbc6da8423017201049298d8b0112030c03180bf1056210c7a08d87009e4f1449581151b3e056c6c140c39dde103c21185c90b9a0f6433a85cb01860ab4cba8d970bde369c41b81c12f5a2cd241bcd8b07b620da781c5510a3a213241bcd87022216bc7138f0281873bbc05c80411b160224061882b106e210c7a08d87009e4f1408381150256360a929c7370e46511a7a0c1112c9e36c2788c5c90b9a10941ec8f111e631cac2e485cb0e4616cc269864d28121e5a788c5c90b9a10941ec8685289139462e485cb1ca13aae2e485cd1cde108c77783d91b1e399622395149ca31be49ab403b9ca200ec73b4e51b30602e42568ce4906308e4741403b87b602e4256840b330620c401d8ce599ca068ccae4ce58d0a172433a85cd08d60f6403a995d007b04bc01e403b9c6200ec0718d8f010a113c9ad403b8d0a19f405c84ad094a010433a87230342488c6728a69007605fc59d4de78e561cdc3eb85370b5533967558e0d033a379c342867d017212b425280e30b9e1734728925319ca15bca9a9819097133960d08e6514aa5b4cc6048318e6e1a140b9856b01120f6c33e80b9095a129420580e3008217242e687231e22111c1ec8075084a140cb2f883111aa12f4672856f0b9219d42e5872332c204bc911803d19e63cc467c4ce58b92172c5988ce519ce07c4798c60f1cf9))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6a76fc7252b493aee34b96ce9b8f1fc4c8a40119d025982006c44b001a207c05280090022371a75ac1510212147445d962e9d67201c90583032afe1396330835c86431aac3ab83d7241e083410b832109ca02c69bb83d709de4b7c21a80b108d93ac63b297169d571de4bf64ea1b1064e4cac34e9b89d238c274bc053009e1dcc9524e9593561a844d34e898e3e1c9429b4e838ee614da73fc16102be1e0a73ed05508ee4172739c4d30fe21b2c08c931104ca39cc73bc4691917322c2df4e73884a0f5c3294c8b83461402041d377016a020c2a381f7191539be3c687872ae939b60b081ea8a5b05a40a2814b0a5a55d2589d377162537de2078df69ccf037c11c4e6581be4db245dc82d117602fc00883e69cc31a4c34a8c389cbb00cc07488109cb300cc06e88029cab123c0694e5189d21dcc2984e4f80f601e432a4e498ebe1ae41f286131c8b17c4484c90908f914ee9bb872d0f265b24133944e89e713aca2389b6887f033c36d838d282d050e9bb86db0ef20fec3049231087e08cc96b84f3028614ea71ec4a92aa611a415285e32d4938d62bf8b3e9c631d442814e2b81ca5a1a714c6b91232232425794409c4f23d44468761067263dc195860d2f65389621586b908f9388626e84230a01387e3b993969c3742ec1d391569c2f03dca9c4e0d8d6209dc05882a49c07072ca064df7806e534a6f9c167023a5a2a6f3c1570271377644d932b101225642ae865f0f71376e9bb92412891376684f8fa908ee42726ebc69f0c7e5bf26ead377009e3d0a6e7c6370df9371e01c844b0822507a6e1c9550f7136f63f796849b6b57aca9e4db18ede1fbc9ae4dad89c21572667c26b199d369e111928c8c171d343fa860a9b470c0ca874d9f86fe364a6cdc80732a1365e0b18aaa9ad31b246b44d9384d652a26c7c2231acd362e1c1943a9b0f0c0441b4d83a67e1f326bfc6b70dc518d63b886351971083e023820e9a271dc431a879299cb0e0c9c74cdb8aee244a65cc7510ff21e4a504c6b70d2a1c1a4a8c42d0ade50824a1c33906020c6a43dc33d07510c5e3a08317062a642a41bc5c126e120c634a87b8905f1d3ca33481d8d620a923dfc15f20111cae06796e92e511c8e12096008d0f021406e8ed529ed1a16028804d0d1a1a0416f467d933215fc4ca45cd81ee173233ac25b084217f432845cf883a5c7a0c8c19106165d9a2e6c41f091e13722e5c0f7083e123cb2383fe897700cc0229628873f145c01e42c98a2e04e2154c1d505920342053d3590f3e029a11ed4cd2d0d08e6085926a819b103c98a40cb81ea5bd2053d95b0149023e13391ee8083105c25c93470a8500ee01d998300821cdc2e485cb0b9a1c8c047842507b2140c09884472c2a029c777819d016a08f441b97e70ca24934027804d008601443bd86dd073e03340658f2d1d363c846ec8eb1081600dc23b84ba8197250c7228f1f1d6a3882053c08f3306109433a85c90b9a0f64342846b0e6e1c8c281812f026201040659983011e10942e485cd07b219d4342846b014e00ec728882f088e0e7c40e80a8814f00ec0479983084a19d42e485cd07b21a142358e51105e1cdcb0a82390e46140c09885cb1b62366c6c981610492029cb0c8d8724ea011c6d6840d0375029ecc184251ca2366c01d804f014e1efc1d28da2814f00eccc184251ca2366c07b91ef04ce0e9c6cf408fb306010439b8723014e3bbc2818131025e023c065c5cd0b9e013c0188df3028a05249e280cb03ae5b1a047d983014e108c39b87230a0617242e683d91dde010434385cf011e02e415490b132c25422154c03b01be172ccc184232c3249d433e839f2c363bbc11c82a91b6a36c46c38dad1b2614641268aaa8553660c77782390076037c2e485cd08460f6422385cb0b9e5aac40f8813047e20c2047d983014e1cdc3918503025e04c4777808f033e3a22047c03b33063bbc21187370e46140c2e5961924ea19f404780410b921cac15490b127891cae01d80e50066172ccc184232c3249d4b0d8041009a03dc041823f0e55023e6bf8db11b0e36b40478519007a362a417c0eb01ca366a395c39f2d3d19f6cc48f2108363c921cfc16102a63892154c2392c36376c6ec8dc71afe36f46ea841b02c2093407281bb8a322aaa053d983047a06ec05380410d0a17242e6944907b2657403a812f32c20aa495940a7b306013441b998b014d04b62ca87d72f76544a053d983047a06ec01d81e9025a029c2df423d810201cc41b41bb8b92173c01f412d807603340dd8f2f330604b46ed8dcf1b8e094c01b969f0096010c6ea841d106d04b601d812d037705840af8ee2825b657401d80cd1e5e1a1c33a81bb025a067cbd14239806e00cc6c941bb808a00eccc185cb26da07ac156885110ae4daca7884710bf206ec98a80371d2e5a9c74a41bb847e4b0c741412d808a393c71e8e3504a600dcb4f40cd81da375a053d95d011e660c0268837010220bc020931f0076172c2e785cd07a604bc018887b0472023405399790cfa19d4380872b0e6e14dc39187990b9203340968df71a26184460d40cd8e561c8c3cc87370a6e32e4713823d03b61f5c6f380cd0739029e39c81e9014e389c0dd812d047a0b240ed87d7280a0e7a0ddcf3b1d763c92096ce1f0e561c8c3cc85c90b9604b46018c3f186e30b4cb9874b0f7a) (ReplayFast.packedGroup 6 0x1e8fb8459000e3bc498e8a4f2e62277a003c90508b218343238645000a001c3f783e710e24e44465808314624f7c4df48cb87ce36c44a08a2d07ae509c280487187ce36c43f786450c8e1834438894113c521c64ef8083806600e41eb93eb1efa25c40414005a3ee1ad4b98800487cf1d443f782258ede1e5a003ca4f27d64fa4540894114d5001648291f7000e0014030805f0ec6630c44998551196216c1f38871044927a646089552a7926ce21189a381fa13724cbcf571f1614647c2490188461372279c7b30ea2127c4f98901246650f42fc84f292e7097c1a544f392e613cc2c3857709d65f343a48997154222048fb9323136513ce3a884f2932f13acbe68969157a25cc2758e312f9a48cc0198987132e264498c83e503523e124b9c4eb2f9a1fe44d1838309d65f344b949a9919238924b9c0370e9226a4a9e490193e6288471881310e920e0c48087ef0ff22a6c546869525a524061c18749006e2404546953d12a62214a8189e892030e0c4b98a452af21e6c1a5825f1202375c5424a4589b650b2510c7a113e6170c01b84df09d229bc3b48749070656ac4f444f389e616e24d4c953110a540c4c049798ede5bea3ddd2af0f751ece3d98a9331d626a23d9c9f3093e28845688459148a1ac405b8979093e39cc3d98aa914770e0c48047b38eae0f5c640807f2ed9116601980390d3a15bc2168459118225543a487b294431d8c51d8a930706288452f9501148a1a742b78dc3156d28864808aa912f2630c95f895f148a4ccc7598a2094771af43b18979263e28841bf929b1d66257a24fc38b093d28960198037007243841478f7c8bb31a943fc93952af23caa24fcacd0bb227cc24f8a7d0b1639441ed877325ca36c456a81330ee61d443b1803b006e00d474d81311476275454b8a2506060df4a7595110c1a22143cc833506312a5e3a887af293252aa51dc76330aa258444694bb1405127e2ec8db115aa27cc24f8ac524662a5c3a886bd0f4625ec2e180330072142c2bd84e11126258c4af89031182242c48c88e714762abc9f486ab149210b434b891f08aa157c13484ad02e6381c30696fd243a086493a936d13aa63e45128385280a4b5cbfa94270a054db64d680cf3071381ecb2821d0dc65e1c17089d5319e26b251dc6931475127e9198a971b622b5435e876312f61fe49ca86a5093e3cac557860d2af2381c53e857b0f8e258c9bb8a029c0f1d443b9858b273a4b922ecc9f314c64dc42ec8e0714fa280c9b68aaf0c1e2b143fc8ef115aa0b6cb0189d4a6db0f9435f931d1de2292456a842b0afe0b6c95889d512c62304464936d08fa2b1425687f90d3e622a703d3710ee6381c65c8ac49c0f4dc44f98a630c1e2abc3a78e070fde2b549c1896311824db49f58a48a6db00cc01c85db88561a5c25784548bb34dc453189f3006e00e42ed8ac526da2abc34993790bb14e0eb988a028bb71fe42ed8aaf0e9e55947038ad503e629f22edc5db26f323f48fb890526f226b22edc03700721d2c2ed5371a6e226b29bbc0370072240c48585d927221a4c34d89d5158a292436782f30ff204629b8d371155e183453189f326ee23f48fb890526f3280c4a08a7d0d7e1dac9c885f113aa0f6cc108abd15aa630c54b53778c1a25ec01b80390bb21a4c34d8ac514921fe4325864909a64d6c2df53718c1a4db69b68a0283e707cc4a0536d8e9e27cc4d6936d15aa1fbc3b78dbd323a1e5c51289d5066a0c14a43536d93e6298c4d694eb07b60f9453e858f1ca14d7ec6b96f0a50b0f6c728449f8c7e127a55ec77325092ade0198039085a15bc22c4aa1806e00d41c0987e947700dc01c860f0bb127ce4f9838b1579240634c938f120217724f9c0370e920e0c51d8953110a540c4f94a3b87061d243da938f32a21a745508ab718ea28ea954d60504ca4aa26e1c8c11b85177601b80390e8e17729aac0e704864d546f544f9a6ee13e29add3772e3132069bb8c80a6674ddc9995357a6ee524a9a9d37731d94c7e9bb97e2a4834ddc9205319a6ee5192980d37726bd4b9e9bb935289a34ddc268523ba6ee48ea96fd37728a94b5e9bb9452a5874ddca825229a6ee48a295ad377278d4ace9bb94eca5534ddc9bc492ba6ee24aa91cd377247147b69bb91eca52b4ddc96b4435a6ee10d292dd37725bd494e9bb925aa49b4ddc9264031a6ee00c278fc57f2d8506ee0ab81ba85b7088c16d47358e8e4b9a1f7d8f71e3e24f216fd3770e6a0c2c184827529250b6e94681f3a56a4ac200dc6cd0992163c0a19301019e1a3416d82df271a0bd417b83ef003607cc0a081e4a49317043a5830112651cde39b872d0e661c94c4845bd83e616f243bc87732a147fe23c84b923fe59fa053c0e5014d48c607295ba8e331e8438c43658eca0d9290ac6932f8915663b28558a2371d84c7150b78f4a615a798c7471e613cbe3498f2e9bef012c6fb41438b4a050a712c4af1c49331e3d78cc6a0bb1a64a8650098e92658a096c7d102593d1e340994a9e871d04aeb4eef8e863bba72ac0f71ca90aa607a82a89b7b1dbc6de4f4181be3dd22cec77732a512ae2ce84aa9e7b0374a7b4f3b837257a21f6c40f07d93cc63d0947e9e5f1ad498c4f2d8ed65d0a794c30332213c963d097f29e431e94bf84f1f8e8a569a788d0b722353c1e3ad974c9ddf1d6cba74ee38ff2)) (q (ReplayFast.packedGroup 6 0x43827b5c3a71ed5551eaa390b2ab870a1c14b868ea8f719e4a3d55a78ce661ea00cd25b003153fe1c881e485370a2414d511d866e304a2ffc7ab2f7e60dca7f85fea17344741d390b880331d5cca18030802f006400b8194ab4b1d5cab450dd8db20b62739ce7321b9566e33c97eaab2f0e041035547aa8e4532ac2d0b3222e0e9c8a65137855e1a1a7decfbd226d55be0d68293035d559634a95d52a19556eae197931a9554363a49950804f009ca8655478746460288fd11f2a8b0e9c8aa549d88025272a9cc0292f51492ebdf95f9249554360158194aa0f03ac9354f95808e3e52815c0472055456e23d915a966b2cec59a8b392daa2ccaa00d27f0db25002a82c0ed01be3f1a892c89f0ae9448e8919125081244a2891c415081e448aa7fc3bd07f9497e2e783b724bd40ae025804920553e5602480451f2953de028825729b153d6022969ea8470734839461f884a173c237400d88965a3c006881f0c3e508aa76c0e901ba3faa3dfd3770f7d479620891e49ecf3d941d18f66a1c3013487054e980a25362944d6d70db24a22a70d097222a0e8c88854d3a9a6477c20791c2a9a7106420591d29e9b3d347d380dd1eb1533607280ed01be3d3a2b8c5510ae152f60a989e2a9570e4c0f254a9809a03c4a6c4f4d81ca037c7a646e983ee07e4a6c46e78dd2196437345098d2a1d0428454a38d6e641460e95848d1310941db85cf0c620ffa33bc07106a511ae33b868908d5524e9c7874729e94f0e17093c2a91b1b54bf653c3a7860e941d090a8a8ab0564a2a53cb84fa4f2c16c54838caa4fc4a6c547f88c6598aa33c053083a53627a5c0e101ce3d2aa32c109027506ee02381baa8ab05740a890269fff054c0b08ffe819b012c06654538212145c41a544f81d6039c7ad544183964b8aa16c6ab0e9e4872a15c32713e9507e0448178a82f1124ab743b588220ed48f250ad822a628a0a4c11502ca142c0a45095a14a42541d090aca81b0ac434350f18382504a874d0e9281a094412190f0a81b43a48738247221d43a61228253049e43a291ec253300146e612b8234a36b1de429b434186820cb40ab878287df170c30983ee9f47021c0428fa29d6b102c23a8eb49f1b48f40514f7d82b620523f3d1b523723e342248f7c8e9b1f9c3a6876f0f2e1e4c133816f069546e6225844f237146d68da8f8708a24762a04cfbf08ee44aa9e3d89f08f211d47f153c59ea211dc7c253bb889e3b3a9dbc41100192abe1358aaea73f0f7423e539d8b2259da951c43525454e562dc85b5272705bc0808b128b9309c42e486ab0d1d4e0e21886b90e314df634686830b0e647a9bcc7270e7613fa9bbc15d02c2058c800537188360584555536d81e60714b22849d2edd4cee2f18947285549d608186f9084e1372163c1ff058e014421285e3050610d4b364147823a051a282c3fd286613b428251f58f4261aa758c30306fa1d2475845e586fa1792872d59f0dbe07ca871c6d52f0514868fa83ab02a605842904c1d8ece1d8c3b28c1ca1c303d4a6c50d7ab4600ec9be44a588661b4c25250c180a2096ca6c50138ee21e5a808c6e5254e4a725d5c6bb0d721ad45d54f8b89961314a6c4f338ee64b92300c0cf0c013ace3b98eb29dab07240d54eb3b0921e4a3cac67b0ce61e52740c767065539ce808831522a9381e1808be29b870c045f44c8186022fd2568d4e10f692b363a483812f152b263ad87f2888711042218030958b1d04bbe45a18b42556a55ec30306fa0d7255bc37b23f923aeacd88ea80ef01dc1a54ab38ebe4a4447a94a30be2143c3bf4aaf8d76246a554c76706fe0c14bad9713129a6392550c4130795079e0f181e703da052254dd7ed15752a5e1818836952718bcc3b4a858d7a1adca464a8184e65aea53ec08702ed29be131825f054129aec7f83d894bf00cc0739314949f03a4b434a45a3f2244a51dc3772ae21ce41859356946f0e047594a3184a66332516c6ab2df9289601a815901d6200a510c1c32ebd0b2608882c893c703747408f3c93bf0784a7f81de937f1dc431d9396931b1c6c1af4977afd220a2261d33b2c72130a4b8c42d21de15bcaef496d83ee05c24b4cc7b1a5660b45dd4905814206b2465c26b06fe1aec1738695290622644aa8871a60e1c3cca8480d86fe203212ac2552fc11eceb3f80851da917ee13b80ad03024e7a2f2c3ad1e6624da279c5fb248d127e31f86fc800b127c3d9800509e517763b98bec88b315bca5f40b58d3a2ada002c9f3000a02d422c80370bba18342f286490c96232c3b189053186258c43889032eb228da482c7f908b221c44b68a2d099229142df81f729b1232e22c8871149e1dbcc1d898c90e31fe4522983f03ee07c44b494d88bcb001405a8a3b154917764f98005016a179455286990bba23f48fb8ef125a22b222f2c9f3000a02d43fc85e509a6578c354c6812891191687290e30bde435a2f2c459146e1a642ee88fd23ee3bc470f8a4f14621af444940b588b202d451f896d0ff217946eb863f276229143cd83d52aae097c93140b58e9e0f5c98e86a92b2e57b4280864512ee04c4a6c80b5190100160028083929a54f2003c217016213fa002c9f30dba00e40198035000e00143f78ef107ce502421290131efa28940d49127034643048c44005800a28ec5594005a3ee5cc4002860f13d9) (q (ReplayFast.packedGroup 6 0x88c18083372ec163763b68d86b1af1d443cc4bb39a222ecc96d8c18b19b4cdc20258c58c1a5692c60d31d1e8962c6180833720cd62461a19890b1570bcc3678118800f1d4490783d7000d628e1e89378b13f1b54bfd56078ece581ac4bc7410e9235b2c48c3371859622e19e8be29bbb15f46ee52bb8b864aeaa0dd41b2fb137762188ddcb0ff5644ad2587ba9260994bdf574d84f25d32bcad4c924753d16aad97948c7b3d149d48d6487e31b4c1f8863b2ff508c6118863d2f01480e9018206b0d7364c5bd58578e821dfab03c75b18411cae35a86132fbe17c410e83db0e55462e3a0918a9bbb6534c949606929364dc6ee894924f60d82c28c4ad316102c69079901042e02c2c24d8ab1a0561063ad9854ab5f2264983518d931a225a8c5c3052b5e56f2821d18d2316145c82155a18c625684a1b58198c1a50b2c00c6d504661822058c6b101610c3e47a87450d26186c1878836ad7b15fcb5e55afa46e138c288888b2235389e3a295ae95670c1419e9598931b0c047134361931a0d82192d7d9064a2aca945c76d04464a2c9464e2587ca3892bbbd7770dc11e5e39787969e6b145c79a546b89da51aabffc41b26855fce8ca904b0a2e4662714c6971c515fc6257989a9c8b0f9472257ed8c261422bf5c749327d47d63a491f4ab4350cca16474f8ee21d3cad057e9867a603abf3c33706025e3abf1c76d060a24d2bb1c6cf05e65d8a906d20d126d5f863a49720ac0f581c3e657c99012255c41857c586d20e5a84acf6b212909fe13f830904154b7e39d92deaf5b5d6c19b9548a22719e434086fc890f121cc834f6b9ed645141d39112af533ffca2a9002840308042f04f7d849e03847be564d8842593486057a386860cdc58152dfa5be0de2b7ac5cf0432519a8c1c3832de942d68c190b48c8729bc1aa46418c861904a6c5071810e02247a84439a0e20e9c83b427d84fa10e2bc9c501084651ca88cc42521810e6e8a790b5074e446215fc2bf07355df672a80292d453dae1d283a32219105620a8409238d1e3e3c787890e79243648691209ecf3d9c1d28f6aa307460c1d1914eaeeb496ca3580309b870c0c6e143638e920c0c1b1576f82ae058c811503b82be054c81d55e5a3c2419428c91cca18b138421895e4a11f423c862478b8e5a13fa104c2090e79172636d85c88f0b1e2c3c2873caedb13ac718449b80f6126aba7c40f23753d8e7b1846ea04f0554813574d84660b62ba1c0b302095ca63a19580ae3f1d14ac0571998be334c0c68c04adff19ec16c55818eb656043c056bf8e861e02915d6bf16d947b635b922b0abd064e0c991ecadfb0c0c1be9840952f1e9c54b56f586fa2c62b78c75128795ba6392872d0f255b4eabc879284e709cc01856cf8ea251aab66d4c9280525de0888976a0d71bbc835568bad16532ab63c6790d021c0ab5fcb19031a2c12b5dcc31022632228fcd1f930a95a9e3ad830331e647ea835c6f30d1d40be82c906b0bde40ba8f4d1d123d217bc883569b8d9218e410d568f9a8a63d46a4568b912e22149bf54d79ada329c0898c4ea8334cacb5f5295809a014c25142f7a52a129a17ac2f505ee536217cc2f905f6536295dc7a30ec650649915175874e45d249dd2bb0f6e253447291f71275291619b8a44a41b4834a6b5517a7360b0279ed6ab2a2e3cf2b42c8452c390b2e16582c30c114aae34a92ab10610afe15f82cb0d1d59de34a96cd1061407e04480109f273e4c158901eace322dc1f555e9b18a2db2a8ec85110a620fc9ac951d02715466088961caa2b4d64b47473985ce333a16fc73905bd4ede07493b6802303b400848778d6e21da78fc4711e3d3c760ac8f1c941b03a450654b38b2a52caa49c2572bd11efe0ac87be8cef01cc33b40a981ce02a2a32c699292532061818c80859305841644e59808a396271ac57d1c69090612095189937072464d534f82a251927ffc1591ffd28b612096fe8c8f191c51651cb8d2e5ffa85cc0df03d5000e0ab80029c7b1aac71e4e458d7e3912833c749312d3c760728f1ca0ab1ad48e544d18f5e1342816c2070c1e32427b1c2610415386e70d91209a6b1ac4acd846c9a1b415483385ef205933d67d795151ec508f6074823c8a0f014c018925b076e141a678c3a322a933ae85c915299bf5dd4675857d0af6337a675cceb0afe343263fccf119ea4d3c63f818d184d33d667a8d389a2f4a749538d7e99e333c468b85791a695986339867b05ad086610c95a485e342b40ef42ef85e20bbca6c430d872e078a104d671061a0824151444388865a0a516c219145955f6abe86e4a37b03dca0a4f03810e3c0a7f3cfe72379597e2318900ac8f0df463653c7a78e6374c4f562f874245fa75ac0e31d6958a607180ef1f7d586607380e92259437613890dca9670e44b4287e30e5e52caa73d61921fd3d3634a96cd32a13d2e7a58f4c9fcf11ec7f35361a6c2539a00cd5a5042e0062b10c3850369586e06f80e51ea158661939058ac2f26841118984ac2b10ccb7856058d6a1aec5744f4b81d63d2ab00c6b1054d57f605b81acabf31ac413982a4abdb0cdcb8e54e1a7865382af5c63d29b110e621c809e9ebb43041688104814f029cb4d4f599eba3d641d08f5aabd30b0c17e55dfa1d240ac409553989ee54e2788cf1122a1575e1d38f6ca70b0a549c250e184ca) (ReplayFast.packedGroup 6 0x2fe25ceccaf196e0e143a4838329322e745fc84c70d8a4b6c658859f12c21a9417088852ffa5d42438d2e9271d0d06905880710e10b961bf826b250e48bc450889711ea2234182887b0e8256f4b99834105ca0b8c38e4caf995e32cc993c7ef247d32be9938caf304a314a993d457264e314aa2bc3912ed60e24ca25327871632be65a8caf173a1b641c9932717f132be65a837f0e822fe419e8761060a138c5599747301e222c6588cad195e0cac31797b2a64f0dfc3a0833d0ec20c14271888b114609c4993832aa08b515c82280d897a71dcc3a884e90e7919762e187a709c210c432e95b497a3184cab24bcbb2522daa28fc765112615ec270851e92371ae448d47bd87065192398c7310f7a2f4430d8bd28e632f2c5e38bc884ef102c398427384ee09cacb6c4d7093565ae230845b0d1d22ee07184771175547e0ab951eb2d3146428b915eb2532d0c2bd8b4ead875b0cc9496c31c6a15ec5974d838d8a360a92ec6a524b9659e34f86410df965960729368aff3060cbfc586b86fe61aa9e0d7632e764f0499642df85be605acb1cca317322fcca438206b2c3174488d595f843a0b84c5f595dae622fa2bf4c1592d3d0cee19d82471d0152e63b094b8a08b0264347504386fe5fa204ac0952dbd145682190450a29656e5798207064a2c5acaccbc305ce3502ca9ccff05ce2ebaca5c4e93051650e3b48e44b27f324c0898c3ab25338d459855b38c1a528a9d2c40d26d1387e70f93a504ce56ca376c57d167500ee01d86ec812300ec04858278076609a1b5c03b06d5046e01d811aaf0300ecbc0478f80761e3a15fc03b057d1e1601d8784ab8700ecae1506b807641aa9c2c03b2709497e01d925eaaef00ecabb429b80760a6a944c03b25114a8e01d92a2a79700ec9e542c780760b1a99dc03b267514b601d852c9cdf00ec7374cc78076331a141c03b05055b4601d96d0912300ec448535780764d5a964c03b25914c0e01d9302813b00ec04e58478076611a92ac03b24a95cee01d973a89f700ec27d565980765962160c03b0581048e01d8122a4a300ec92842cd80760b3224ac03b092955d601d9574a93700eca4d51eb807647aa49cc03b1271497601d925c8d1f00ec347473d80761cf2c91c6953209647e1e296daa5571adc95559158d6e1af46ae58f38cf61a0c37e42f78dae0bdac4ecd6107ca34aab5dd6bb1a8d4e8636793a0af2b5e545b554c191f65302c46c16924a514de01d858b0ee64e9470f852d0d1214da30cd2d116fd0d1e3ae83470c321e0288dd11b007a5252c42cb470af62d4aaeed11b17dd545e1ed941aa0ab62346b24f438e8262744a988f512aa246434a95dd1e864154bcb97d90092090c25b9516a837506cc4243258e8262744a988f50f421ad430983251e8562163ae9884aa2f058cc7940f5a4ee00ec07a9516b10b1ad4c425911968a4ac459c590b8eb61d945a2587b8eb61e02bcacb2d095e2cf2a7ec75b29f91e5e3938796ae9b307494d55b3ab664e92aa4c37d2a915b3e03c987aa3db15ec8f6554b86fa552a1b1c38106c5001e3588006a8331b14a0c4487890e128a4a4c37f12911ece37c979481bb03743d956a789da5b3a44ac37f112949f61be96a6a2ef1aec93e42df8d4a0b7a78fc50b1e3d117e3ad91768127024c22f503b8daa5d3220ac413082922260b0903a84631b5411845578ade4a7c9878709085a1c4c4448556801b10440064f5d85863d721a0c76106814d56019935494771ebc51d41bb881a06eab38d6711005640622484beb1f315fc2bd8a54b1eb0764aec535fb31a42b27b3c6db26bd3d667b38f58b09b0764baf46f1908a379a376c6ed0de15c6692d8502807f569c150947b252e00faaf5d5eb0ec21d9c5b755eb96061d6c5834091af02024422f4cd7ae32335a813d473084a1402759d5eb2076409c850418d870e2c045b5818d162914ee3b985332ede14d40298eb30a7556ce7998e1f1ca210846ea53a78eb656cc3c1479d8f3a1a2472851778ec245da890d3a7224145c620b841922e15ea629b85cf09fd575e2fe997688bf117cbd05347aede51ba95ac5352ede1cec95a44bd8a864d1c25e53778eb61d9c9bb4f65abae3d928bbc75d18853ffe0b6958e86d71ebc1b54ffd9ffe3ff27b8d1771ee203a48b4578185160a7c34752b38a66014c959576f8e3e1c9429a564d950a4b443b1984ca8ab0d0c5c153778ec630fa001c04700053a3674685309fcf05041a54fdd9fba3f9a88ec34322393f7623a84791fb93ff6a2a97a902ae3ff2801d64d0bfa393a3dfc7bf26ee400aaf5c1612edd400e850815b02be400a8c9c2092f013c4e3b38f1325b1082631d95ea8237046c1044e9f9d3e464a5e3c6130c362f1ac79c4171555464e13a86af2b4e51ec347504989d6140a28ad1930a32412203bc07900ed14362868514aec30cdc1a18c208d831dac3609760b1db0c0419b928ab1830d0c3ad91f8aa931d6c1a183032b8a5522aa5c3372a955066a0c9306a3ff1834c6046b3990a1acc5f8413f8e8a5252093c13f024d127e34f849ea08b144c28e9044a3db13848f65177a2d245dc7b891ff1f955e661a1838699d333a42be857b19b933a6674857f1a1547fe22791fe887310e48364ba9975215ec2be8ba6a90f184c19e97990e1e521ac71c02f0801581e3b296069ac71da43af8d62aec3)))) (q (q (ReplayFast.packedGroup 6 0x4da4085809c8083002c0069031009e010489c93952276106c0a3850b2c9241cc08e81b72815051e89a800d20623b64839954f0216154441988492bb206fc1d94041801a40c400581690b5e070c8968417008241cc5059648808316bc896800d2062070c00581470082162c292400ba2220e7caa79073079a002a292d6b52c510f36189819b22290d162749792808300348188ed90a1606dc0b3811d226a16bcb57858b225a5ad4a048041089e1492005c39f222200d40069031212e16e42df96f922b6406c00581eb2d3e21541a288dc873f0034818879f10a60e7c84b85b922b607aa1cfd111107a238c455913b001a40c41cf800d2062059c41e88e3225a16d420b81c31416150a1d9d41f1f7d0e7e21392e704c20c5486c409d8a16508a009c159203d003604e8013073e44d489885b5079a401400683b289a34dbc2a143b3a25a105c268400da25a105c0ab90730a16146489581a31ed25864043844f014a206c412936b11aa14a425c84bf224e11c48f2800d07665ce489d43cd873e41cc89a81510222004c896812b106620e49b58821226216d420b88350a1614648958529224e11245278f6901f25a84b148623079914a6b1e94331f7e58a4b6e439f832e40140848151002606647b4912d226a04ac41c882114190306a9396ac802716bc89c9131226a055c28b80c1224e104c1cf907326e6004cb6c84510a4b06647b440c18b5e44e489885170182547c80240c18a4a0edc2d781330a520304c6896a28a5316bc89c91310a2e055c89a8fbf032e41cc2a898d48a4b16bc89c913122561034a299005032e16bc89c91312256103428b84d1807a41ca04ed0970b7216fc2689131224e0274add97772256401428c951e89a300e484b8153008e44d4898841309a23efc06f967b03d64da4b4f900510a6215428c823f27764dbc8958f6926ca014c20f80fd033a498c8399111067e592a268c5b92262425c76896f7092641ccb39803d1ed2142c28c95132c6644ac0ed9699083e1b5424b84d12f0206ba268c1a9121904f61db96a2822f15440438c44813b163c2c585830a163b442d7909702c2459c032841b081a406c0f5913b225640c442883b70a521494a8f8eb7107e5bbc2fb9563200a41cc09e90eb013a045c1938195222213447ff51678b5e425cbd98f692a26459c7df57b38b5e659484b5777aeee3da40ce90732b7644ac20697ab8a3200f2bbbc16101ca59cc0f5907310a25bdc9b58fbf2cfe11c4a19912b081a14649b45673a26a058407281eb10a64eec893879f10a220fcaa7900526be40c40888eb72c9e142c89595bb891650ca9ddc4132ce5459e06f9368a2bf00bcb4b515b81da039406f912d1ed2584c7df501b88261034893912b076e5482459c3432685188e038807d00fe1ba21e6c1510212083c095823f107220f492694671166238c89d9127079a188c9b25017a0363e4480e93bb202d3f16bd18b351f3b3e747e4916708ee457a7cecf9d1f8a11d47e34f9d88f2456a73ed96922b9245673e8f9c8fa3504c0da43d3ab7609d41c2891504060e1413a891525e6097405b87d103ee1ba492083d308d11f461c28275122a4bcc12e80b70f5e5e6c098924108d20f4c27d82ef0b6e16fc3e89816ac230c2c0c39404ab7709d41c280b726665422932c19b25e9471e35d86132eee6222845c7eb247d406610e8223259e358280ac4db2c212fb63b7983a8bbb1dbc5f645498992639a29bc5dd1ea61fe42a4875109d240542e785371ca140563a890cc8a6f163c29b4f8f938e27644ed89cd257e27027a9c0b70ff2134cc1f93052d8e3d4c1f3816f28053d4e3fc84d30b6a607c35197ab307e3d4c74b81f10b553d4e3fc84d30b6a607caa986a32f5660fc3a88f530c92192c9ad92650ee616aa7a9cf530ff2134c88993051972068caab4f538ff260fa7a0c0ed30053b3e80a8f5320323b3c7c74443831e110a3efc6d90fbd29f622796a8909f21442a1806503d505de0bb905703b246820bbd7fd02ee3e0c0a991a103b63f8442782ad13c5213e0a991a103a6422c08881771f06076c7f0884f14fa212c416c853217105debd990c7105a46840e981db211605dc7f0482da342074c0ed908b1fc2037c7a0936b10a239b48e34177b2524584156884f2f66431c1d2912902ee474c07d826323821bec17e4177811204444168176909f0d5c8d091d30fae0e5a416c0e3109e212c416885329e211e48e797b32b76431ac94c3a32ffb431cbd9c1c723415dae36d86d50bf14f5e2c685b88adb3edc1938fa08ac71b5c2b6856327ad4aa62c385b8a4cb49942d792a90df90b968c582e49cff39fc1a483aa87bf0f7c30b94eaa75b013c9d65747a8165fd2287c51b0a1e418aad7d1c90a224162a99d5750299515e09994baa6c34d84983465d8ed219729b8c0eb26e13eee1d48fb9849203ac17695332cc93c8691791f706fe15f4a79480d86fe09ac406870b0e1e3c84ad7435b86b6157a338c7a70ce132de34b97ca996b037c0768480996742b40d64cb18eea64aa656c6d923ad314e7dc83a31f752c7e5ce8cb5195e1fd465987f719622c7c65b8ddf12c223d4442875b0e8a0d0c3f98eef0c1a32b494c87c3041a3ca46294caf973a646c65a4b1f995e2c7a974d66d0a012fe619b83830e92167c1d486592ba2228a5cecb1f173a314c6578cb7159a) (q (ReplayFast.packedGroup 6 0x4f6c4aa89531182221447a97330c1a16dc2568453078a57d464685d30706540a172c3f106c2168417297350d3a1a6460093e918690b961fa8a8f151a0b921fac37f27124cac4ac83f5158a36c41c343f58ade540451f8a4105cb36c4172838686c30fc45c0837f30d22efca808b9f0ade0fd45e48747329e25544a688c111ca48bc1b0830506fe15bca50893f111636c41c395bd231665821fac3f1170236c41c3918b07ea2eda1f8cdb10e2e1b5c2d4856707e2188c300837f0d2a54042d189ff0eee13a497293d9305207042db85cf095a433439f995112aa253448c922f13f927fe36b85a90c4654041bf869503e216dc3a484ad098a65444aa894d123248bc4fe942f0b9e123c28090ad3212077a4fec7310dc2199c35a8ab28b4716a4b2a98310b461934398918503e2247eaab90ad033e078238bc39313fd188e173891e8c0327f417085a90eae188c1c980cf0c02500496298588c4736c44fe82e707e2159c91993e90e2e30fc5d08bc10ade188a61fc30506fe1a543a0918b09c650c4445893f2e66189488d47178ace0fc44fe82e724664fa41bf869517062dec5ba83f50ade2de438b875f09c247d24ffc5a3188927f62b383f106fe36c4a9e895911520eb41d4894d245e255448c83430dae16a448f837f0d2a30fc37186e5109e1064076815f066e27f44ff969e987f199c35a9287170660cc61f491f86fe1a543d386bb04d63ec43da870b0e1e4d8498380b91132246448f982b08524ab27d8c26b0d761e9c4aa894d10ea246491796c13056602c05c84ad2f61366e1bf959907521c3c6cd88a295674a1c5bf43f19b620fc45598fb10ace48cca7c910b188a2e144eb89d517762f0c270837d0e8a14f6b7e88a3127e0eac1d48e7f027e0ba4175853d2d3d31160f885a918893ec62d48bdd03e23116c1e80cf295642b4aab4ab385ce159c6d88ab32bda312a559d82d0acd1caeb6782fc87e3159c2d498211b620c0c1be910b156613a4acc982917ba0f6c3a2941a845f618c96783fb07e208bc39594e887eb1aac2d185a90eee1eac27492e50eae4fa47549829038255d41fa85b704e63112559cfb115664f645ea4fb1a7b23102559d3891566406444c887522ed297e4de850b08e2081cbeb83fb04121cae0a085328acf60942d486d70e56048c6d881f1276a328c52f85b718be12b434b8fb1040e658c1c9982129f2159a7d8d82517e616a43ba982317322634493982a8e5760942d48db10e56081c3ba98231f623efc7e6d53d1a4b26344a9472bb04a36c469298211f621cac7dfc4c7172d3ec65f8984316e5349635a8db10b5234945f8838303e2184cc0495649a4b36c42d4872b0d661cb42639823172d1ace3d08c792f9a54f43a486b312a51cae30997dd31ed15a627085c323e9159e3959291124e033c2b3979704d261722b3c5c30d6a184c395890725220d3c493842925050d7e2c385690ace1a0439695a88247161c69285870246512c2b184f70b3210148eb95a90fc61cb41a68567221651048b1917d208214740c28b468247161c7d087ef0fe248cc4db944d0f8205cc33c84290246340c6698ca3070e12bc34b86b90606312c88594792a965c9444c889717ba230448c8885111a4714be582e90c1a0d7c7a28d610eae08b43b5861523960834a5d956106310d7e3ba992b16d9048e2c3944d136e48cc27587f10f5a0d7c64f8c6d18be2fcc3b08fb10c1a186c3098c91040e1d5c3ba812324950d7e2c384f7136e05cca26923309d61fc43f78fa10606442c7e6835f113224647df968b182a3014623820d242a1a5cbe598c518713f3618199331f9a30546028c471882184c7d84fcd8e8a51e4aa5889703d222142db831d02525e4a7dfc303231a0d7a7d8c6970fe656fcbe54faf8d9649523c2d5310f093e9635c842b095e12027d0d8eb23053e4613882f32e36544c99c4f69870665ea7a8d5590f251976135865c9e6f060ca594f0387ca468a768c43d1e6e1b34b689278988b132c4484a5f8b224b2a527c89912c653ca505c5332ede13a4c6c90cc8cff19fc1cc48dda82651ba427c24f04a61b8a069d0452796034a422c4e92f512086a098e9a8f1751a4a6e87772ae909f618e80eb047102be057827c8c4754f44ac88a9129a48bc1c083030d2a0cdca3c953f0752419c0ba95068adb10b48f644098ea2140c28096e9011e5b22189c71f0f1503360668fcd00e201cc1a540cd90423ec40668299051e3f4409dc3a10015033601088211f62188c028804f0ada3edc1228fa102aa014c7f180571ea200cc09d8f91269e0c4c4228fd1051a002c0738a5f019a10247fd96971fad04ee7a8862300a2013c2b68fa102aa014c7f18ff5109e3ebc0cb8fa51e0604447fc813b10824d6450685af1fd5213e42783a31fa1213e4108fb1066a0a34af948218c46013c7d0831506223e447e881a50352067c7d7961b1d6e3e92311c04f1f42014c7f185191fe114a617e800a8a4b211c41f88e3109d05260a49368879b0424b7c43b382d25a021cfc16d12e506de21095d70bfa638a0a3c04b00721024b4f409d82c2106cb4f400d82c2574a005c00b2262058484b81f1001644c40ae800d2009002e898800b200a02740f8800d801a504c818409d801a40c42dc800b26be4012020c4272181002e0069031001605a402090970b7216fc8ad901b24d6) (ReplayFast.packedGroup 6 0x1ef4306931d14a24f4c54f85851c4a29b23ded53d12aa246448586950d6a014c028804d1b6a25043de49158d6a014c028804d1e5e5ed430787bd93b629b437182e11ecd1ab623a86ad0f7a1f0e1c58ada8f7b1fac2ca89b08d5b0e6c23a81770d5a1f5c2c885950b1a26ac03985ed00ea19544d380530c2626644ca83e523411ab63d8839b08ea1fec0bbc07100de01cc03a87f70fe21fe456d8ad3094a181c54181770caf16244da460780e201bc03980750b1e26d20bbca9f14da2b4c3a0850b143616ac5288c6707ca2b4c2f6805300e601d43298ab53262184434c890702ee201cb2844a58aee16142c592b9153e195c541439b88ea15dc1cd84a50fee1fc43fc860714da2b4c56d858525723e046224657a7aa2942303c7f90fee15dc02980510c0e62e4364862f0c1a182438f872d0cae298453489e50e82244ca7197328caf008c03a92b92849181e52c8abb157e16142c592b90e822a2c53a8a1d147912961cd84750aee12943f787f50cae181c52c85931341181e029805117921dc430486070da6183452e8a69138e5b2c95397e48caf014c0288a6d15861b4ca4744a5873611d42bb805300a2013403980750cae4fc43568a6d15a616142c584a50da62a7c5418a510c0a11bc9ea8a0f15b61f0c0898a2a8d5b11d402980510f7a1ab45308acf0da63e6430246ad803e007401080230d5a296c2c989a68d5b1d6c2bb805300a20134c41896111ea24542528a690d5a1fcc306861b0c0e295c4f2871f24e20dec47f49158aee620c4b18919122a29a451786971f1e186cafb8a569f1f01440268d7f2f0e0b8492789c6922b15dc029805100e601d4369860508de1834c41896111ea57dcc7b8a068f7b4fc497e46578aee296455c8abb0b222b0c3ad988312c223d432b92fd157d195e7c787f2873711d41cd89150aee2b0c361865715761fd43fc8abf15721a541c187490e0e1d9c4fa46579586195c3de8f8f157e15dc2f3895f100e0e0c9c791fd15464c7451e4f8f8fee2ae430d95f715451ef62bb85e712c223d456446578aee179c4b088f50eb618343f9439b88ea16c42bb805300a24fc47c78f970736183432b87f70d9218bc3048fab1f6a2ad418983c50f793ed63a086c3068656027d5cadb140e2ac4361833d2e51195e23a85b10aee3e3c7cb839b27e201cc03a86570ff50e6e9f8807100de014c028804d00e65c3c303860531720d4c17e871f0ce61fec9118389072e56141cd8fab223e1df48a584771f853e5e02980511f2e2b3c3fb8f990c0e1c7ca304f9980e601d432bd5f70cad3e5e9f88ad30aee014c02887b10ff662e4500862f12262ab44af87470d32201ca9d4f8fa7e2014c02887f50ff22f243b886090c0e19cc34186810c1a18c47c78adb159636d44ed4f8f80de01cc17e84711f2e3e644dc89cf20ba26f4a24838523e23e3a7ccd2ed12c6257c4818919100e5b2c4fd8aa720ba5d649c78a1f041a0decba84f97958e2ac450389d90d261d9c1738d169f0329449ea8a9e9d4301c4029804d009e01cc1a18355207240dc23b8f96988b014c0278ac3188a2a0a686c053009e3a2427490cd236a0f1455d8abf1d424afc55193eb1479311627491b4922b4fc42ca89a088eb01c4029804d009e01cc251891527e21fbc5d0847515764eb47eb8a7506aa2a2c1a18579178339f481e4475809a014c2518915174201c403780730fe201d43f7948308ea31142db81f1134e184c4d5447580e201bc03989150fe201d43f79483009a014c2518ba11a1a11d423d847917823e640298517237511d6038806f00e624543f880750fde520c026805309462e846868f8108ea3ed428b8fda9f6b013402984a3122a2e84038806f00e61fc403a87ef29063e0423a8fe11f334eb453c861314f53e060298051009a2f047da85ef1fb134360298051009a013c6868f8108f611d47cd4f8180a60134027905108f23e625d0c07100de01cc3f880750fde520c9f88053009e296452e8a610c264eb45298355068639f481f4915922a4eb42db81f1133124561c58fdd1fc63e04029804d009e15e448a89ff0ade16dc7f6851917423fc61c185149fd701c4037807300ea3fa60f889b49fc73e0456d857d0862013402793ad14fe4ac4270895f1362239c0f898ef0abd3f761c58fdd1fae2a627efc3e5157d3f769d68f811fae2a7c538857f133a013402781f103be05cc0c1889514313f5e27589b7289a008c03a85b7032e51ca7dfc04d009e07c4adb4fb18d6e0084c40895112be28bc403922d2a1a284c1bd80b704ea11a41eb95089f03013402984a30b6e3b3e0f88994988b014c02691cf1fee11dc8ed4bc98ee252325e0c053009a470423d8fe89743014c8df804d1fbe055c0d381a51d9e3e0408480c08a531b740378073055a0b9c2944b9f8f22563a3c7c78f2b1d2b16a098ab3aaae51bc2808531151f1d5c2e74a418b6a16e40cb8344947f1fc4c9a85b9032e555a4ffcfdd1fe527f65a78b510c362d2a38bc55120f5168e2d18623a1160b92300c3430e821d7c1bf8a37114624fc73f83a907561fcc8fd80eb0ba7106cc0945a38fe207c4c784567b1f61eda172c71707e260941728bd9193e311c6d88387067a0c141be9307301e0fd644b898d1ab90d860948e9a85cb1684c1283f105ca2fbc2d48c832a02316c34e856f085a36c40f883870e82))) (q (ReplayFast.packedGroup 6 0x53143a084870c1a1d6c4b088f506861e0215fca95148e4a7c99187cb0eb22a6a115c13705ba08aa159c13705b908ae1a38137009a0334028804f057e4bb44b1896112be23d41cd8449062208ac159847720be44041938a068567014c028804f29ce281a115c75b12061b0c3d18137009a03340298051009e01cc03a83a30566183432998570d923aac1ef8477082e3c9c87f94e7048a27c44b5869904550f7e0298051009e470c82f91010a323bd2159c6c30f46014c028804f29a662e44f98aa30b821a64518822b20be50ac880422b809a033402980510086013c071847708e6416487f94e7069e0554159822a8747242c09b804d019a014c0288043009e01cc03a85ed07be4fdc329902f02aa185c4ba83a30cee470c071923d1022207c4328137009a033402991c301c6014487f8705145a19141478ac11f0919de23b85ef22010e8e1d194ea8c2f1844c8183a388ee477a188c137068e0e6c22492ed12be201c4b18903159e2ab49c7831107462aea188c05300a262e430683108a47014c0288ab12d7e501c30698b9157d0e6e1a381370736147e567851f0893014c02684490199147e19e8a06873704dcadc834707362aec3a0851f067a27d228fc6c3009a033403880532b020d6430693170e090e6e1a38137009a0334029839b0746112633b835887470d1c09b83a32ec6274a1d1c137009a014c9e389ab038e43243b186c30746112425cc749287511261d387630cc2481c1118a0087370d1c09b804d019a01c4029807306aa0d0c1acd16b08ee458a15fc7c514c229a4a62896312c2257c481890b11ea201c1ac8a572b72296415f9763138e4e444f242bfab72296434f860d0e0a444c37e868300a6014430691e91e92257c4038a6914c24bfc15f8ab7145d0afe97f8a2f253e29542c491f1057d0d663ad805300a24e3c1ac860d0c2262e452c43598e821e04188c3112eb10d1e09b805300a201346b4835909464f1c8e8910723ba0d1c52c85ef12c6257c8f48903100e18fc52b82dd14d251643a386990baa11247a98a2e86b33d4c0298d69026e008c02680750736121cc83863f08521a3421e83d905ba3a5c1ac8c8b0fcd0d665268a3d146a28e465787630d7a4c8c3a3869909c2257ca1d92bb123a239c1bd82ff06b2579ca618a1087371f1409b8537073616ac23ac1f10b7d0e6e01180752eda5bc42df81972d060f64340849e868f4c8c9768a5885b713a475442479f6643dc23b90f882ef4c74558413788ea0e6c0bb8247026e0b6c1a383870fee2b3a1a3c13705b611d41cd81770aee4c8c4b088f5068e164c25c89b0868f0b6c09b8475073605dc12385772646258447a896311921af43b185b100e2014c021804d00e612e44bd8a690e8a0d541a383430fe63a848fd8dd90c2e055c4d8969f0b1232d42188a9889731fdc1a194072bee2a9a16dc13708ea0e6c0bb82470aee4c8c4b088f512c6242c3b182db0972184c3f944b994c22b3c25c95f7155912e6029804f2f6a29ec744946085b70e6c23a8177048e164c4d584750b16164c2c2847100e60e6c2f68177048e01d436e8655026e15dc99189631232242c35e98a52fbe184c16d97970dce197c34b8693097229fcafb8a728973102c28f80e30972233c47885752842267216dc05300a201341708f6705b6147c158838b13b1147e026804f1f3e14647f742db85ce272a09bc475073605dc12387b10f8a57ec23a839b02ee15dc991813705b6147c529858f1329147e2bb85850b1629e453892b9253e28ca16dc13708ea0e6c0bb82470aee4c8c4af88070d7a0b6c4a8851f0b0a164c4ce451f8fea298216dc13708ea0b6c2c29463145d0b6e09b82db0852147ca248a2e8a3f014c026990712290b6e285847502ee1f1416d85ab134e4ae44c742db826e11d41cd8177048e15dc991895f11ce014c021804d307225bc5308a550e821384af392bb02e60bfca028601142504de1cd84750aee05dc991895f11ce258446b896311921af43b18a87257e10c455581f309c20f94acf95e70a46147c24184190222055c07184bf11a22334421936b026e0b6c7ba4aab82ee11d41cd8a87257e15dc991895f048e201c5558a7b148e4fac6728aac955711d41cd8177150e10c423a839b02ee091c038807306aa1d0423a839b02ee091c2bb932312c223d4442896311921af43b185b100a6010c026834707060d0c3f98ea123f6376430b8157196a2aac107803706452a1e12385772646257c4038a8718ce36d42c194630fea28ca6daca710b1e2672633ca950b0629ea543ca87152a16244d54a8783e618342bb932312be201c4b1890b00e201bc03980753262319c543931d0fea28d2633c589133e4c744c787f5870647f23decfa123f9091e2bb932312be17b400f801d0042008c3bd87f50ff200143de8ac718ce296c1238a910b12269a123c77b2646258446b89631216232435e8763008610c474b8a7903e613841f2928d2b3e147c2918483048e10640ab80e32685319e47385770b0a162c5488a79277e2456a808a428f7b15dc991896312161ef448a8c67141e29a2633c94114bb3a5c53f4915922a293474b8a7f141e5fc45344a0f8b2626c248ac60f2b2a2ac23dec57726461ab6ac5895e82ef0e6c23a857702ee1ab43f787f515962b6c74b8695150654f43a489551192242c48c8915156a) (q (ReplayFast.packedGroup 6 0x4fc40398071069601bc17e805107360d1c55c89fb13a20e0c19b8223070a43b21a3c07300e20d2c294838513720e0c1a3439b80a22b1c503833713b20e6c17390e684570e3c1ef4225832a646c9f8822b06f6089455f8ac7140e289c39c89d9323a26c2112c19504560dec9f88225157227ec50f8337301e2744c8e89a6844b06541158137095a01cc038834b009a013c0668529044a16540f8991d03be1a1c4dc81a1066e3dca112c52900e601c41a58225074626e41ca938a8747014402690dc844b0dec9f882e1052a0a344d093f100e61ad4bf68f4d0e7e1d1c11285eb15590d661c1837d144d08ae0ca991b00e201cc1a5822b136206540398071069608ac1c1807300e20d2c4c2834780a2013c82590f5064e4522115c06f00e607c4c8e82fd29c1065691f932f323608ac0ca8979031e0aca0cac22b0d9604dc26984c9003e0074011844524ba0652115c6cb026e134c264801d004608ac1af844524b908ae997991b04560ace4d889ab130a26648c5898a845704dc26984c932364fc43d585dd12f20074011844505665cec4d8899512fe08ac4c541c780a601440e34043808604dc038806f00a60134027807300ea03342248feb068e478483191c921a2054c06f81eb136a214c2c985890b1e4d644578a6d153e2a0c2b783dd07c22944b5583c9132e118c8db43479fd616e2021c13700e201bc03980750086134c5288fe9089201c4037807300ea16e43038a83048e15bc54f98eb1369010e2248137095a2b2c3a4897d00a60144021804f0a520e0ca9e89db12a623d41a3877b17922b0c35a8f4d2aca0bac128860d0c2a4d0c0ab902e868f01c4029804f00e62b4c1aa8343287e5f64622431195160f9452a424780a6013caf241c78c5e62e209bc137038e091c1ac83a3062201c4037807300ea121c5288347153e15bc8ec84af14da4a542c989b4868f01c40378053009a01cc03a834714da195c9e34487826e091c0e3831106b20e8c243953d129a47dcb9889e0890f04dc0e3824706b20e8c1888487252a15dc24fc6ad2fc9121e09b81c7048e0d6418883a3090e1a5423a899d257a2652243d8eb132a63ac35b869500a601349e385770b0611ce4cc83832fd50e8e1888529009a033402980510892646c4ec8a4d0d2e0e8c170924f1ece2afc53492d1095e258c8e189190cee5f2a1d1c6b7074629a48e2892323ee4b6450343a3941e4a521acc137038e0c441d184470a520134066991b2a0202dc5348f3d06b11126c8d8ada874704dc0e38247062214a402680cd00a6008422489db2c2a149c53683a3016e09c41ac83d729da02147c694bd2a12405c0d290c8889304dc0e3831128c6111c294804d019a014c0278f3d0892540405b8a55132a3e1c7c28f571f6207c420588bb117a5a1467a4449816e0d66029804d278a3e1a1a3c58525290c4623a89a6848f04dc0e393f100e601d41238655062248fc1a384490b1a26ac23989a10c260d621a3c3470b2a269a1a3c44906230c441a3435980a6014402791d3220a146481742478622091c1a3d23f1329091e1ac8247068e4fc423984871572287c4d3839313a2202c4fd448786b211cc1a393f100a6013c91f898b1342170c3b483e50b7e1d344d895af0d2a47d2239d23f13311126029804d278d0d66029804f0b1a14ca15fc74d0b7d091e15f824706b21dbc3ef897e86b30c444ca93f10b3a01cc03a865500a6269c4cc89a113560f9430991a0848f167418893f100a6091c1ac89991e0626821acc31113c90d1e9f88449068e0f7c79b831112fe091e4ca8247044626821a3c44927e20e3c2398ab913a2088c00f801d0042008c1a3835888e70e3c294839112fd11264fd8449071e14a44dc43898712182a224d33513090f7e3428795308d0d6652d92950b52269a0e3c1c7026e46a402991a30816013406680e3009e413c1ac86dd235614640ab84bc848f014c028804d048d0e8e02680cd00a6013c1d14359838e04dc1ac43a3992a41621acc04d019a014c16ed1a908ee468a15fc59503e216ea159c5c10b862a8a115c98f04d61b1c7928899294d071e09b81c700a601342bb93c709463b3c2dd41c7826e0afc0e3822b05ba29a2115c1c7026e08ac159851e845704dc1a3822b038e0d649f897630d420e6e55f89d90446281a1acc13705ba2b6a0e3c22b00e201bc039807506b226d41ac81c7057e04dc4ca839b2ec62f5a1cdc39b071e262a1cdc3470d96127c3f680531ad2585c4e787471ea614dc2c389c113964f4c4e64359838e2fb40e382bf045604dc5369763026e0d1c0298d6933010d1e02680cd00a6014487f84772201071e115834700e201bc0398075136a014c09b804d04560afc1a38a6d278e071c2c7813715a62a0c1ac8a9f27aa60fc528435980a601345368589278d0d1e15f8137068e16844ca8053009a161c9e34347a65e04dc15f8359068e298452a8741132a0e444f2900d14250d1e09b804d00a64f1c2ca89ab130a0134066807100a601cc1a9834686b30134066807100a601cc53d8a5306a6279c1a3c33d06b10afe1158137252a0afc1a38591094a2b4a1a3c13704560afc0268053320e10f424392b90c7e0c445288a9f156a3a5c3a393d315050c462c89294857f4a5416e859115b508ae09b834704564a5416e8a0f257201340299907087a1b3415f804d00a6) (ReplayFast.packedGroup 6 0x13600b8023136e008409b801d09a6010c256807100a601cc51a84312b3e28f41128d6906a627848be833d148d008e02180212562258447a8765003e04dc00e84d3095a014c0288023131e162451a84312b3e28f46b498b913c20134523402380864ac44b088f512c6232436187650a1604dc26484ad00a6014434e842b257e11f401183111ad262e44f58a95009b183419e97108047010cc7584728043007c09b801d09a61324021802114a62c7c95f8a7131d62662010c01f026e007426984c9002e010c9d695cb0b1e36d44c792bf1329007e09b801d09920e2c0218a69003e00843ad8765159e14dc53f401f8aee15fc00f40218716007409b84c909a62934534842b095a010c36187c712c6232423e8021159e258447a888d06861fcc29181c7157e17bc9b38a068043014c29b8d69068e29fa00ec01d0716010c0108ac706fe0c0c3a48eb12e2e29e43ac82da80430e2c00e835706b2008c02190690d2a014c027874900424b4c74b84e9236a2aea011c0430046013499589671bbe4a74567876514b9013602186b7026e12b4037805300a2013403a9653157a27641348661320a1b9430682e12e1e0b6455f86db0c1e05dc26e402392465d6c503401d8716007474b8017026e01c4029804f00e6008c5638a1f14f250141c283830e5e14541a585ad2745008e74b838b002e010c09b807100a6013c0398021144e29fca02876505fe1cbc94e834b140e25849d18337111a16b473e832c80431a5402186b7026e12b402980510e920e0c7a6943b2aca4b4c17387650c1a29d4b8789ca803b010c3e2838b0ff6005c038806f00e60d5400e94050e5e008400582fd293252349bb89a7008604dc25686b7253a258c48c86e50dce1a5434b91ff1499008600b94050e761c9c1c28021004601cc03a82e1278600fc97984ff034629aa00ec07300e20d5402187c50ff6005c09b84ad144e288c50f83590e920d0c35b8f4d009a0334028804f20fe41048798089003908ae3b19716832b3ab46c741858a1e56ba041c75b2e2d00764bb96b2802f0e2c00b8195003a020c0b98043030a4eb4529857d0566060c4cc418581064eb40b9804314e23efc0c7867d0565020e09b84c1003e020c9d6822a810715bc9d68b9c803f4eb453f401d832a05cc0218137030a063c0c1801d0992130400f8a99158e15b4526401f933a010c2b798db0106290a00ec1850306063c285819502e6010c3e28137003e007401080232d8626c41c48a550ade636c517894d09a654f452d438980864ac44af88e7100e0e24af3899c871304dc218842b146a134ca9e8a90830b005c0c28fbf071226c400b8fbf0a16010c33e8173112a262a1c4d233030b010c3b28173026e061426083890af613843e5895f11ce157c2168a4d112a28421c4c04314323ac454c4185b1f20e6a00bc173008615dc00b8593030a060c2c7838905660e6e1cd889515324314534439b943243145094389826e16b4c8d4017802e06521a3cfdf14d10ace50b889514fd005e09b85ad0aee010c3e2807100de01cc03a82b3002e267497789b10ade263c26984c1134e26542d593eb1d2e267c4d596d51a1906560ca83470b120aca1a3c19502e6010c1a3899d0b26060c2c78a55143229c490294ca868f04dc0ca85ad0aee05cc021807100de01cc03a8347002e091c4cc858b132a156c4048965296a53144d8838913550d1e09b81950b5a074c8d742b38aee05cc021818f131622544d894cb2656259ca6297e51d2908ae9198a70832b065402187c5045626740c7839900a6013402791ad209a46747e9851d08f626642cb8994845706540b9822b275a2662115c043026e1d942708559309e1adc4ca84c9134d06560b98043026e014c02781850306065450c8533142e1d942708559309e1adc50984c9143d06560c2817329960e2c995895911362024021813700a601340ca938d09a608ac54c8a350d3a6392115c55b045506561c5932b12b2010c029804f056614cc0ca42b395322a441bf8830832b522c0ca422b929229a20cac94914fd010e09b807100de014c026804f00e601d402181950b5a16cc2998a830456294415989b51f7e077c54f8173030610b4270855d145623bc404932b12ae52c43e1422b832a010c09b85ad0456065409b84d31596130453686b9008616b42568347279a2b6c1c187492aca3d3430682e105ce4c744ed86b1016e42c49ba434780a6013c2998a830af22b4c029804f0a662a0c038807306aa0d0c5e042b3832a29441598a9f0ade1f0a159c043026e16b4038807300de01d40ca8fbf136908aea268a9e844b014c02886f5317106560ca8043026e014c026804f0fd61fbc2d685b30a660894a5582b2844b010c09b85ad0fe201bc029804d00ea0894255944d09b908960378073008606543f882fd026e014c02785ad0a661fbc3f593f1095a01d41a382e517421374112822b137108961128a1f040e2774a438a22844b08941738ac7157227ec8218386844b01cc03a865500a601347de91ff06fe089455c8ccf13f5089634a880d04490d1e4d3898b2c0a26c44d5897f06fe1d041738f4c845727644de89d32316272a112ca8b13d627348e38a94832b08ac9f88043026e01c4037804d009e01cc3f887eb0fde16b42d982fd06a653fc4c2897f134e131c1cd404380860654112822b3236)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54b1d44cd870a5d4a222d5332826555a219c4ef06161cf21acd98b06b10c962198cc6857f0afc3f587ef06490f06bd08445078213fa1acc0772bfe1374cbe430f8a063b7c28042bf86b236c41878359057e081c3b796d727be3bc43188b0d16162c3c588998717262c6215fc2bf06b21dbcb6b93df16190afe36c83590ede5b5c3a893e51616475c285876f0bda3d442bb8b0f07ca10ac3b48ef10c1a4734722856f095a0afc58c435987160d62224c57916150d661ac93df323a2c321acc32506b2111c224991d08a613343a085ff0ade4f54877906515e6254c28b982e8bff0c3cc8e8b0e899b647458b4325888e11241ac830f0fe21d24302992b05ca1cb43ba82070bfe0c943598386864b13342b78a1b18d20c945f245ff8bfe31e2302c44708922c3418787490fe22c5c58790ef0c0a349457946058ade656c58a45ff98e2285463b856f1e85133664185bb18c9114ebaf814d02961cdc2818501005a01fca384359888e0d64224d82109d21ddc2c68ac525c90d666518c7b06b231b42248c9f0fe2647458c4449861e321c2bc842d095e3924103877532562c621acc5a316310c3e1878ccd02450c3e65685a1162e161c4db835915e504362248453171a1d7c3a2810d173613345c787a509c217fc5ca86050fd62e64a9e895512a62b7c48188f5061e0b943f98b911716183450d931d171118160868b9b247e2b7a2ffc4cd171e04345cd844906861dec3f8972d17322b7c6e3834d171215bc8bc44cd889204345cd8ccd17323e842c38453171a1d7c91989b70f8251345c586790d1a2e248fe895311ea1fcc3068a3f172a16ec30d8207172217fc3ab83d5243904360868b8f099a2e244a78ade899b04345c7844906861d142298b8d09d648cc5c592a10afe179cac0896112be221440384cd0f7a2e62266c60d08920d0c3a287552e5a4b845ca81290c362e44b049224821b13345cc86af099a2e64940972d021913362298b8d0af611241a187450ebe0e0c9e98b892a024a84ac087070c1a1a6498e8b90821b114c5c6857b08921f141a187450ebe1dec4dd8b950ff61adcc40958d12c62584306861b0c4e189448c888511ea2e448fd92990a7e083498e927117120dec34b83230636043440a84b705d61b92229c453089213345ca86052526184c30d8b910a161834beb87b10ef61f143fd93eb17124afc5c78583136e166ca9c8a408c0b13345ca84490e822e6c27486050b1a60a41ed941b040e3f345b944cd8c0e2e44997860b099a07c456f460b8d3211245cd875b0e821b0c6c544cd9716162c2664607a7d62e249978b9b0c0e2e2c95f8b8f25421a74224875b0e8250ec3d88fa08c0f13a43039211171d181e9978b9b30b6081c9f58b890d3a11243a0856f25a91816224833d16e51126224845387162e62224cb97089218145c6845317162e6c958895f100e1d241c1953d0f6a2e5434e8f53171118165cb845317162b7c2248b9b0a6e2e542cd8b8f0afa127a2abc38310ed114e56f81f1172e155c5c68537172a1a542248b9b15be164c2db85b92ee2165c25684cb0c0a2e245c78a5f12aa15bc21688c11232114cbce9905078a60645c84557972e11245cd8adf0b2607c424c8b8f0af654042dc8b890ff2155c5ca46058ff254f45ca44499de20f9c3f784490b2a2b7a2f7c4e10af64aea237c07d00fe11bc30243f78da60fda2f5cc531f4d177616182a287c3060c13a83e08bb31b2426c8dce84231d0c3ad837d06060d0caa4927d1b4657142d48161114224f410883a90fe603ac310887e86830dfc1a045bb8d2a1d04c6983e5120e4a44a0d8807124e65441d097968b530c0c1be98951e5116162bb837b23a9157e3a4869d1b15156e8b8840d22c91566341867b01ee47aa2a3c3d10061014e029949a88130d7cb7985b9032e41221b1c26b06c50d662c3835906021d8419c87b10e8a063c8c191fd12a62214446831d063604a410687c125ee1a34c50820a802f005c20440b1802e02c21e9c01707a5110e00b844284e7005c1394529802e659a16fc01705bd0bde00b82f68a4f005c9c94523802e5c6228fc0172325082600b82088a3b005c95a4007802e001a287c0170f6513e600b92de897b005c3204193802e064a255c0173131129600b97748947005cb6942f5802e0bd217cc01705f10bbe00b82ee8033005c00c4487802e1ba2239c0172545112600b9394886b005c7c543e1802e28ea047c017011d0f7e00b85d88037005c00d43c9802e376a190c0170641050e00b81428747005c589439b802e151a1c4c0172af10d6600b84f886a7005c9ad4347802e4cca188c01726ad0b6e00b931e8567005c9204247802e4c62112c0172601071e00b965a82ef005c91d4137802e4b5a066c01723dd01d600b92c280e7005c9144071802e24aa037c0172471014e00b843480a3005c92d404f802e498a018c0170061013600b94d880875754b2840238d6e55f2010c15302c2418a00fc6932f3900768f18c9d23a1005e0218137003a1324010850b002e15ec33e857f31d6295200bc021003e04dc00e84d30992005c0118a2f009a16b412389950ade162452a404d936e29542b793d523ce1fe453040238042007c09b801d0992005c02184ad00e2014c03986c32562258c4648023136e013421592bf08fa0c441128d6906a627ac8be833d1529) (ReplayFast.packedGroup 6 0x2f62e285c30a320faa053cefd0b8217145508efd014e398c45a883d0026386405e83cd1be902fe0ce8da0817b00e445680a71cc602f472080a71cc622bc42980131c3206749188da0817b20fc0098e19008e171c2e2951902220b2428c87fd1dfe3be404480871ba2368424e951303b63bca053c8b5107a004c70c80a72a6a37d2053c8ad0072004c70c80470b8e17140d181971b423904047c08702221ff2009c0c30b8a17040098ef7011e37d4856850b1dfa104c29783ca811f023c6f98e410216004c77b80c31dfa557c359408f811e029c72081c91ba2004c77b8efd0826398c06186a1115e20b2053c0131dee3bf42098e63014e37d435095512cc9029e0098ef71dfa104c2e285c30b8242b428580a711723be2053d0ad1cc6029c07580ed1d7a3bec20f8738814f42b428580131dee3bf420982a8811f398c77e94131bea004c77b80c308261a8445788b511b620f42a196650a164b8c72040138026504c0478efb014e3af42e185c1017a059ca6e9469023e02fc47d811d1e02094420c86df0c5104760158df51af2047205fc013017a51a408f802b29ba059ca098df51af202fc780811d823a3b4cb4b874c823b13d43c740bf91be004c05e94dd0a16023c77d80c30832150c77e40bd8026029c75e8d791cc60e9c7698f05281639bc1a640138026072c7794013858e0474720808f1df63bf420b80a71d7a03bc0618e631de607546e8801308f202246fa80bf215a20ac28584d0811f3bf421180a71d7a0a0c731808f027a02f40d58169028908162e285c3081a59c20d5d413009a4d1407e81aa827b00d40198df51b42059407e804c817b02f4780841b014e3af4128808f0506398c075842307da3be41db813d0282013407b8dd1008a027209ec0c32d4653d46e840bd8506398c0538ebd1af204f405e8ea703823be410283ed049e09247698e8b02d207fc2f084f3267655da102c037040a457c74543ed809603ac06185c50b86200c45b83eb0a260b1e77f81d91de5081601b80331d1651fc6d041c1876e17dcab181c0817b090c05e413d814e3af41418e6301d6030c6bc806b081a3be41db85f72ac60704753813d10d238b20e0d6410bfa08149dc868e827b171c2e1813c811f029c75e82831cc6023c0e08f0104ce051209ec227056204f20e0c23f083602f47538259028b0e9c76940bd81d6030c05e813d9ba2075477940bd8092171c2e182b1044e21a443688031056000405e408f847e01f403c82831cc6108c0538ebd0b8e17149a281450296504c7208025020e142c6fa813d006a3b4c04792531e023a9c20d8049038228946e880890ff90a0e21180a71d7a030c2e385c502ce4b9c6f98101047e390408e94dd28d2504c2858025020e37d401a813d1da6023c9298f011d4e106c02481c11ba2038404492728383171c72a83ed1df104f66fa813d1e0209843a6413d9bea390435789110f3e553a08ec1c11de5029e08e84230dd23b4c0538e6325ce097474583151bea43c477940a79dfa047416390ad1bea030c09e844708c6368407280a6827b04743748ed3058e42b46fa83151d16040c78286fb120211c43aa88f90d5e3c04141952f0ef604f23aad0ad1bea030c42c883b2172553c6e88e4103924b8a141cdf505063b4a09ec0c30b8a170c2a588d926de22dc42a83e921723be409e8dd0858f04743748ed3058e3bf2374c2630dd10b1e08e84230e72142c163879508361d5478047958186150a3aacdf5023a0a0e6bc840d1df20a0c3a6c3151d150a0e1db85f72cc6116c14142c7823a108c39c8df50a1635e447088d911f222dc3578f0102ee1be4163840d062a3be474583b70bee598cb34996a858f37d40f4811d0b8a170c16383eb01ca3be418a8da1076e51fc74547398a16040c0618165095605dc7698f011dfa1df420d94c10d5d1c3e357970b1155047639c811d0a16398c77d8efd082e03b4163cefd05534da4731411d8e72398c77d80ed0186171c2e290ad1bea00d41548dd1008a0b1c083811d1c8202243a642c78552374402290ad1bea00d439c8e631df63bf420b80ed0e1e3b4c0619567018635e4b7688131e02092c1228e8b058e3a9a154c7551b4202341548ef28eab42b439c8efb01421d546e8879525c606aa3cad0ad1da91d5673190ad1bea3c74238847728663be23a6c7fd1c591ce677e80ff02ce1c3c7698efb0186171c2e184170e7253dc0268ea7047e099412e80491e023a2c3578037121e245c47c806d10d2397407182271b423744156808d037e034239cc41702ce17142e18425083a3c0477c86af121e22dc1f597050a165a3477f473782160052387c16928051ba621181031ba91b9e13280cc8d6717142e08aa08d5f170c2e0877d04a6106c31546a18b8a17041e540c38186398c0b08efc8187030c76981631df9030e0618df502ba3bf2061c0c31c32055c77e40c3822a030c7794685810e19f60d18da08cf7022433bc1971c81195e384870f2b8a248a329c6b70d72341a322d0cd0bf24a921fdc60f1c89031e2d283fb0286031c1174641ad3e05840a993128c4b1ad4ae046218e8a0d0c78346178dae4b2230ad4330a01182e7d286872395181e2c195cb09ee2902302c3830fe650448fe45ff85e609c4c3a455d8f4a10c448d446d834611b2284c61b0a1113be19b9806821f043c085855c802b)) (q (ReplayFast.packedGroup 6 0x37bc12885c70b8602446f480a924de03dc6f68db9028b0ac4113413d8dd237f405e8de08153097c026814f246902462e385c10121018601e84231b02171c2e185c1020201846f880710a4e05bc6f78e01009a494c128840f04be37b46f4821310ba219c4348917044e0b9c31440618096116c23085c50b8601847008dfd081a058c08e80a9116e0fac28985af1bfd0476127824b018737bc1468de8815300cc6b88e59100636e40738def0582143a048c21310c2207c05440618e1e37f201ecd81084601846f7803d2f4e1bec702403d9b0201846f780911bca039423881031ae213241468dfd1bd205840f58851018622dc6f8803d04c637ec17e85cf090a1722061c24b0b8e1704429885f0425018601984231ae2039c0618e01023a04f40308dfb028a1234242829a80c30944025840f02b613742388061116e200c702814f0b66013412f87be82b7103c02585c30b821b74314891711f601b446f814f044a097c6f888ab1bf904f60618e0104a2039c01980f7099636e404281451bf604f4a944145876e0d14a19413d82023794aa181611bf90476700825101ce171c2e08de90426218440f813d01ee047209ec5c70b8237a41098861103e219c48b885d116e38042e1813d1bf6103c030862908e21b74480413d8b9e1d5cb3385cd023b2b046dc40c3812237946b885c70b82030c6f482490426217c1d388531be23814133879129de48c46f040c38846178c06186a5051259b4375868e8187598ca9783bb1c6102462d98e04807b17142e1840d07d1003e009800f007a0a7c0d48d71012236e41458293053237bc0618dfc812303f4231828b011a1254b2c80d5120263ac36780908187038402285c70b8237a412482131bd200dc23180fd10be030c1db8dfb034e10346f28161101d030e42e88b710be37a401b955725ee35c421185c50b86582c1a28757045a030c6fd840d07d2203c238814f097a2402061c3bf0c5e224201ec1a91bf100561d38eda801f004c01e850b001e04f400a406784a203ac10740158b8e170414982991d8a3a44124831504263b6c43188392a6a04ac56b8e1c801f004c01e850b00ce118c2118129269a003c046828b053e1254b2c89a32dbe63ac049973a801f057407e81a10846171c2e082930532069c08e8315002a003c095883910c6084c1248e390112372a00ac0bf006a171c2e28145002a041c084810b0185051601a85c70b8a02fc39b8e3a8187623c70440bf8092011c0228dbb1b9a62346e4406780260a6414981a703423a640618863107239c4b328e46807b004c01e80bf00ce04f401a85c70b8a069c73481a11c86042cb328833107a20fc42488f7113e546470e815b1e32584c6e980450289056e38886630cb61c2c2a8857302f663a42c041458112005209ec159034e39a208ece331b8a399c729406781fa118c0d082930532069c033811d1c8d019e2e385c50b8617040a7806700d205640ad8e531cbe084c1d1885d2dea22dc1f58e6a823b042c095883910c63a64061c5c70b82084c1248ec8807b004c01e80bf8b8e17040d081a71c9639d4b32883910c60a4c14c8ecb1d3a017e1248212807b004c0d38013007a39a40d08e4302165924032926a807b118c211801302524d3401e805f0aee02fc4d184912f0102fe009846303425a0c9a695570b861704b9697810dd61b2c3648cb9017e0d141e88cc31a9615bc69840bf8cc6196c2e18d231a42475468f405f8026118c0d08129007a5a0c9a685b9014e017c26486ef0de6024202fc4630846017c4d140a789d22aca02fc0a1095a1c44334865b0b862c7c22a88bf23ee017c36b86d30db6348cc2a8bb480bf5e04009403d88c6108c05084ad0026198c334865b0e1619e41dc966d28e60d141c5829909d62c7c116809308aa183426488c11186255449687b50dc2349a009c0131c3200f46fa81091dfa017c6f388410026386401e8d4d1be901862e285c3081e0fa201ec03d1df9017608184aa807b017c05f80a71dee004c70c80c31af2170c01e8da100ba398c072805b26d207ac77c841b10a22154a8e83b71e020704434936f088e598c75385411d1609043bd8fff1da5017601e8da10cee017c02e80131c32011c2e385c50222021c3ff88411bcd00f602f80131c320674720803d0346398a02fc50b00bd00f675b80650079016e206805b0179017e05f80a71dee004c08e8e1880bb02fc0538ef70026386402f806100ba3bf4001850b023b145c28c8eff2b763be205fcefd017e398c77d813d1bea004c70c811d022219da08ecefb017e398c09e8df5028a374408e81ab032e1a14720411d8026386428b811d1dfd06ae0098e19008e171c2e28de710820a0c3ff41459df602fc731813d1bea05140d58283806619f20d5c0e3014e3bdc0098e19008e030c2e385c50ffe06ac420847108ee04e477c850b2865051609e867b1be904f60538ef7002638640238035021204f477f81450a16146408e8ef91ba250cc0718471035602140448da1033239020d5c5c70b8a356a0a2c0131c32105c498884711c61e5209ec0131c32042420b851726e502fe77d80ed017e37d4009967b1c3104760538ef70026386428585192c7a3be205fcefb03d216dc0768417014e3bdc0098e1926d2142c28c8ef92c7a50cc6e88471017e4dac4288e6c817f53c4b3f80bf1c81) (q (ReplayFast.packedGroup 6 0x9842f1969731fa01340178e5701ee568c02493551b82111ca914061834a394a022c0451b0a05940bb83a71b3101160af804500c205940bb83a7033e589c71c40619c22091414485c70b82018414682131c1d01862e385c310ba21a411382ad0a1d0116c7e804500c263f470780450b8e17041098861103e58dc0cf8e0880c303942e385c102ca446407b8061033e084c430881f2c6e01a65608dbe80c305940bb98fd017d011612580bd1c1e05940bb4015801a0114034806d002a055408e819f1c6d0056006806900da00540aa98fd00c202f408e80e503d6214c42f819f0b8e1704054411d81ca0a62030c1030df2524a00ad8fd00da01a400a8241017a01841d38d75038102fe1d38e84817b092c1278e8480c30394019815500c20e9c7634015b1fa01a403681a51e1a03940198155002a217445b80bd00c235ec0e08f0a817b01ac12580bd1ae607047494015802a092c747406d808a01a40d28e5731fa394c12598fd1ca6171c2e0821310ba023c0524069808a109c6ca825b00d23634080816b009901a60228d95074e366408186f929263692022c069017e011443783a700da0292054c2131c6502960cf81a51c5d01b601980470b8e17140438111100901a603483271b3202940368033084e040402682611d0a065c1008e38814b05ac036ce5b01ca592c0cf8e3880d30114435885f048a171c2e0817702d601a414682131d3101a6022886b10be091400ac1550df2040c2e385c1052a0a1414682131b22394c6b9803301ca018474983b7112217dccb5400d8b8e17046d58033001a3b6c00a8ec502ee05940b58e1d1cd203940348eaf048a0114435885f051a084c748406982ee059470e8f17029e1be476d828d1d22092c0308f150cea20bc8014045848a01a200ac015008901a62e385c30451005600a800d884e067c1cd82671c86036c00689291c390036047881b2a990026009800f007a04f40048ec51e2e0034022c1a51cd1003678d841b04a236ac2e185c102c2011476d819f02da390c006862b0ef658ac68e92531d5e01249aa404582c2106c6d580e700660cd435780a900da056c48880451e2a4d646e980f7091e4f9cb1b8e428013004c007813d007a00246cc8069014a367405fc1a5074e3632052cd99034a36cc1288d8d02c203ac15582a880d3003c6d740098026003c09e803d05060a6c0048ee1033e06947388f391d92391c12885c30b82589c034834d0ef618ac006d63726b22442004c1a50012067c0068ecd1cf6393407381612c49003620d800d1cb603940a4400d8836170c2e08251215a142c155862b2e161502004c423034a059475c8ee91cbe106c128811d0012013407b8dcd0976215c10740099cbe039c128811d083600cc21185c30b8201e414f86290dba083c429885526b20034aa18009017e3b7405284470b990aa620d85c30b8218ac14fc8b12acd0a6e14d81a5033e0aa414f8e0b301a382214fc0e70066011c0ab829f1c5e174c726429f82ae011c07380330b8e1714043808f022221443ff8e6d053e39ea154ce5b1c72384c0728e6d011e214214fc41b04a2203a14dc1a51d92388c73880e702a6067c7238299811e38b2141c013001e04f4141803c85130e9c709428385060a24145c1a51ce10a260cf81a51c5e39ec72d86af01ce24449ac954c85070e9c0f483351d923b343be8253050509061d38ec88403021c02485c70b8a170c12081112fa504f601e8cc9027a08046ce870f1b5d08060d28201051a067c14482830efa397c71d811d2c4d0a26129824d1d0d0a0e20d85c30b8218ac45888550e1e083e72f80e51cd908163be8eec84030694738811d033e589c72341ab81ca02140f5885110a64dac9ac967f014a11c422397a682f735dc1db848f2d461734285846108b63adc16080951c75056e76d8e1d008e106c054413d999236cc77481a50279023e02380330b8e1714047413d9e7239ec0b1819f2c4e393208ec15f02c23b82061c1a51cbd02a6129960f0d5d02460d28d8c80db103c02585c50b8636ac76d8f170066094c0b186af121e245c45b806d07d602f4072850b0a2638747348a211e3100f601e8df880c3011c28c8204807b36040198423007a0f5c0308dfb1bfa030c08e80911bde01c43748de51ffa378409e80e5008e56ec2858e9b0e3a5c34700409181864bdc6fe83cf006635c407380a91bfe122cadd952124a2142c6f0804702ae024438e8e008123111c6b885f7012265aa054c11d018615dc09e84c1088e108ca198e9b06a237b40ad8db901ee02a46ea415b888e171c2e182b1044e5b9c435411d818637f41e7845b088e35c46f8811d1bde1c3c70085f732d61304a19946f01230804048413da68e1304a19411d9be235c408e870f1c0104762fb938481870f3c08e8e0104a20934061411d88b635c42fb996b023a0a146f7411d9ae2092414d8de88153097c048c0911bd1018601e83d708b611846c08033009601846f280e5027a02a46f8815f023a3804207825300da245c3578dfc823b0f5c230845b027a02a46f8815f01ca012c0198dfd081a04741d393431bde1decb8640a9916e03942238423015238040ad84d709361e44702415b84ce37546f08dfd081a02f209ec44710a2206c71596ab1bc636e4b7b80f7289a48c46f0970706d6326a054c40f0096108c45b8869027a) (ReplayFast.packedGroup 6 0x46248389515105100f6006904b022253c441588432e06593c1288243231e466c93090f48073465420b800d2096055c0249083002a05ac023919700723ddc019844f01d25a1c40f882526de204c46a823f097e01342a1854b0a32189c8c78421233500de00a8037001a00f48cc91950a16005482581972106045c8cb403d801a412c8ca81570a16005401c8f770b5e464420b854311b64d6401e80448093065c00a4045832e420a01ec0870b5e4644b4491968073068c00a400f81da037c8c88fd10926003a00ac5b900723ddc8cb90af002a00348258153232a16fc01e96f721063adcb54850b0a3211448c78041ab76462201ec00d209642bc0a98fd1010a588a01cc5bf215e0054006904b00723adc01e40398b72465407e800d2096142c28c918f2b76107c8c48039082600f48578015001a412c0a980471cda5a7cb258855047e4dbc027854b067e452201ec19d21050056076919101d6039406f800f222a3ddc7e884c10079003e78480eb01ca037c88a8f771fa20104b19845d08ca0b02006c00f001a16e2007c00f1be6420a007c00d001e465c8cc9195002a403c0f89412806f068c7bb40158252553c41e80a7113e00da007d195001a466476c9083001e5784baf802d0242403c00a91972a9e20f444f9793006f111c2b84015801a16d2007ced9210600348cc81bf1fa242b4807810b232a0574044812b106621240bc8551232d0036024800d001e3ddc074805c801f003400a800f231d0056024816703865a84b578fd1005a038c022400f801e462402480612292016c0d19083201e46548cb8163282e0172007c049038601848a4805b001a068c841900f0216465400791152a9e20f447181670b5e464407188ab1fa2466c21290e0801f403c02a80651efa03bc7e8919109fa124cb72400da32a01240068f770346016c841900f021601848a48163001e463c025840d102a093c1259115051e436a007c05b2106042c02480f900c245240b181672d42003c02b8815047e094c926919a801b01848a4919502c6016c841804902ce070c02c918f0a56003cb578a21005a041c8079521232200342259189002a00dc40a405980c245248ca8163081a00cc0258059262a20e402d90830092070ca92900f2ebe142c034405980b6420c0438061229201240b3824f04a600dc88a919b00b205dc8c84069a32a103402580331b2e4522030c04903863c242968727230e070caec8e030b1a19fa02fc0e300bb16bc8c8405b9be6012202cc3b52311012602d804931ea461a024c05f231e016c85780492292057c8ca800f00c212740eb963d2efa544cbaf918923223ddc02e8059276d018602f918f232a003c857805b0092015c02e984d230d017e02d90ad232a1034857804b00b60124807805d16ce08e4841405da01e01748ca4037a292092c01b405da15e00d48a483a7222a05844599149048a092c87a90db03fe49b48c34037806e436a02dd0af0092142c8ca852b274a463a024c0ed01ca037c8c88f772c263f42007c417001e0116a90919080830234078804101a2035470b8493231e466402281a3037e403cb3a904a808b03c4046804101aa124c2dc404180821a942e6918f008a124c8cc85b9034606648079083232a10342899648808b1a942e6918f007a002c14e90db049203c4a89890100924622020c271007a002c0788f0905461254b2c8041231201148cd960304a217348c78049a32a07c485780eb02c2051a022c03d0016109c1308353295242bc0a780eb074e07ac8a4885302da05a43cf900f079a412a020c4231202580cb9d85e32cd900f60788f09051e0a1c14b90db2cb258cc93a82ad05e60b148cd89010b9a43d48c4918f03f65c04a8d956c806f4524122825321ea63f48cd40158096015cb1e918e801f1034209918f076e4622006c23d2a4900260078013007a00240068015006e05940bb80412bfe3ae2020c0370082367406181650092373407b80cd04c23a1c02280a48093039c2e385c3010a028c40f886110da012474398fd00da3a8a024c5c70b82017a020c1652bfd00de21385c70b8a17040248047006e016c020819f0736149c71780f71b1a021c04781111b8200cc400885d10565acc72b98fd00be394a020c05b0b8e170c2e08d9d1cbe04040b58041019a3a8c11f82611d0e084c42e8869011e089c71d82ad05623cec6e6405b80b63ae472f816b02ed016e0b6852702ee396a01bc049084e00dc02d8d9900ba367202dc42700b601dc1cd405b81ca054c2138eb90df23b840d58dcd02f63b7428c805a806f171c2e080eb00c200dc1248091008a084c430881f00d202960cf8e3a80d3109c0cf839b01ee01a2048c047084e171c2e28d9d033e05b41cd8d8901ee04446be80890ffe20a4b5996811b29018621380611ade36746c8839b0bc65a5c101802f09f6568c3c4996c80c3067c21380611c7638cc048839b0bc65a5c43580f7005e4d646df95a3088e5aaa048c4270b8e170c71d8e33073663f407b8e371b7e01b6121814480c3023c40d96368093109c70a8d85033e05b41cd85271c1205dc07b8e0b1c2636ec0228e0f31fa503470840458b8e1704124952b2c6d00560068015008a01240d28e0a809305940bb8049034a396a024c1650b8e17041278091034a0a2c05281630092018410988231bd5012621385c70b86)))) (q (q (ReplayFast.packedGroup 6 0x834a20839d317e5df43a898d709fe1d641e281390256030c5e580212d6e051c07c8d38828f27a4b6d4139a12a030c010856f1fe22cfa095d0d322ea44ca051ca6f284e06d201fc2a104ea0214ae780a30b72049439d837703060214ae782a104c2109c13a98710ca2580402c80a30b72049439d83712b4e49bc01f8f630b9a40ec1ce412584c21ebc3c240a3884e0984243402180422cb2042c0852aae028a042c05904ea61c403487fb010a028c3978377032e5382051c27530e2573c15095a7010a49bcbc2864d00b201a409287fb01460032092c2a12b9e569c13a987124de5e1402c80691e8a045e1c187fb0019021613a8a6f00b261c403487fb28da16e202cc27500b21c7c397872d06ee511c04240a3ac5e002a042c0592b4e04443e985b880b3569c088839105424bd4ac8827530e25804034947b2b9e1ebc08b8377025658440c58139028e01640cb9785010a020403c8215282a00c497284ed09f63d641e1840308e25e8c06e85eb1f520e947e0408584ea61c409595cf0542569c97a95912f0a1934a3d80692c02044408b8377028e065c02c839102721ebc01f802f25ca13ec0a78f4b1eb204947598085217a448c20a83a5074e44fa042c0331f2a43a4aef881f01460214bd1969f1f510496092841f0b6d053ea0a93fb237a01eca4e4147825606d40fb864325ea09d415095cf2b4e51ec034960130e2044408b83770fba04ac0da8f3b0b66129c1c881390316063cac881470102098410a97bf2566100c0a4c14f02923e740a2813d0ab645820a4c1492215053e58f8515029e3e7458e4147a5ea09d415095cf2b4e51ec034960130e2044408b83770fba04ac0da8f3b0b66129c1c881392b22121c01f8407005e4b940668405028d053e1c1910a8293624488e856f13fd051ebd181458c9a3e7409e8f7122f504f63988f452e460e1c67796d519ed04e66f987d08257569c69f41218c3e140208bc3910e4e1cec1b68203128e57c43ee92f50fde06c42d984ff0b9e1284a6d8fc48223617ca2d40c3b10a2dc2010cb1f0af62c8200bc7f90042005c2df40218042045c3fc84db09b21be425596e91c61005e08b802104c61fe4038816f284e005a04ec44f1e7900860108111022e00840b787f919721c14aab8225034a5142010c1170ef618d400287510ff23d4c29b85bf0b72136c26c84c92d320484187816d0736013c251925332aa0c4c1ec802900421b3c98582d903b65a72010d0ad205608fc36e80d528a206a40cf8f4b0042027409c80c322523f8482b8f83025643f209ccf89225e3fbc830910302570ac4a5e40c382c24d2a04ed0cf218e06ec81440219e96008404e80c31eaa06ec7b040c39e9602740958fa3018504ae81081bb2125030e7a5840f10f2028c061881f037622c4847862c813b3d7c8488fad211a3e8c1588878804340ac010809d1efe414cb9790888043103c010969e82431d4434f93b12c86013caab41178ff24e8c3cd95570c96045c0988224822f1fe43cd8649022e16fa08ec5c10e960c043534117890e192c77141118c92192c243410785ba3f5207cc6b70abd03de3b284e1288625343dc86590cbe5082079c58f0396282a078d5570a061404547821a81df0f944848da681d31fc498840e58fe2046206fc265307e121c05b842518b1036e5b7986516a1033630497390c05030e7c99020818305bcac940bf870a0f8205ec7a72fc502a63d38aae814b1eb4768409185ce366a00bc07b002d023e0998e7c811b1fbc95440498eae012201ec081007902263a28942810f00bc1fb406d8f561e2a035c1f12ff101a63d78e9e80cb1a2c2ac40638f5e10ca030c6dd07e1017e3d38e2680bb4b1c944405b8bda593202cc16d0c85015620e925e80930f5425e9876808f2c6c1c08b70808b05dc3cd4041a2ae46ac3be91b2807b1d5c1ea96910bd100ee2628e208073163492240158dba1732007c7290e6614d2006c00d2096005480781510212465401c803b215e003cbf985252c3900ee01c80db232a0034825803b2fe614648c780411fa20744b50803c8083003401d97f300be00e201ec015036500e601c803b801a412c00a963f201d00e68ca800d20960054807810902a2011c28597f30a32463c0958839007259749108041232100e6006904b002a403c0848151025620f4471883911a6465428c918f2fe6142c784806b0a961dec01c90af007a4524c33824f048a108488a90f5092e06dc80182bd007500f6035823f02de00f48cd82510c4e445407f94670b5e46248c89901232d00f60b7800d20960054807810902a2149c210919126da071c7e88f770182465a01cc00d20960054b3d900e806f102c45d4015802a0114006904b0222012401b803d231100de01c9191006e003482591951bce593cbf995bb231d00f600a81a31eee021c8cb8049001a412c08880392322015440d8849007901562288039232200dc00a800d209659bcb5580631fa204e48ca97f32c9e0714bbe918e80932104425800d2096044401c9191002a068c7bb8087232e00f60bc85510b5e466201cc0370092420c01c80db002a03fc00580f31fa203e47bb8033232a105c01e847100f611dc8c783fd005e01e402a8f752d660ab411a90f480ab005401c80f91eee00dc024908301b603fc00580f31fa200cc8ca8417007a11c423b918f2866) (q (ReplayFast.packedGroup 6 0x4260108af300421fc458a874500421fac0848b191612131c15f810c821300843f58b19230665441808953110a23d4190973716210416349861b078a04da07dc1812f79036646e803881af1a74a808b2681a3610c64340cbb08631ea04ed84318d901ee0d7807b0359024e506844f224a209203dc1a901261402034cbc31a8a60b4643406588620f942bc88eb2bcd010e34a804280b32eec5ea99210e8a0d0c3af80258c26571a010c02103060342010c7ef2f46016401285b100420194a3494dd1be6047c3bb971506f1019601287ef069a016401085b10b66480403292651e7501960cb927f030e066caf782f700ca14cc0478f9d165d01962fc850080b307c4012c02500ca034402c80210fe2067c034811122120f4c36b97af0b6d01660108025027a03440c18069030e062c010806524fe016401287f10fd61fbcaa092c1296e0e14bcd87270e5e0c240da828f2ad25eec59a97af0a0e3e72034c065070a4bd2032c0212402016403482ad0b1a16442d6802500f6428c7d4909f2142105c06581cd204602740329000813b067404e8f5a819700942c6859525c604c40b8407b8b1a1654012807b01964b8c0b840cb826201ee03482ad0b1a01640128021039a3acc03d819d033e3afc4f18fc280f70084034838525ee4ffa034c58d0b5a016401280210fe20344034807b039a3acc06b80cb2a8204f206bd50501ae06740cf81eb2a8e3afc4299359141a454206bc0d701f6588206bc10503424422065c1cd009a08fc06592f7296d032e7599505033a067caf79547216a442475f91b9082e00cc7ca969e80f75324884807b033e05c203dc58d0b2a4b8a034c0250042426a032c10926e6146430a909c80b3009401080cb00ca16b42ca85910b1a04b449093fb01b2035c93b8eb3005201ecb2295851e2210e402c806880cb032c010814902b616dc03293d10dae61820adc0210292032c3f887eb05ca0784b198cb301960524010927f0eee4b7434183790e7616dc2e5853082930094065802103065bac09e40cb81964bd4a4b814901a1023e047915d207a144c81b4149833e555a0a2c14525824f8c32a4145884e16da065c02501a216440658021027b0e1488440d180424802034d06d2046427486197ab2141016653e8f64804b1fbc1a6402180420e441c787d707a60e140ae402180b20e441c787d30faa1f5c3f887ab0b6607e403494db2c72609c0688679005200942509469071e0e14010851d2a821cac20040698b6601643e987d70fe21fac3f783d3028a07e41c8838f05b658441c2940528d255c428e80850e4e0bdcaa0872b05fa099412e84032ad20d347ce8149027a068c8bd8069201505161c887ef2f4501663f7836906da058c1a68df3071e3cec0fc81990b660dbc0c583910fa61f543eb87f10fd65e8c02c83d32a82524c39582fd04ca09740ad91712f72082c25392972566100c0a2416386d20e441c783d302c5059e3a187613259058e3eb815d8b6e12b40adc7ef069a1fc43f597a302b60e0c5b68b6915de2c14bcf8b2b0d76521c34b86e516c62634493415ba28245140ad8155a82605520add0330072145c5728b472e462d0a049c0932f010556053845280c31e44bfd401b80c230d40ad81631836018461a801b0a6e30da00dc15518762bf43a0875b02ee006c1c68beb06fe61b200dc17702aa30ec0ae8c2715fa058c60d8061186a163c0f8801b181a4afc0b3417782aa30ec3ad8b7d02ee055461d8afd266a2fac1bf8da282ef0574613874102aa30ec3ad8b7d30aa257c40390ef17fa0f4c1cb415595fa058c60d8061186a1b2c3bb85a70fda1f940aa8c3682c7018461a972d18722bf40b185951876164c60686c30b12309c4a88bfd07a63ac45f5416382ba309c57e8061186a058c61d8bed0b4660ec6e38c37181a1c7c5fe857927aa1fa461c416380c230d40ad857b15fa07c40308c3502c630dc9ea8167a5f62ff20b1c7f90b710576c758afc818f1fc4046c5870811018657e80c718764c9c1c58c37018e30ec2d18c0d187239840468c2700c2054461985bb183660845be9825101a2faa046c1f1018e30ec992808d00c230da063c0c712be201ca9e838b1871031e57e86b71bbe5f94968929b186e15dc61987651836166c613981b181a050c06384cb045d056eb968c3882ab018461a839117d627b44f78601265e306a030c39307221d043d8869500c205545be8beb13de27b460686bb06820b9c1bf809111462494bea8f4d109e0d247a0963082ab0e4c1c88741067a1d847e68155021a2f1c27195ac82ab0cf43a08091240505462ca927e829f512405b959a828f0e0c00641398afa560209bd589283904aebd1834d22f104963b8939682431a249a841018b06282ca0980a681f319ccb7f40a385aa5c2416b408584ea01641bb802103464bda034d1691f9640fc75a916080b30664010403b830606c2010c03b004205bc01fca6f0695008601085b6807700842db827530e200ec04282a12c02569cae7926f007e09840928121032e04da01fd5832fea38c40cb8376807716d4010c085007e008401d85b30f3500ee15095cf04ea5804c388021020229bc4a3816f06ee01340cb803a804300fc04287af01465fd45e982a12b9e49bc04295a7007e09d405197f506ee51ecac198710aca0a84ae780692c0201641b88183095a) (ReplayFast.packedGroup 6 0xa661c58cfe852f0e2c5ec42958716341a146c38b1ad50a2e1c58c9e85130e2c676428787163522142c38b1a810a0e1c58d5c84c30e2c655425d87162e8a12dc38b1655094e1c58cbe84970e2c60242458716317a120c38b199508fe1c58a48847b0e2c69b423987162d6a117c38b179908a61c58cf2844f0e2c662421b8716346210ac38b1921084e1c58d4a81cf039c9b1403f807e1e342759049033e06a40b6839f0ad6500cacd42119272018c1848442841f0c2c01840478716011a08dc38b021a2bc456e8acd15dd00fe12387ad0f0e1e3482484eb02da00fcb4186792806046a01fc78d209205b40ce803e806f146401b420b8832106cba74203801216349979309279e512c3398681329617e40fc85b50a0211b493342018eee00242c6991283ff00144f986110c262a920fdd37d1f5d075e00495b083a30e2cbc84037806e22f437841cda7a2536c2df41c795f215fc2bd8afb24662bda0e0c6c30abd06ee1c5834d22ae442c88e9761066e06dcbcc81bb040e16ec5f841bb8d2a5cd20dbc33728a906ce367838905ea1bfa0d5c74930d906261c58b70830f0e2c5f08c4f1b4e35920bec337003505ee337835a82f3166c58f417796724f645b0407ba69a01ea0b1c98d118d05763d191f728ea205a0a6c75d0299052e0a58b1a82b7084430d862082a31324795843b27190206040807909b903060b790130181053630986248297044c58341498dca057c4278f40828b1d942bf8022827b0cf477740c9ac6a081a057c181019202ba09bc3432e3d04b699f87ca82472d4c3768b70823f00243fd4111a01a2d42065c38b16da1d240658b6f070665444a691f72e622c0a065c0cb02130e2c5b640cb819616342c88b39168a04245a8874914362ca41e98b17201a2c0a065c0cb0b7207a41c58b6d2a7e2c0a084c0cb0b0e512c5b0835f0b32158c27b8189168a2ce420285b907ca47248e895e10a2e416203ec89d2bcd00b623189b28057052c0a6807d005a00ac11a80cc820b1cb49f040f380a263fc09780e18eae00c402883d109fd0366c438d6a813b038406c85832b9216cc2cb84f7013a166c0aa40d98b0603642db85831be605f2070c0d90b0602240be40d98b2e160c505409d8b0613c4c5385332d8a16da044cdf30b7101a62c7978c80b31b0c6ee403981c221fa010c3030e8a24d2004c7ef0fd61fc40448009070e00845808b69004b1d8419e83050e820dfc8c595bd09c6222c451893f065a0ccc1958e7f07520eacb998133048603ac01c8a770e3900861c382e50042000c6088059004a307a02cc5a1185610c41bf874130422e0413586c70686587c38c812900361d5ca37402593ee27e40108601070d0086623837d0b4235041728cff0b2a0e1c0108d270af200945ec83933046054438f8d5d319a467a012c33d060a4e2494583f48043608401c8bd902664e246db94b880070dfc3a08305067a1d848c595bd09c6222c451893f065a0eac1d4973301d6094420d800280131fbc3f587f1004202240658009004a0df43a2834306062c1434a965112aa254c481888520120c7410681290a020f14ac3801b0eae55a406c860d062e1d7c57c40258fd6022406587ef0fe200840048c3f02460092021d75f29ba4b8cafe8452804b1d143b0833d135a26bc5a98025168e00e406c94130eae14040828b5a804b1d141be8761067a138429e40098b2a0b940f885a10b6e0d342568025001230fcc16833d06fa1d140218baf0d7201644c68897124e4a1c33086e10c1a186cbdf987f179901665d786b900b22f54a8b994a80870e4cc109823123e5d22004c34d05ca1654004910b305a2e141c9982130460544611871f2aae6334856808e80130dfc34a965112aa253448c982b00d2010c33386b5001101a634a837f2ca2254c442860d0c36006cad2820d26fd00961a682e50b2a62440128c0b185e1ae41be8bd1013900961728761187e33b403486b90e8a0e4cc10815122a6453c6878d3b0a260092065c0890fe21fac3f780cb02120b942ca869506fe07c42d087490b6e0d34ca884ad01e625546098c2d12321ae440686e517060b841c9982119d615e461041098fde1fac3f8808901961d2458180f386060dfcca8894d245e25644548953110a0cdca3c9227063a0ea408582eb24d5032e0658b6c81a365ac28040cb8b2a0b9468185a11a8a442c1a6972517ba0e4cc1097c322a50026172859501960e4cc1181510626555c60783c5025215740f880090b6d032e9178b773016157204ecc290da21dd4465992b16f5022601087f10fd61fbc084809d070e327c2d08c830e821e845f78761067a0e0c18080cb12a6221444688f501120c74a4a9733041a1834ad28c8d2bba20dc288963e81971d049c790ef191a02c462d409d85ca165404e8bf317e22f940f887410d7216dc25683831e9a010c1738613021a32c4103409d82220cf4172859503e216842db834d013a608408682e7290e0344103815101e604b4837409d869a16540f885b70b420cf4172811f02a20e4c08682e70196034404e8579221a04b6081872a823f07c419e8595040e521c309810d0db20e4cc118271028a555c853954519e2451c88790ad033e487a088c1111945042601087ef02122c5a088c3870e920cdca9e84c70706254c4ac810d110a22a415f82712a060ea462e820d3009))) (q (ReplayFast.packedGroup 6 0x26fc03b95ff04ce0e6c1ac86310a0a07dc23785bf321a0342261c7270f2e1e4c03b998b2bfe0e6c0fb81ae840700240a8c20327ad02160048cfd0fb602142dc414d85ee0de41bb810906a21d1418087a509c25e3a042ccfd07221ddca6e87db001202143b7834d2f4641048be851722e50216042838f19f902163bb808509860e9a042c777001213cc3ed839102a21eac3ec8775010a1a94822925d0c9e05342838fb721fe441c23d8b2e8a0f2d041118af8829b08ec92198bc810b1ddc3b7877509e60e440428525029a0efcc218c1e829b2d0c19e94872e460ac2042c7770ede1dd400484f30fb60e9c5bc8bb517722edc3a0833d0d2a0534bec85b905c224fc042880706f659420a8c7ab0eb21ddc3b78775001213cc3ed83910fb2185c58f81510a0e0e9c5da8bb9176e184c30245078f561ddc3ba800909e61f643ed83910ede0544283852586d6308426383868a0f1eac3bb8775001213cc3ec87db0722054426183bf0562521c14f44c38706130a0a8c6a5202a47ac0a844f380121dbc3bb834d2ec2455a266c0092739130e397838528b61f4c00643258d46162c19284c2848b10b42b797c91b5905e63ad895312c25114b2840c997c6141c6308245099a1adc0648c570d321d1c2e0817908e21d9c3d08525040e183c279850b013a31542968e070a5e175447e91f7102e153c987452f8a0e31840bc84710192315c2668525040e183c279850b2cae53aa296d4591dd62554b2b972a8a4b14940bc44cd8192315c0bc850718c2133462e988b29ca081c292d3d909e72c7c0648c570a0e318412281790ece1e849198c5509c215ec4898d8712c103262838c61048a032462e874907065c8462d8dd7041a540c440888523ee254c27940c98a0e318412287410ece032462d86950d6e362a064c2450e8205e42838c610d9a13245fc82e12d4a47cc30680c889e71ed432c92d882f314b462b8525040e31442838c6102f24c8c4b088f50a5e1d5c62e84f331ee0834c6244f3848a1d044428e0709e60ce426f98c7063d14be62881790a4a081c2838c612646257c4038245002e54f462d452d8a0e318462886c30ece05e412286990e8e141c630852787061c1a0bcc50702f23182292cc510a4a09143a4852718b6141c63086c30ece14b458f857f25621c1c4b086910d32315c31787572bea23fca198d6918b914b612287490a0e31843618767013a14dc62a8c5d0afa630c38389610d221a6464b8c568a4f141c63086c30ece091434a870702f315f42bf8b0902f23152292c38304891456364869f0eae61dc11695912f4a62da289c58f31a1141e1908b08899b005c62d441183e216e2190c009247d09be9d183591de100fe3cc803f0f25042e085826f1a860c845e2949916a90c8614384c7186109be143810b07a6330434e83830e921ed44a98959110a22a46188159866e540c1d4820d05c21332085d6bb1862144c69e828719120c0c19086610e920e0c28394311a8654f44ac88a912a62234442826f04d6199c54e83372a06140ca9f83a9041a042c0ac82eb05d264f469c84110c3a0cac194876d10991046ab2946508226492289c28719120c0c19086610e920e0c28394311a8654f44ac88a912a622344428955121609bc1358667082e30c419b95030a0654fca42876b07520cb40ac832b05d6213428d861d0be1141e28383371861141e14383830e920c8433087b512a622146448a3711460c0ca1886dd04d60ea41d590091f720c72190cc8906060a1c1c18749157a225c99589590f6a4e3c34e8d3919822214190450386025fba0c3c2ab030e0a5216ac6e722320b5227ed4670b9e17e431996f489f71d442c790cd1ca2519c32385ce829f1ae448189190bae1b84bea820d095a0b840a741f58b1e07d429d44f585160c1414e44f38f4252221c5c38b12d103661c580d882470e2c09140c38716030a278c38b2765045e1c5811689bb0e2c32944d787163da2268c38b0c7913161c5901889770e2cc2444a787166562251c38b32a512861c59896893b0e2cc70449b8716415224ac38b3229124e1c5989c89230e2c66b448f8716535a246c38b2d1d122e1c591fe890b0e2cbbc4477871648aa236c38b230511961c595e888c70e2c81644618716591a22ec38b2ab511561c5987288a70e2cc5d445187163c8a225c38b2f3d10ee1c5910a88730e2c9e4443387164eaa210c38b275110761c593b4882f0e2c9d7441587164cf2207c38b135d102e1c589ac88130e2c533411f8716047a200c38b14c50fde1c58ad887eb0e2c4ea43f1871635621f6c38b15a90fae1c589d687d30e2c50243e18716280a1ecc38b14950f361c58c4087970e2c5f943c3871630ba1dfc38b18450eee1c58bc287730e2c5ea43b587162d1a1d3c38b17750e8e1c58c6c873b0e2c670439387162cea1bcc38b15dd0dde1c58b0486e30e2c6aa436f8716334a1b6c38b1a050dae1c58d2a86d30e2c651435b871631ea1a9c38b1a890d461c58b5286930e2c643433f8716343a199c38b1a750c9e1c58b84862f0e2c60a43158716313a185c38b16310bde1c58b6285eb0e2c6b042e58716312a16ec38b17b90b261c58d6c858f0e2c67c42c587162da2160c38b175d0af61c58be085630e2c69042ab871634ba154c38b194d0a861c58d64853f0e2c693429d8716311a14dc38b1aa1) (q (ReplayFast.packedGroup 6 0xd8e3a490cd013a0f145aa96db255e43ba0e3c6dd009e1ae40c485e712c624640e3825b27d65f1c11c41c78dba013c0c485e712c6246446488c10d7210ac7d291c5242a08e43ab82e7031f1a1c35591ca808f01b435c8047031e071c1b186ad0ea50d8e34a83630ece2be21b1c7490a4d071e2bb944d1c69063e0c783d3008d063e58d8b49008e01b40c78b550e924034583418f8d2a55fc4aa890b09d64fd490c8b5d02e65ed41b18b6524ae2bc2023c06d0d721b740c781c72f2a2cb43a48a1b16aa0b6c02383d72aca0f14306839287af01b43a48a1b16aa10ac34a86b91636011cabf830312aa253446088c9123248bc2ed86e507ae15dc4db817328610f5e240913706b90f4634a87bb1d750e4eafa8b5d0c365bc402741c7831e01b435692b0831f01b45a48b1f257e2cfc0c78577039a0b6c586418f80da2c7c95f8b3f136e05cc0c781c7112a2c320e3c9b7031e2c3456681c684a30c0c1a193fd0756599418e406d87262bdc1288b0b00da2b3459e406d95ee094458583930012009cc8b9259165e01b48eb8b310e924032128caf704a22cdc1c984c72a7a2b8c4a6810323ee5cc459e42518726094458e83d100121b2c072983f05c210740f48b33070621c41d643d184a22c74269801716722cf43ad83d130aa2b8c9d08251163a134c59e83d107260e0c30683d718b214040d185b719b62bda1ebc393078a0f5ca328b3287a3094458e83d112be201c1c9938f01622cca1e8c3830725094600b8b39088e141c597932f02022cf459883930e8243bc4ac88a912a623d44c9899107062bdcb99949510f60f4412893708a0f0e4c34e801716721d044c8850700122cf41c187b512a625344ac888d11ea47dc4548af7060f1d7cc2a83830e824b44b999495067a244c43d83d11cfe106c128851701d60c1a283c507011a2cf400b8b3907261a743a083830f6a25348fb8af712260f442bb81e90b71141e2858393002e2ce43a08b3127a615dcb61930d010a01b2279cafb2e622d3a266d2d1169912ae1d584ab1146042451b8b1689571d6cb4991f906f1125e09485028827106c209946488df25644b3920888731644a07441da41e0f5c1478c5887f752ecb1f850287a30e0cb5c418b810a4d7201ec6ab2c224fb410c803d07a2121c018818b2f79085e3558275061257bc10b8a810bba605a1bfc2fb26910daec5684a486bf068c3f342fd92461c24c3c42d58b2616da074c0090d96134c07480df023109de36989a484ab0e54013423b8ed20fea11bc60d3245073651b895f070253cc994920883771b7408f80d10871041e0b58d2d020e31e41b58acd1841066e2c884c90b690616004835e82d700240838c7906d60dfc0b585772896347c5a2955517723084bb0980e82d72d142ca834d2ec245f2083c1071a5a0dac0b58bb90d8a3084b038bf90abe0b849798b1e82d752645a24107804e0e445a24103871e009a07ec3d3163d034ec768206819718bc28a406d96720e4c57b8b2f23162c2a027c0cb070d00de824943d0846013a013c027001264743d593c10012009c3ef8cfd0db25d14c8e8037004b0e1c58082c5004a2c5201bc0090b3a009c3ef871f27ba133499898cd323a1eac2228cfd0b0e10743ac86d92e8a032c0368185006e2c3c1a88b4d16622bec3a085c331a60c14a9b406d876a010657c8003161900de01386d92e8a0024c8e80cb0fbe4cc467e8037040e0bdc0018afe806f002401387df27ba1334c8e84e10db25d140658cfd0b0e107401b83ef15ed00de01386d92e8a0024c8e80cb0c261f7c9ee859d2aae1cb438f84ff099a4cc4c6685770f5610c41f2803723a605ac727864d05aa446437385df01a500de00480cb0b7e12b47244027801248fc01393410e3e002497585872662167426687ab008200dc22298cd234646bc85d904f02a603f493b924321f60744036856f09a646a4083827681fb00dc00490bb004e4d0438f87ab25d616743658445209e054c8d784cd266263348d185870082002c07280eb03d6215c03690fb04aa08ec86f8df7236501b60e8856f15ea2b841118b24806f009c9a0871f001201b497585af099a536c998859d319a3f548d191a9209e00dc8d54041967e2d3459898cd1e05009e020802708de2d3a020c02b004e0024998859d099a0b145758b5f166e2d0c58a86c7008101c65a7856f164d01061c0874906061972013c009247e00ac004819b004e07e4aa082fd2aba01c41328040804f066c01380090b7216fc07e81ad0206550425581032aba143c020c0410195066e004800b004e0d7c00493310b3a0b9c225810d15ca2ba457386950ed215a2013c009004e00ac0cd849681fb002407e85bf0056069c24b40fd899a16bc07e965f004e06ec0d4850083770024a678496804f0024998859d0b7e13342dc8595039a161c0158027175612b40b984f3037601e40818237224106ee004859d0b72161c2ca84cd00564cc45d585bf095a05cc27980090b3a4cc426682e7001655740dd44f395ca2ba4573806515c5125e236800c88df00242c387e10fc61cb49fc426780123bc4aff93a2805700ac0b3c00901a30e140a3402b8406002479b8085258e0de416282e726ba0e4c1da837731da0bdc368944b00560cdc068834d0212002c0b391732a8208e4a1f8497252d034600486d126ba1eac9d187511de2) (ReplayFast.packedGroup 6 0xe0c3c187810826183438082e126420ec49b480b729990226036854d0706010478f8017011259443af93d5129a47dcc618b2d07a6052a044c0410a9a3c7c5b78765257e1b0c594870718ea1d1c5ac40418d96005c99780090112059c01b8741070659444a9895911ea22a4020857927aa029406486a309a6604457940a5802e002401b8089265e059c020857927aa009c0018395001262ac57a4089802e002401b932f02d615e40b38b1709c20e0c58192370e8e2d6463a8b290ade51f4a5f40858012030201cc741006e0e0c0048b550eb600e403686c328761a7434c8b21068e2d2a01cc6cd00721a749648b20807300dc0048b550e820e0c3da894d23ee00e459f93d9099900e601b800916aa0e0c3a087b5129a47dc4ac88a912a623d444680c6806f02240428037014a00e4036923301a2062c5aa869d0e820e0c3da8959115225348fb895311ea223459f80c793360c1c57d4039814a021401b80890072031c068cb0f00062bea063c0d1006d03061c2800c80731a7406086c30072486c2c2824680731b0c34e80390d861d6c34e874131d22c32060c2db018e052a01cc57f007102962a4806d265e0214223810116aa1b0c01b80a5014e16e40d28146814b021401b869d011215dc01cc38323a900de042844701120d4491981010d4a029436483b5003a062403692b112c623244af86c3085613c43d687a3088e176401b82390b821a6c1a782690d1e1104b3683fd00721bf438180f5278e1584813835f0b7d00e600e81890d861e8c2e092b112be10ac34d834f12c223d44b188c90816103c256847d09020f7406087430eb61b7430686f92b021dfc005824f0a7e0abc01c40c186265ac201bc01d03121b0cadc987d0c5e12b426d847d07b65ac4c5c871f04ae599c1bb9591006e0b0cc6440a5876a00740c4806d2562258c48588c912be1b0c21584f10f5a1e8c17b85c303e6626c1f28611251a18342568483047263cc889869f0d1e1d5cc6686cf239a0de42269764810b0224042825b06a21a8c26984372b9260743d680a5076a01b406093f50471030600e81892562258c485993105ee1b24ae18118810b02240428b21307e134c73b80c12bc604641328425090d030626986a8810b030404286a303f6134c21b981d08ce0f141c1800d0526134c382860d28ca4bfc5ae408581822cb4b7d808515ea000c06440c181820e0c006875b0e820e14c3680c88183134c35180b7303902260848b5101822ca435181fb09a610dcae480a516de0224c88895f100e4e3c97f8b5881832d440638089001a2dbc084869d0f5a5f4403680c1162e367c57683992781030636181092fb6041cc8596bc81130e0c084405d89e20274091401d804e0074044802b0729010e3b68818803b040c185804300da080c1da800900ba00740468350803b0ddc084833d01120b143b6801d04b612bc21583050f4e1b6427085791c920bdc3ba8e29069a1d14776881880bb002400e80890ede09ba021c20306160ddc1da876d011236c40eb923302120bdc23283510b86138402f401d801210e4013800902061b6498483b500da03a41a8857906160ddc00e84e1060a1e9c0448447055a1eac23680b70d62010c9cb83e7000e099c3a8807733160e6c060805d0359010e1bb83370eda04241a6812b0e8a3bb42ba95db2b561514479893d0e4500761da871f0eea1f6cc668043003903a600481052b51022600b8089001203a4185983f0b7e096c0b180ee8113009c084800901d20c2c1bb833d01120e3c99783b5010a64d40a6935d0b5e0474a19850126f2065ca02411d801203a41858377010a4cbc1da81090ebe02241a884e10f4a1b2c30495b9043a047411c40ef81120d44004808526ba01b42188027071e0de436399350aee0ddc99783b5095a134c07782f7306e5a6cb93862f044a00bcb058c9882c702241a8800901d20c2c042935d00da10c4013838f06f21b1cc9a857702120ddc19e932f07b6066c0c284ad02c611f20cdc14d076906160448351001203a4185808526ba01b42188027071e0de436399350aee0ddc99783b502121d7c27087a52b7208e42e0869b0e860c046c3811d2b6a231cc2240e98012066c1ab80e90012009c1ca81c704b1022699783b500125bec2c3818509ee1dd40448563080a0bdc03683e520b2474428b91c884b31b2c3d590152c060bccbb1973b04e24e6c213966d05b2326486041c7a65e1b2c3d582550eae111480a9603069a12f4098896c809f080c12c873f0ea21d5c027811f0c0e05b40e3845107061ed44aa894d123247dc12f8b2d242a2d7212fc04f0eb64a4cc6189fc84b3080c04e825902db0b141c1816c84b311c4a378129013a080c0e3825907061d24a9e8953129a22148fb850309e64afc57a425984065e541b18b2c838f11c412d812302aa12bc0e3415582aa01b4101825b024612bc03c416d858a2d3c038893b16d505562c581551e6501e603c806d0b163ccc0b685b707ae47720b6c4c102a901e62748e31072611c420e8751219a13942fc852b09d238c40b687510ee60d2c03c826304b2097c28f86730d06590cc97884489cb13a4718877326be4a9220ec7730ea21e6430690cd08e2027420e88dd254a0f4c344441d8d7211b4ab286b903120d4418583033036293c4af89192416139437043d79d3616c41c9d4131e65))))) (q (q (q (ReplayFast.packedGroup 6 0x4a43a48502806704044a688e512a611c4046854d005e34a401984e1277e03642e0874701790406046802f271e116406c40dd805e2c540018b0081b333440588d52817b02f4624408d81b20e1c08780dd005e023468581012316320a080c08d151a043c685802f01b20e1c3a080dd070604044a9894d12b2223447a91f711520c1c0158d42811b0b6cc7580d9031a002404640d9821e036408c8b4281b3046406e876d005e0e0c08280d906ae0a04919811d16d6244cc59895f100e4e3c5ab80b10abe2c9a08ec7510ede084206cc11d0ede0364082411d8232043c0178b4316d63ac458a4119b1d604160178383169e04146418dbd1a8604146418b4f021e342c06e802f0e9204044a9894d111a47dc6b392b725b60874674843f177d04165a783210209043e04e8b4f013a04646a180dd005e0e0c0878bbf25b6257c40387490201043ea4c810e82336094087c203013a320c04e81059a860374081cacd005d00fea2687730ea21e7401f40dd81ba30aa080c02f271e1ed4699869d016232ea06ed8eb1601036600485871a9d01768fb8913160100ce67497731a0100be01982c50b1e0374004828d023e036402e828503e20a742db8913095a258c464802f05321b0c21880e7a50a11f2017c1f10066037408f858f01ce16dc3b997890bf6132c039802f068a04c427d40e781ba002414680d9052e52944af920b01ce594c14540e781ba002406c828d052e52944b0888d0066047c3b9829d0ece0b142c783850306515c28e40dd80ba0a14019829d01ba0544146876701ce040414c98c312c22234a5d813303ea0b12080c0e7006603742c581f91c3d039e01985b90b1e0b1206ec033058a163c1c3829d01b20cf41a6917c81b30174142803301b20a642be82030519036601982c507f200cc08f877301b20a342bb829d06020cdc9ec84951e2604cc97240d9806600249e7405d813a00ce14e8033058a0174c12828c80bb0a7c02e82850af600cc162876d03e2060c06c82ad00d60e34bb3829905fe1cbc36192b108620cdc4b18961119222346b3832d043a04cc0ee80b909060f6c1f2828308aa182206cc297053e0174142857b0eda1b143e3896100660b140c181f109c21e8c1c295712c22501417f88370536024e07d80e080bb0b6c019c033053e0b14146809301b20e1c14584f500b9024e2bd857f050a126414c405d92260df43b6920d052e0cdc16287a712c2257c4b3888d241622a46b394bb2996087409a817331960a1427088370536438c1418221148a0ea4075805785da21f40f54033858a188c14c828b053e1654004955528960a5c40582828017040c7bd810106f6243485d816f0706002c01380332362015c049805d01d1024e537843480af0e0c1bd890d2176040c7bd85b5006716bc8d780932351002e00581031ef604041bd890d217646ac0b781ef006646c402b81bf0372413c843851702ae37ac5448ea480af3f5406e868708f211ec89091a92346107c92940339ef600cc8d5816f001606f40e281c3210e015c7ea9071209e1a1c0ab82e32242039c203925282070dec48690bb0346066497b837303e211b2080c13b22ad03fe004818a806307c42c781e3315e00c499b8e8c81eb0aac07a83a7077e060c1ba819104f65d9c1c6837b05fe0cdc1df80fd12264b642bb86c303ce033c1ce40fd92c2259c44688a91d020ea410e82e1261503d615583bf0ece0ab4c2a8961111a03d46c782b081eb060c3649405070a609416f925d0e5e0c247a3973d046903ce1d383bf020e0a7c0798183290e0ac407a839d2c2250142fd872f0612021c01840f581e60a7c1d383bf01ea0aac96d896312324fcc07e40f5b04a03ce1c5829e81e30df406440e9803a062206dcb6f01a207c41e398eb1a8e0b2408384e1189a128491b40d1818e047c36e80d101b60ab462682c90706329425087b509c6254c4a688a3110a48bc07440ef815a03ca074c2c907063294626977b244e51e4a818fbb0a05036e08f80d10592031c652973517bd0346164869d0d32335463a8d56818f0b241c1834d2ef60f4c16d838519aa042c060c56f228502962df801703d2029406081f703f20e0c00681a7034a031c9828b290a020f1406886cb0d9e2cb4c608ae081a3005c5948383006e034402084c90e0a14a430694651645034634886990dfe12f459140c78d025b1cc5e811909b212f497440c1828e0dec0d28017006e15bca5f89551182478406085770b6a12b4a2f96da818315bc21694bf129a239480e810f12aa23042e893bf106902960f48017006e0b841c180c1014a15bca5f921312b103061c1800d09a603fc0fb81a7260a31643739112814b0e0c0068017165206941c182e103d207dc052895911520d0c1d840a587064e3c17c8b2307aa1402044c53716de0e0c04e8b5101121d2405285b70aee162c03692bf0d862ca463a8b590d3257ac38340a58a6e2dbc04e81e9014a11c40bb87630d7a0304192855f165103063a4838330da2c5a052c38316de036c5228b028113134c2648b29257e01b2020c089070601b4020965112a625344ac91f7115202942be85e6814b23d44428383169202940608b5d0d3e1d5c47f8b0681831decbbf84e90e820e0cb6a8b650d9257ac3c0860d01e204a42818b06814b1decbbf84d318ea2d74b6a8b650d9257ac35198a90e82) (q (ReplayFast.packedGroup 6 0x920d9c1b3004907fe36e81fe805b1b7401640818dba0202157c6dd2f09005e00b8024853f18d401241178dba045a03fc07f00490126024802481bf037c01240bf817e009214ec6dd06b10a6e2ff80248533497401242979ea60092146c53700490a2e36e990e850b0b7c01242838dba129a140c6dd094509eebb1802484ef61c4012426f8dba5b32133c6dd09150996b58802484c7344c012425f897a009212cd6c70049095e835802484ab0be4012424f8dba5e9a123c6dd134508d61ef802484572a4c01242259c7a0092108d6670049083e1f9802483f70e2401241f59ad200920f7d9190049079eb01802483af4fbc01241c7862200920e2d32f0049070e9a98024837f5e9401241bdb1be00920dcd8b5004906de9818024834f1b7422541a5ae7600920d1c2250049066eb9f8024833359f401241979e7e00920c9d387004906469968024831b1b7432a418b8c5e00920c4c63f0049047e36e811e830b18e4012417b8c6e00920bcc7f9004905de37b802482df1bd4012416d8dde00920b5c6cf0049059e364802482c71a94012415d8c9200920a8c2fb0049053617980248297134c01241478dba193209dc4c9004904ae26d8024823b1364012411986425e8a06ac11900d30474034818303e20e0c0db834d04ea02fc1c280fb06fe426483a80d51f8239940b09140823b4cd4193811905ba0cf41c882bd00d2060c16f9405070a0b04229872705fe1cbc0c992d90e8a3c4c1dd8961026615f444695811ace183410e8f3f077219142f783a68233005c0344093a0ea450c2c78551228901a61c281832ae2009408e86b70f46091c08c832707765cc4180833712c23c4ca029611026601a41fc83a709c2637411781f1012501a639d811d004a0c9cb988961048e0eec0f887a3023e03ec0878069074e1384c6e98a3045d04661e983830d2a1adcbf08b7b16ea1d244a892bf01ee04645bc411d8056009415e8b870706060c3a4950d2a7e0e144a981e9110a5b84281411996ee4f645bf410f8612083a082c3830875040e1be97ac82030e0c6c140ff87063d3207bc38325a5039e1c1817881cb03fc12a40dd8e3605ea032c6bf00c9036600492a8817f1a9405f40d788ee03a2046c38308c101fe36580e4809301fc024405b8eca358a021c3832ca100ce35b92d112c6246443a82b70cc20ad405c82ad0dba60d402d403186fa13ba017c751061d009e34b9216804b02340178027004a010c01880331822164c0f8806b17021b1406b8c1f12a24b2c60040d7806600c40128043004e30440358b810d8a07c401793d92ee230f460087630abd00ce0188033189100c6018803301b234a43b6808d09c2009402180271a0201ac5ed80d7005e33442b7859303e21e842dc811f0e920c04bf38f311abe09dc6a940d9805e00cc0188025004e340406b8383011a33442b7869d0b26029c09498b081af009401380330062340405ec593259900c602180bd07a600940218183004e1d9c046854d005e32a434e856f01ae2eb41c681912ece651c27c87270e5e1d240188ce92921035e017808d0ade1a7496d838329bd02f6012804300d600bc1c18767011a1d24180805d017a2584442888d07f502f694d9855150a4f645db405d87061e84270857b256e05744b0894d15a1010e0198025004e00bc021805d194231a49ec82070d7a1d8c0f8977100e3157c064405d8086017408f8e9b025201c4013802f0706040c60893d90e920c0c1158c3c80e300cc0178c49020a0404181833712a61d24a6a405d80860fe40124043805e009401981f1004e02340218ca118d231dc2c9857b070616dc07b84c10ade0322021c033005e02340218d290e9240346244043804a07c40218593005e16dc260808d00ba2c7c2b78aa9183d01760178383011a15ec07b856f021d010e0198027005e34047588cdc80670c84012c02700da00cc07f8db1004900ce021802f0e9200ca021c02700da035c017403396d6009c036803316864f645af87630d7a362c0174033805e0e0c5b5802700da02342a6857b01ee01c49f48b57271e01744a64027811a15340178033004e2dac0b6857d07a6073458a4027806600ac01380dd070d009e0178033011a153405e807101622d5c3a385c104062d0c270802b162a1e840138b01060a010a013c0331de2080c238808d0a9a00bc05e80712d4e5ce4306876f01622d5c34c85c1016e1ac45a1802b162a009c481890b216e5d644a08aeb041a2d7c13882cb054902f60198203168600bc1c180d908e20234441880912ae534439a838716ae0f9c77880b106b100ce06c80e70b2a0fe40178119070602f40198ca0823302f408c40e78822036606c800901ce02f60178383023a04044a98885030607c41c28c49017a06ba08ec02f011a15f495f802f0706060c0f883d3070a30040d7846f02521d24443850281cf0364004808d0a9a0f4c0b640d98012023401780d9162a2dac95f8b2701622d5c1c18f21324d036606c811f011a606c08c858f011a1b0c2be843112c623240f885b7095a039a08cc08d005e4afc361857d086204744af880702310476c0d808c8233043c058802f0232339468a4119811a00bc449895f11ce579c0b9975d06f64e3c7588c8c821f00bc58f8eb1019104161c0802e81b30024650802f023e0e0c0808953110a00cc74d8c49017b) (ReplayFast.packedGroup 6 0x32434e804080e300fc0528b17001601b407388f515921d6c8fd841b0686261c4c487490706043425581012eae39fcc0a406d801600fc0618b0d014a2c5c3ad8047013a028c2be806d27b2081c35e96d516224fa403840c3807e029458b8047018615fc2bd806d2466028a061c00b007e029458b838301ce23d4564860d256e257c403938f23fa2c4498e80c8814b011c00b406380161d24023838308de221c027c8a902b1011e00583830f420294015804f0e9254f44a9894d110a22344728b07098e540c2818301066e2bc4106812901863a6cbb68e311692011c08584df0eda1b6cc6e94852bb62d745b2920f2f062cb410e856f277e3cd4197404f809e1adc0058695070612e2027c0c30ea2035c05287af00161a541c187090eb21d943b3876332a2018c4aa89192f0e2be45e9830915ba2bfc36a93d908e6013c03640d781ae127c00540d78c1a030c052857701ae002c1c1874930a65c843b28af881af1ebc3b98bd31e661d4403197468187002c1c1811f001a0e14052c00b007e54f44ac88a9129a47dc4a988850e920e0c57984c72a065cc419b810d041a2c6c15f80c904e260141d440a3801600e4587408982960292041c38320d101e618187490706020a01fc08906ae01e4051803f0402030c07480168187002c0018111020d022603c800b014600fc27188a307060b641d581e901b101e600580a3007e138c45183832f16489c03c8b49201a48dc0858089271e55fc061869d27ea2cb2044c337075203ac1828953110a401c18e4079807e002c05184e311460e0cbc5833707520b8491381e906ae0e6444583050a1601e4036859716aa02243db856712a6046c44282710db60c7416b821d2c7e0ca2044c00b0ade5dc45964079807e002c05184e311460e0cbc583370752044c5b780d7011201e402780070d2a54f436f80c3029e255206bcb6f0ee615dc41092e4807f028c00583830606035c58399371d620734c258af90aee57ac3b18aff1e664f64a09806d007e15f457d40d786ae035c1008af881af035c074c00b0d2a0e0c0518303286254f44ac88a912a6221416c83ab04fa0ea206bc9811306002c00b86011605030e005838300365e2c5ae40a38e92002a00ec52300a204bc2a384fe801704f4051823900160ddc00e80e90ece1e8c924895f02c6035a00ec70d027a028c11c800b003a0ddc0748767066e005c08494e505ee055428582db01864f641a889610246139c44688f5290252ec532878082ab0ed427082db06a104f6051823900161ebc1bb80e90ece1e8c94e813d12be042492484df03120bdc3b8875100c61cf418483d30212110c1a884e102aa0ed20c4c0e90ece4a744b0888d297604cc4af87a32492137c4b1890b027a0424307885b0a360ed43b9926881fb1af419e8961111a258c4858767066217d409983db0a65035e074876725b26154361837900da06dc21e80c3803a03a448992d10186048c9ec82f68147035c051800b0d5609d43d7801d06ee03a43b39611042e071c03686c32536258447a803d0c1a06243f9810881af028c005801d06ee035c10b83d304b603a43b3929d12ce22a418083370d6e3c4c207840b01fa0ebc17080ef2b9d03f634b8767253a2584446896312321adc1d281530dca345c20c84b706765a7a06bc0e906ee1d9c94e896711522584442800b06020cdc35b8f1301461aac2cf83ab05c20bacba8820d2cf60c62051c385001700741bb8399001603f406b819104721aac07486b7061657343378767253a069c13882e112c222344428305066e52ec6b3821d2ae60b5c05182f70db60a94036820d21ca58fc18c419181ae007407483770ece002c94e830b01fa069c13882e112c22234442830507320cdc6b3874b06360874106966105d9035e07e801d01d20ddc3b3800b253a0c2c4b0888d060a035c1cc837b0742074474040fd86ee002c23680e90d6e167a005c0e906ee1d9c1858305003a002ca87837901ae0e6414f82f70d7a4b44ae68269066e03f2005c0d7003a0e640c882e102f2002a0c8c16306f6035c00e8399032609c40de8191058605341518ec3248e0b340fa419381ae0c2c1bb80e90ece0de4362985512c621d4947821d0325074610e82e105e6069c0c9c19303a10bce13896610146527a176c0a305490b8e1db966b31ad08de19b824a813f0b8c16c8105066a08dc19b8c8107061d443d28bf5184a54f43a484e112aa254c4a689032f8248bc62196530ee21d3c5c387990036183431d94652eb20f141068c9909fe4de4bdb827104120bbc02880c501660604acd809e846f0e0c082875105c607c419a833705da64dc3358695039a28dc8fa8577124a1d642db8799095a08da176c38317ce1d942bd874914110b8e16c98eb0216046419b82df97d23ac460c42d9820a0cd41f34119866e0f0a082c119006f5e8cbbd843b0e9263acc488105006e287495f9761223a16940f883f90b6e05f608f813a820b5decc75989108761d241659761020a581c2bd8a09058a05f434c87070d86540488e42cb83e20fe42c7811f029616da01bc3370686300a015c6dd0055009601b8024809f1b7402740418082009201cc03900490226044802481fb03f401242c598ea0092052c0a5004903ce36e80f281eb03d401240cb81960092161cf9100490ade1bf802482b3056401242b5a742))) (q (ReplayFast.packedGroup 6 0x3ec0d88131025e02cc12f956b01c101260648033159a0122039c4cb09f5012604c80c900661d241c08eb100f22c7c60197170ec62ffc146809d0d2a54f45fd8d9f129a3c845ba800902862fda019c24b0f8a1d9c05f8b1f013a094c07c800903e200cc130857d318603d40724033817e2c7c07c800903e2163c04e82530ece1f149ec82412536258c4af891924160124019825d00d60324248830501e21dcc07a803928f24a1cb8984ad0bf615543369905003e01cc39f860d2ad6089a019c22305ce00ca024c0bf163e03e43b387c500124a6c2c793d904820a341b7849101fa088c02440f98d7a1b0c12093d904c102fe05f800931d6094c2bd81f10ece098436198c301f21f14072c03d092102fe00487c5017e124408080e4817f00f405f81018d6e0cdc18087650f8a1e8cb988f1312be04cc00498eb03e2094c2bd84e101f249242c982270d5604044ef81df0f5e09d4b2c85b6820305cc0c18365019103e607a8b1f09c2259c454895f12c222344b1890b04961d9c1ec823f0f460984218801701f208dc9b394bb249204d4113943704820884acf894121ca3d041d740f9963e13844af943304961d9c3d19249044e5684aac942c81eb258444689631192092c3b394bb026603d4130843101f2163c00440f98b6e614429940f58ee6162c97240f186ae03c2023c1df008e03141cb40f38f561b64a4d40e9a3ee5d6c96d810c81cf0c541e183bf0ada092a072c1790276164c2de8234808b500c02240d9802e00f206bc7490f69032ec7580088187565c24d40c1884e0632049c71b1b8625c404c408589d207a42dc811f2f1a3a6c2db875109fe1ba4728841f073e2e7c03b9681012603040428014818307a42db84e90b72047cbc6875109fe1ba472893371d360e7ca0981150406078c061830d0f5e09fc5e980c106ce0daa061c41f01f20a44bb5822d07fe252cb054093833a067c04940c183d216e408f8e9b282605a403b84fa815b45b438b916e814b3b9471f85511dcd028e1908008809b06140bd804c81330c0c0644097829a62fa02ec05d2dbe025c12b409394de0132044c1572c9e103428c94c680eb07c4004405d81321224b6f403d807a6094004403d80561d2401e805d070a0e0c0049499030601240f88105302e61040d782ff12c204a4a6a402b807a01743ad802b30aa01a60048049a93201a2015c105007a017413a838500560adc1e98961110a23d40248745159218340049499030602fcc0b95710e4e0bfc39792f726f204a409884fd063e07bc10683cd0422184400d404992c2002401e888d020a01743ad802b05b609d41c282b702c652640c18069302e0bfc195832d044604cc03a80ad01f609dca8581ed0092095203ad499302e1cbc17f8727070a060cab880bf0eb61e8c1e983c10532059c1998745003a1914219994101e9017601e802b02c60e1402e80092932060c05f806905ca605cab892db0e5e25844468d8f05ea059c06594290532542c1de80ad021d01763a4803d07a60e141c1808900ea0024a4c8183302e04141a68c0305fe024c3b3805d163d01d61c2856f00e902261c1874905b600f41e98cbd0d3a1ed44a691f700125264c37806880eb0d340829142807b00f401582c90686002416483852c2252640c181f100d203ecc0b83152ae20bfc397810f01c20fc479682a103de059c1de8298807b0e1403a82db021615bc082803c80eb0f4c66a8c0706720c043b082db00ea33043a487a1070a0d341c180130012060c0f881af20ea04a42a9989280eb0f4c66a8385180e0ce401ec34d0706450a015c3850056045c03a82db07a602241a9836f05ca028c306803d0aee15ec2be8009020e0db4a4c8069098a52b40dd803305e900f6306876705b60d4c35b802b082e1f1c4b18961007a24641b8845d1b0e138408393d90ef20db471491c50daa06ea051c08905ca01d43b383d306de1a5c00494990376345a044c0750e8a0414783810500ea1d6c3a286b700560b6c20b8009266a52640f88069023e0d34c0b9855274e081417f895f12660fe42dc80f303b21444820407580560b6c20b83d3050e0b243d4869700ea0a8435a8613062a0fbcc7b84e1128a0aac48c8cb70dc20a54256811f31cd01d601582c900560f4c3d482db050e105cb08838504ea1ebc18a8761011263dc4a2893f123232dc14a93d90556138492483f10d56085c03a40898056183430d83f1007b1d5c1c2956b007902163a8807f816e34d440e95f91c1a0f3c1398071825e148a036d26f055d018e031848505424dec18a406385ce013e35b8c1d2021011e0f08008808305f42dc403f8ee62f4c72898d726f217e434492f9041100e62c785b6804b1adcb8983ad0752052468b400ba19a16dc256991e801300240058383010a009405297a3014a0d34004800b07060b6c1c283d3021603045964025804a02941a697a30012002c3a4804707061e843ad82db070a0f4c0098039228615bc57a830100c65d5c0ac854f28ed00960528b030012002c012869d07a62ca2012c00900161d2402383830f6a254c4ac8885009d002601f80411636002415f80c9008e053403f4009808e00fc0208b1b014a2c5c00581c500120394586802508924f5404480c8808301c4023816b007e029458b800b01862c3404e80a300da039c47a8ac90c1a053415a81d70276) (q (ReplayFast.packedGroup 6 0x220c005800d07a602dc3588065177a31f41388031184901960f8858f09d20b2c2db800314161d44b5384cf09aa5b140a084ff00fe08244b982e2801763ac190810b00020e0c3a49951129a2394441843112aa246446488c10d721a5425783d1196e115c1e2860d0d0e57d4240847f07b615dc1c1874932a2255448c8001196e1834238832131d6000c5de8d1b293248543078c7d01b6627c67d400387f2394408f4001b1d60c84000810b0706000c3a49951129a47dcb988c0a800763ac19080010216002c3a4838332a225348fb973116f66154001876527b22eca005c0772f12003403598eb0642042c35b82df0ece157a001c3830d2a5c8407b8c288003000400580032f1201942c9803e80cb0e0c19086952f1200342b787b9129a48bc4a9888d0b2601ac0f88065048a05cc4ef90ad070609140b986950ade1ee44aa88c1035a0284c04974080cb164c03581f10706309463e830528f24a1c0b9826913be04cc856956f319e087419b83288007002c19080012a7a254c3a48885070652646378c17000640342818d0506c2338a005c0650d6e00041c1869500165e242c9800d0ade25443dc894d23ee5cc403e8173129200fc5f3407d8bf6164c06786b703e20c841c189df20d201cc03b90ad2e9a1d44ab7903b0a4501de2c99789007d01ce08f83f9020d002e0f88073159a020c1c1869518261d443a4950d1d62073407b8955181215dc60788c10b6e002c7998e9b219a08c4006816508b60f22039c3832fc22f92032d499000307c41c1800101aa1aec173806500ee12b401c818303e20f4c1c2800d035e15bc4a884b7215a42ac8408eb7208d019600080d5064207c403285b70b26131c60b406585ce1aec0394001864201940008bb10642164c0229501007e2ef43a4900d170d0006032807d05ce1aec1c1869504d60d0404888731146249442797f705720eb437286e301c6057c20c81eb2d3e2144000882680fb0b9c35d81f1064231bc2c985b700e71d2425680fe80cb63ac35b81f107061a54032807305c20b9c022895b04d264bc10687492a1a0c0ca1a895302e62214c9c95fc80e754040f883830d2a01cc6c98077095a00e4631857b093d01de35b869530560bf407f40738d6e07c41c18695008a01cc2c785b7095a03fc32b86e480e71adc1c1869512b6270c4e28ba717521d94ca68a4f08de037448c88a90049019635b81f107061a54006856f12a21ee44aa8959118221d448c88a9016a0194955967707520eb42568419096e213c0af80392d3e5fdc4e44065801a15bc1c186950f72253407482e716ee0b9c2b783830d2a1ee44a691f701d21adc4a88b7927b21862022c0d5021900fe0f883f9014e16dc08f813100e50066741935f1ca10056218939e8027028c00984dd24660a1c35d82bd0d6a0a8433382a9062a4f6415584e10eda123c18a8abd112e223454b936707e20874871401381460aa4006800931d60a1c18a801502e605fc0c0848f002600642c7877325ca3a6c0e58141033e552c04297488033028c15498eb091e006436d80cf0b260c54155876d03e2003434b85b7299612b444c889712322234372995f26cd0066143800d062a0aac3b684e1085a0a5425780650af20a84af388e9152e56841f84015802a028c0048019062a0aa4089848f060a63ac14381f107da0fdc006869709ae0cdc01f82950b26033c36d85b713be12b4099804500fa223c48c807680fb0cdca5d83290eda1dac10e82ab259e0a8203bc6e50dc20b8417480eb317e0ecc05681612ffd011618283ab114e229448c888d0dca657c194403f862a0cdc3a882ad02260034c758287085a07c423884af007e01dccc596e3007216dc155857703b6076403e8175008a0eac81290cb114e02244d44045814a011203ec07d28f101160ba8044814b04d40b0905a808b3994b138fe51f9e3e6c7a78089035214147ec403f801a12bc18a8337055a07c401f85b720f2427c0ed81d9111239947e3403f88e20c5419b98eb050e07c4006828b008a15dc2bc80a5007e0aaa022c4af08e20ab4c758287085a07c402285ad22de451483e90a502c23994b138fc91ede0b4c05fc1a900f501161fc93a30f360aac3b8860d32860a8200ac0a300120064247831531d60a1c0f883ed07ee003400a976905560a54257857900920cdc05f9153229a16b414580451c3502fe00684af00ee662cb7185bf210a42cc8c091a50f2205848d3962708363de4c0a8293222d012605184d68033028c00698eb050e10b434b82bd05ce0e5c154831509ae0cdc3388ed704de3b0200ac1f10b1e00e40f180151ca1004e15e8173055209ac216869709ae0c0cc16962d2e960b242e0801305420fc40cf8631003100ce215842d05110036006803301461ea2006c049019200340708009017e0dd2070c0a300662e942638c06801b0e0c02480c9007a0e140bc800c817f01241c280c8809301240518383006602fc3a4922d12a622140708b1f1d36125c60340e18066028c3a4800931d633048068c06817f005c024c0a3006633540898c06806700240248033030652643e28385007a605c0bc872f098500ce06580bf00661d2407040bf809200242bb803d03e252643e28385302e03ec05f8727021e15ec58f93371ca102fe0198749017d03862ab8032817f00cc1c1972117f502663ab81f1035e) (ReplayFast.packedGroup 6 0xeec085802306920df4181971d0bca1f24a0c936102be004429c40238bf6168c24c800107760a0cc0b83c30e5e043c360808706650066000802708525f3c019800d004603cc00c4027800200a421d834d000a047c000826722fe02c40a34023815e01bca2e4019891e123421884ba800b00a4016811f0ea2001427490cd28de17e400c4005805200b408f877b000a07c4c75800d000200ec01194990025008e3a88029319a00041908047004e082c306877b0d2e137400a84210f8e258c4b089671182232446b88a900a2008c17582e900a611f4240804b0d0e176c1e29379062613fca2e879909be0cd402a835b152e57d410d4055b1360ccc103864106fa0eaa029c409073a0a2427086412932432c04685212685014619080290002137402384210f8e259c45489631232009c25786df2932013e20483a3011a0c0c01240278d2e137402784210f8e258c4b0895f12ce242c48c88d711ce22a43708cb71afe12d425b8409058e0e7414482e90b8617cc42d80272bce1384a4c83e3011607f41d1808d02ea1484939404f852a0aac15084af328500ee000832131d6011c016811f03e2003434b8029095a16b401d860d0f2249d4675838d2946004a023c415052a0aac2bc810a80770204145802d0b5a047c3a8803b08460c4c1a5879880770204145824f2dc603143a881f106961e6484a9557033e0bc2016c1f1064200a400084dd002a0fe42df85b9095a0a2c0408577005a0d54060803b084610ec02790a88077003434b800126f2517400995f508421f1c22e957a805b00b41a593a2805b003434b80010e5e51741a580132b661e6a014c03b005a00a40578051015e07c436a85bf0b72133c023871f0e421c9439387510eae01b4bdb8271325e014c177812f02fe049a023c6d528d6011cb4a827930021ca4cb5831280a31b5408f87510ee25a9c0668233008f01c4252402983e200ec01686d50642015408f87510ee208c4ad08059313e0184304980100a2568c01484ed0a4604c48568209018a011c2db807303ba49b4ba14073801a07c40c1819f033a074c86b95471e1e113c6d44047a15a07c4c7580010b5a49d4a4c80470026435c0cf84151ed639e2028c63b0ea207c42808c9909fe42b41048051018a060405581dd03be16b47ae40598ea250cc99b850109fe5ce4a13958280ab01543b88125053a4e8a02ac02d0642005423a828b01020d5401b81f12152013c20f842708460c4ca1c404f849e5b8c12380c52be61a1c7b9403b805a1de427481f10a260fe42c785b70a62050408f8751046243347f382b3024100b6000832109ba005415e82c1005a0e9c2cd83bb303625844468031808a0df41d3859b077601642be800b064d00b6022837d0cd60c0c3d187650afe5444ae28a4f117e248cc7588c907761384c258021106e1cfc16e822f26361aac00684af0c15005600a8203002a166c35d8001006207c41fc858f023e16dc7288751095a0f6c866802d009e0e1401d404f86920aa41d1981b0afa5672018c0150b360b9c00083f9023e00c401cc30306fa5c74af69419023215f418b4035884212744af920b2ca50056190801505ce000402a8039009e00d418b404f806a0b1c14a819525a100d615682e707a600d400689270d2e12bc948804f030d00e61d1803907950156268837d2bda368c18a4039abda034c1ad401586420ab40008015023e00dc1a6915700560e5a00ac03905ce0004c7580552bda005202ac417073a0a54144876d0af61f2c27089611b0e56841144015b1d6105c01c8001002a0aa41ad83490eca4ac427089611b0e568410a4015b1d6000400a833f0556606c4b189190069005619b98eb05ce1aec000876d07a6003434b84af27e605144938923125e0fdc1f6810b111a235c46288a90af2655c00a8481075e087c05d8640807300041df831706420c54958896312be246490593f32ca600341e983ca806309ac3d383570d76135c0098937000e226447683f080170df452788c90ece040ca5d8cb51d6d000600083830e9265444aa8919006a25348fb800b2e6263ac34a8031303661accae403187061d24ca88001129a47dc005981b00aa00341c1874932a2255434a8001129a47dc00597310162006c0a7860d0c3663ac48c803500620b7c61682910ef2163c01c8f3280ab63ac000874900160e0cca88955123200d4018894d23ee4ac4b9892bf27e632dc5bd82df0c1a020c14887790a2601cc01cc3b331ad00d61e99499001a4fcc06a4031870665444a691f72e6200c41038f21185100c634a80f680170e0c3a4995112b222a44a9888512aa246400086b906421a5400580ff238a1b8c25684b1096600341e980b70d6202c42548031006a006c3078c42806b0e0c190874932a2254c44289591152000435c869512aa246437180ff096212cc8e2800d07a602dc35884ad095200c4234955308d602c430680388063140c19b9503006200d41d8824d14525fa201ccbf5003607c428480db00720154bfd400bb1d60c84085800b0ade003405883d305ce0b8400083830e9211c40f8806500ee09c4c97820d07061d24ca88953110a0c84640809f063501de2189951129a23944a98885021a2ef45e783030af2579c9c1817304d257f4c9d992e80170b9c17080010e9263ac190810b070665444ac88a9129a23944a9888508e2)))) (q (q (ReplayFast.packedGroup 6 0x4ec0f882d4805f1d74302401d8082013c01a40058e8261ecac0893f0cb25742001c001004a05e40228105000e018c01880050ece244c1808961111a52ec6b3801d06d2000c0819419025a054c075824300ad00760828005009e000401280051226258447a98f70c1a22346b3821d06021d9c017837b02c6019410a95f5045a086400e83d5051e0954243813103690196000860d0c2220dc03e84e1037e0d6a00ec00102c61d5cafa82192ad60f54077801d090e0a9c04d81b0805f244c4b088f5027e63dc20d8767148a00bc0964005804a0b941f483e107961d6ca62874502b60df418185a92b8a257c09682491102228490580048063000401281790aee15f400484bb03e204ec2db402f8e8a223444294b900ce140a016cc63009e3022015c75d007d00a63a094fd23f9009e36186bd19cd00960008025051a0192012c06500020a7c015802f004a0194000814d02d605e40cc40258002009c018802d31da00a40358024805300c419b80290092603a032c03d00c900be003800100ca05e40008065052e0194024802900620cdc000875102c600c41318027301e00b40b581e704f605744ae81b3026200ba040c2c5001901c60f88036807301c401c401582c609c485f801480ff201c34e80d6808f028c023407d8146030a03bc0a301a101ce05180c680e3028c06d406f8146042a036c0a3327d01ae051828480cb028c247406381461232030c0a308bd016e05197c480b3028c02d40558146337a029c0a318fd01460518c80809f028c089404b81465b0a022c0a3082d01060518c7c807f028c691403b81460e5a01cc0a3194900de05185aa806b028c612403381463442018c0a3062900b605182bc8057028c155402981460aa2013c0a30541009605182948047028c64940218146346a00fc0a3069a00dc8be401997ca179c5f8401582d6025a009d4bf24f64e62008c0010eae062c115943304c9002e0008016800f000406c40058e8a4dfc55e825104da54b441c400386fa0da2000c0090022000400185770b2a137400f80070f9a257c90580130052002c00280b100190016005875700020044001858f000e007c01a80050b2a13742bb87cd12be482c00989631232232446084af031e3e92005c0010022000c003801f0b2a13742bb87cd12be482c00580138cde2af2005c0010006163c00384210022165426e8577003e1f344b0800531d6002c10982b1152e1384199400b8f9a257c90594cb06fa0c0c4b1842112ce22a44b0888d1232242c8ac801300160efa009c1f321ca07fc0124007803e0d5c00298eb0006165420b858f0022000408582ab00260c0c21884e100520a842e18769000e0fc424286930e96053c40c4007800616540008011000a63ac0858431002a0af400f83570026001c00c401f800a000c2ca98eb0022000400f810b055210c400a94990089007e01580050006163cc75801100020d241ad8431256200a44b18207123207cc87291c50c1a118c98e800c800b0044000800500560e8a002d8eb0022000414480030b2a0a5426e858f073a224c4b388a912be482c4b189190eca1024200830306fa00941ae82810cde0082001d8eb0022000401383210006001414a82c1050200e2002c0010022009c19084dd31d6001433784310046042a002c02706420004001801109ba63ac00a802907d60fd41dd82bd07720c0c1be981b0ec6258c4b0896712322234454802521ca00c2001c0010022009c19084dd03e263ac001810b06060df4011866f00520ccc3b195c50b6e001449184ad0162007c11e402386fa63ac011400380020044013832109ba0d5c0018295011a008433795cd062d0086190800100220a541818357011a100401482c70ec657144508923009e0b8401084e1073a0194002402186420004008829506ae02341818029058e1d8ca88866b0f4e2a5c010822906da001c002400380020044013832103e263ac21880290822047c01685b7000a5b1425680070006011c019842131861f3c4af80b92416532c0b982f12bf900ce15082ab04760fc2016c011023e5a9c0024027804e00aea4c98eb00220004022801500660f4c0064027b1d6004400083a3069210c400a832100520aa410383a30afa4c8c4b388a912c222344b188c90ec610c435c83cb066e52ec0998a0b06b60f948f690e5026a120c73283ae8023000424c801103e2164c9658027019e01ac00986b7007e00ac1a4835b07960cdc8f683012eaa3c4a015c001004e09c4181806b03e2164c9658013007e1adc067800d0d2e00442d18499082e16dc02084ad0ea200ac1df83c301ce1d94270837d02e65714a88883703be22fc491801b215a1aac48291ca80571adcb98896312c2246444686e505c2633c10e8d66804f00442c981f10b6e12b4965800d0d2e00b4c158923005647dcc2a871101521d94000803f004e0d6a016c59303e200b42db84ad0ea21264965802b0d6e003434b8001008a0eec1be83030bf600fc1d3876509c25714c2589230e961b84117860d2ad60072016c1f10b26047c2dc402b8b46000415e8013004f003434b859303e2168c00085fb007e00acc0b87510e5e0c2408785b7003a021c25680628023126400886650cde5e24006842d2932168c000810b06920df4011d5cd07850046332865f0cde168c24c8001017a0034216842f0506) (q (ReplayFast.packedGroup 5 0xf400080130ece002c002809d051a30b400080130ece002c002828d006200440e6857d18250046000828d18d64afc00840138002002c002809d051a00c4009803d0012006c6358c85257e0b2c006401b870606aa009c005013a000c1fc800880170004002828d0062183400580250eb62b2449e91f730aa01a400080250eb60a3494d86c30975002e306800b0eb62b2449f893d100e47dca7d804280170004002800b0aee004c030820f030a121c2dc816f0b6d004e000800b0aee001404e806f0706183430287f3001a24fc0a58807008653449c78007016e196c2a785b500be05dc011401180220032005c001000a0274037860d00160034146801185960022005c3830ade18143898012800b032c000800b006218340028025008e0e74361813700210016000800b0c1a0e0c002812b0036041c00f818b004224fc40391fd02a202cc112800c80432b2401587f2803f002c002801b020e0d0c1c187490062183400f87b512a6221447a8ac90fe6008438a946505760c7200fc6590d32008466c81391a11006e00081f9025605e42df40058002002c0028011802e041a002c031000a012c0f885770016006c008801e803700041a183830c1a2b240148079127e0034403814b03724e3c0bb83d3016e089463940118706002c3068011004251941e28c9880230004306818b007e1d743028080800b00041c1800b0062183400d8179020e0d0c002801f02623264aab83c528ca00841628011001a00bc01f401f8002097c02680212daa00fa00dc031009200041c1874900161834006869d0f6a254c4a688f511ca005c083860515921c4c9de8032801700c4285801b0196002c01b85b9000200c428580350196002c0258037001a006c0fb81f903f6563c026917d2ab201641a191d1003e124c1b6401f8e921a749e9838300de009c383400b803607c42df8001002e002c018803524ea07c4065800d0036142c306834d1c36074c86a804700820152005c031006a49d400381f10036013c005834d020a007c70d90a920fe00ec0ed81d92be60ab47598e64809f0004018803501960034285860d008e010400b8054809300040a585bf00e216d201ac0010296006ca2480df04b1006e00d800102f2183400680cb00061d240248765143a00f401a40498002032c001800d02f2183403b80418ebe181200dc3d3001263ac001801b000201240bc807702ee05bc30680b708d208941e2946500d9006e0008041001263ac001817702de05e428580310c1a02dc9788469044a0dec1e29465020a006c0298005159a323a020c00102de1a34a244023844a008a01aceb10c0a3212018c0090002) (ReplayFast.packedGroup 4 0xc7418d8129041a06d414d805b2136454c8a78e731dae143420d9368801700040a5800d020a002c03a800931d6003c0d881ad06f604a400880030e921a743da8953110a0c8c1068007053600ea007c00f002300f4000800b000a079c01d400f8002003c00498eb00ea04ec0b685ad03be00f400890ad00f500460008009001e01d42d681df03860004005803b001e01d400498eb02da04ec05f8014801f000400498eb001604ec00281db03aa0044b3c9633059e079c16880133292003c0df93b904ad004e0008003023a04ec082834d000a004c047840307fa065c1de87290349004e000814b001a04ec083801d0eb60704016401180ea002400581db0b72000403a81ad025206c41bd800931d6002c0a5800d020a000c00887490d3a1ed401d895305362214a57400b80ea0024000800b0196052c006813b020a078c2dc80030e921a74008801306f61ed44a9894d110a47dc00d81ad02520c7418083031b8601445f2857d0031006e000800b019616e409d81e3002605b405f4013800206c4b19809903350046000813b0f5e526402e400b8b5a002c9af834d2ade386a005c0010b5a04ec082834d000a00240ee81e72c6641dc7b690352e5e426a002c001000a0a34005801100e600e2008c0010016001414680130ece0b940008005051a))) (q (ReplayFast.packedGroup 3 0x2c8a89157001215dc00680cb00060e0c2b7807f00de257c0e694a50219002e01e8001000e001415a803a8013001cb068008800f0004082834d000a001c00585ad03ce00ec8ab400b8002002c1a68075001e058c0ce81a1027600240098095039e07240de8271217e0042009c34d020a002c03a800f03420024065819d0026072c8ab913d0706000a009c001000e079401d8015002305c40d1400f801604141a6800f0b5a00240e99156801f16e400480010296003406580030d3a1d24082834d07061ed40078959289e4e02007c0010196000c3a4800b02e6052c0c18093001a1a740228105069a00143da8953110a) (q (ReplayFast.packedGroup 1 0x5c01e8001000e001415a8001020a0d340058007229a00148aa841922a200248ab85b1213603b40018447016e12fc7b688cf26b22832001c34d020a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37422 : (runProg 6 (evenMask 217) (s37422,get4 s37422 0) p37422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h31 h32 h64 h78 h86 h90 h91 h96 h106 h108 h112
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37422 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,Z7071,(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z4360 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,(R Z5450 u91 91),Z1815,Z1815⟩,⟨Z2659,Z6161,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z173 68),Z3563,(R Z7358 u110 110),(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),Z4617,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2001,Z5561,Z2001,Z2001⟩,⟨(R u117 Z2744 117),(R Z6348 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3778,(R Z7622 u64 64),(R u68 Z378 68)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z4962 u15 15) u91 91),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z5749,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨Z2908,Z6561,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4061 u15 15) u91 91),(R Z7735 u31 31),(R u78 Z627 78)⟩,⟨(R u26 Z1507 26),(R Z5218 u91 91),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R Z2424 u15 15) u48 48),Z5957,(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨(R Z3074 u64 64),Z6866,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3376,Z7190,(R u65 Z26 65)⟩,⟨Z926,Z4409,Z926,Z926⟩,⟨(R u68 Z1854 68),(R Z5478 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2680,Z6210,Z2680,Z2680⟩⟩,⟨⟨Z228,Z3614,(R Z7439 u108 108),Z228⟩,⟨(R u86 Z1123 86),Z4673,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2024,Z5583,Z2024,Z2024⟩,⟨(R u117 Z2781 117),(R Z6398 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3823,(R (R Z7659 u31 31) u64 64),(R u65 Z428 65)⟩,⟨(R u26 Z1313 26),(R Z4994 u15 15),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2212,Z5809,Z2212,Z2212⟩,⟨(R u121 Z2931 121),(R Z6634 u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4104 u15 15),(R Z7780 u31 31),(R u78 Z686 78)⟩,⟨(R u32 Z1617 32),Z5255,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2443,Z5989,Z2443,Z2443⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6916 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3424,(R Z7247 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),Z4499,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1914 117),(R Z5501 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2704,Z6253,Z2704,Z2704⟩⟩,⟨⟨Z304,Z3675,(R Z7467 u64 64),Z304⟩,⟨Z1158,Z4706,Z1158,Z1158⟩,⟨(R u112 Z2058 112),Z5686,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u53 Z2819 53),(R Z6457 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z526,Z3860,(R Z7692 u108 108),Z526⟩,⟨Z1404,(R Z5024 u15 15),Z1404,Z1404⟩,⟨(R (R Z2263 u42 42) u48 48),Z5833,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u57 Z2947 57),(R Z6694 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z737,Z4208,Z7821,Z737⟩,⟨(R u65 Z1703 65),Z5289,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6041,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3207 u110 110),Z6982,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3491,(R Z7285 u108 108),(R u4 Z151 4)⟩,⟨(R u68 Z1012 68),Z4544,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1962,Z5531,Z1962,Z1962⟩,⟨(R u53 Z2725 53),Z6306,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3730,(R Z7545 u64 64),(R u4 Z340 4)⟩,⟨Z1182,(R Z4925 u15 15),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z5723,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2880 u64 64),(R Z6513 u108 108),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z3883,Z7716,(R u4 Z564 4)⟩,⟨(R Z1471 u31 31),(R Z5048 u15 15),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2332,Z5866,Z2332,Z2332⟩,⟨(R u57 Z3003 57),(R Z6788 u108 108),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z754,(R Z4324 u91 91),(R (R (R Z7845 u64 64) u108 108) u110 110),Z754⟩,⟨Z1776,Z5312,Z1776,Z1776⟩,⟨Z2601,Z6101,Z2601,Z2601⟩,⟨Z3260,Z7020,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3337,(R Z7123 u108 108),(R u1 Z8 1)⟩,⟨(R u65 Z854 65),(R Z4365 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1822 4),(R Z5455 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2663,Z6169,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z186 1),Z3572,(R Z7378 u108 108),(R u1 Z186 1)⟩,⟨(R u86 Z1107 86),Z4628,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2007,Z5565,Z2007,Z2007⟩,⟨(R u117 Z2749 117),Z6358,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3787,(R Z7634 u31 31),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z4967 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z5790,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u57 Z2914 57),(R Z6568 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4067 u15 15),(R Z7747 u64 64),(R u78 Z632 78)⟩,⟨(R u78 Z1536 78),Z5223,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 Z2431 112),Z5965,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3087,(R Z6876 u108 108),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3384,Z7200,(R u65 Z30 65)⟩,⟨Z941,Z4419,Z941,Z941⟩,⟨Z1871,(R Z5483 u91 91),Z1871,Z1871⟩,⟨Z2689,Z6226,Z2689,Z2689⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3619,(R Z7443 u64 64),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1127 86),Z4681,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2028,Z5659,Z2028,Z2028⟩,⟨(R u117 Z2785 117),Z6410,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z440,Z3829,Z7671,Z440⟩,⟨(R Z1362 u31 31),(R Z4999 u15 15),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2232,Z5813,Z2232,Z2232⟩,⟨(R u121 Z2935 121),(R Z6650 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4109 u15 15),(R (R Z7786 u31 31) u64 64),(R u78 Z695 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5260,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2447,(R Z5996 u31 31),Z2447,Z2447⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6935,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3441,Z7254,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),Z4505,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1935,(R Z5505 u91 91),Z1935,Z1935⟩,⟨Z2709,(R Z6274 u108 108),Z2709,Z2709⟩⟩,⟨⟨Z321,Z3684,(R Z7473 u64 64),Z321⟩,⟨Z1163,Z4717,Z1163,Z1163⟩,⟨(R u112 Z2064 112),Z5698,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u117 Z2833 117),(R Z6473 u108 108),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3866,(R Z7696 u64 64),(R Z543 u91 91)⟩,⟨(R u32 Z1413 32),(R Z5028 u15 15),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2267 u48 48),Z5837,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 (R u26 Z2953 26) 57),(R Z6712 u64 64),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨Z742,Z4219,(R (R Z7826 u64 64) u108 108),Z742⟩,⟨(R Z1734 u42 42),Z5299,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6049,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R Z3233 u31 31) u64 64),Z6989,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3498,(R Z7291 u64 64),(R u4 Z156 4)⟩,⟨Z1023,Z4548,Z1023,Z1023⟩,⟨(R Z1972 u110 110),Z5538,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2731 53),Z6317,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3737,Z7576,(R u4 Z347 4)⟩,⟨(R u32 Z1200 32),(R Z4932 u15 15),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5728,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2885 u64 64),Z6525,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z3898 u15 15),Z7721,(R u68 Z580 68)⟩,⟨Z1476,(R Z5052 u15 15),Z1476,Z1476⟩,⟨(R Z2345 u110 110),Z5870,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 Z3013 57),(R Z6828 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z758,(R Z4337 u91 91),(R Z7852 u64 64),Z758⟩,⟨Z1788,(R Z5423 u91 91),Z1788,Z1788⟩,⟨Z2610,Z6113,Z2610,Z2610⟩,⟨Z3292,Z7025,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3352,(R Z7143 u31 31),(R u1 Z14 1)⟩,⟨(R u26 Z879 26),Z4376,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u4 Z1831 4),(R Z5460 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,Z6181,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z207 65),Z3579,Z7427,(R u65 Z207 65)⟩,⟨(R u86 Z1115 86),Z4636,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2011,Z5575,Z2011,Z2011⟩,⟨Z2753,Z6369,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z398 1),Z3794,(R Z7642 u64 64),(R u1 Z398 1)⟩,⟨(R u26 Z1299 26),(R Z4973 u15 15),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2193,Z5795,Z2193,Z2193⟩,⟨(R u57 Z2920 57),(R (R Z6598 u31 31) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z637,(R Z4077 u15 15),(R Z7758 u64 64),Z637⟩,⟨Z1595,Z5229,Z1595,Z1595⟩,⟨(R u112 Z2435 112),Z5973,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3096,(R Z6900 u64 64),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3390,(R Z7237 u64 64),(R u65 Z34 65)⟩,⟨Z950,Z4477,Z950,Z950⟩,⟨(R u53 Z1885 53),(R Z5487 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2694,Z6234,Z2694,Z2694⟩⟩,⟨⟨(R u86 Z264 86),Z3635,(R Z7454 u31 31),(R u86 Z264 86)⟩,⟨Z1135,Z4688,Z1135,Z1135⟩,⟨Z2036,Z5676,Z2036,Z2036⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6430 u108 108),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3833,(R (R Z7681 u64 64) u108 108),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1366 u31 31),(R Z5004 u15 15),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2236 u108 108),Z5823,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 Z2939 121),(R Z6670 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4116 u15 15),(R (R Z7795 u31 31) u64 64),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5267,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u112 Z2490 112),(R Z6010 u108 108),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3158,(R Z6958 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3469,Z7272,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),Z4512,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1942,Z5521,Z1942,Z1942⟩,⟨Z2715,(R Z6292 u64 64),Z2715,Z2715⟩⟩,⟨⟨Z328,Z3691,(R (R Z7482 u64 64) u108 108),Z328⟩,⟨Z1172,Z4725,Z1172,Z1172⟩,⟨Z2068,Z5704,Z2068,Z2068⟩,⟨(R u117 Z2843 117),(R Z6492 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3875,(R (R Z7701 u31 31) u110 110),(R u4 Z548 4)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5033 u15 15),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2299,Z5858,Z2299,Z2299⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6730 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z746,Z4240,(R Z7831 u64 64),Z746⟩,⟨(R u106 Z1746 106),Z5303,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2560,Z6061,Z2560,Z2560⟩,⟨Z3243,(R Z7000 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3506,(R Z7334 u31 31),(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4592,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1977,Z5551,Z1977,Z1977⟩,⟨(R u53 Z2736 53),(R Z6329 u108 108),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3743,Z7586,(R u68 Z361 68)⟩,⟨(R u86 Z1211 86),(R Z4936 u15 15),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u121 Z2121 121),Z5740,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2898,(R Z6532 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R Z595 u108 108),Z3938,(R Z7725 u108 108),(R Z595 u108 108)⟩,⟨Z1495,(R Z5056 u15 15),Z1495,Z1495⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z5882,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R u121 Z3027 121),Z6837,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z4348 u91 91),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1797,(R Z5428 u91 91),Z1797,Z1797⟩,⟨Z2634,Z6125,Z2634,Z2634⟩,⟨(R u112 Z3298 112),(R (R Z7030 u64 64) u108 108),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,Z7160,(R u65 Z21 65)⟩,⟨(R u86 Z903 86),Z4392,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1837 4),(R Z5473 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2675,Z6193,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z214 65),Z3594,Z7434,(R u65 Z214 65)⟩,⟨(R u86 Z1119 86),Z4644,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2016,Z5579,Z2016,Z2016⟩,⟨(R u53 Z2758 53),(R Z6381 u108 108),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3800,(R (R Z7655 u31 31) u108 108),(R u65 Z421 65)⟩,⟨(R u26 Z1309 26),(R Z4977 u15 15),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2198,Z5805,Z2198,Z2198⟩,⟨(R u57 Z2927 57),Z6617,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4088 u15 15),(R Z7767 u64 64),(R u78 Z680 78)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5233,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2439,Z5981,Z2439,Z2439⟩,⟨(R Z3102 u108 108),Z6910,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3417,Z7242,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z967 u91 91),Z4492,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1907 117),(R Z5497 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2699,Z6245,Z2699,Z2699⟩⟩,⟨⟨Z281,Z3644,(R Z7458 u31 31),Z281⟩,⟨(R Z1153 u31 31),Z4696,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2052 u48 48),Z5682,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2809 53),Z6449,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3841,(R Z7686 u64 64),(R Z515 u15 15)⟩,⟨(R u26 Z1398 26),(R Z5009 u15 15),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2240 u108 108),Z5827,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u121 Z2943 121),(R Z6681 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z733,(R Z4196 u91 91),(R (R Z7814 u64 64) u110 110),Z733⟩,⟨(R u65 Z1692 65),Z5282,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 (R (R Z2503 u108 108) u110 110) 112),Z6029,(R u112 (R (R Z2503 u108 108) u110 110) 112),(R u112 (R (R Z2503 u108 108) u110 110) 112)⟩,⟨(R Z3182 u64 64),Z6971,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3473,(R Z7277 u64 64),(R u4 Z146 4)⟩,⟨(R u68 Z1004 68),Z4536,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1949,Z5527,Z1949,Z1949⟩,⟨(R u53 Z2721 53),Z6298,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z333,Z3725,(R Z7511 u64 64),Z333⟩,⟨Z1178,Z4731,Z1178,Z1178⟩,⟨(R u112 Z2073 112),Z5719,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u117 Z2847 117),(R Z6498 u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3879,(R Z7711 u64 64),(R u4 Z557 4)⟩,⟨Z1452,(R Z5044 u15 15),Z1452,Z1452⟩,⟨Z2318,Z5862,Z2318,Z2318⟩,⟨Z2999,Z6781,Z2999,Z2999⟩⟩,⟨⟨Z750,Z4248,(R (R Z7839 u64 64) u110 110),Z750⟩,⟨Z1761,Z5308,Z1761,Z1761⟩,⟨Z2583,(R Z6082 u108 108),Z2583,Z2583⟩,⟨Z3255,Z7016,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3546,Z7347,(R u68 Z169 68)⟩,⟨(R u117 Z1062 117),Z4608,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1986,Z5556,Z1986,Z1986⟩,⟨(R u117 Z2740 117),Z6340,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3756,(R Z7599 u31 31),(R u68 Z371 68)⟩,⟨(R u86 Z1221 86),(R (R Z4957 u15 15) u91 91),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u121 Z2128 121),Z5745,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2904,Z6541,Z2904,Z2904⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3962,(R (R Z7729 u64 64) u110 110),(R (R Z621 u14 14) u15 15)⟩,⟨Z1499,(R Z5213 u91 91),Z1499,Z1499⟩,⟨Z2412,Z5914,Z2412,Z2412⟩,⟨(R u121 Z3039 121),(R Z6850 u31 31),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4355 u91 91),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1805,(R Z5445 u91 91),Z1805,Z1805⟩,⟨Z2646,Z6137,Z2646,Z2646⟩,⟨(R u112 Z3307 112),(R Z7035 u64 64),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R Z7077 u108 108),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z4361 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,(R Z5451 u91 91),Z1816,Z1816⟩,⟨Z2660,Z6162,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z174 68),Z3564,(R Z7361 u64 64),(R u68 Z174 68)⟩,⟨(R u86 Z1103 86),Z4620,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2003,Z5562,Z2003,Z2003⟩,⟨(R u117 Z2745 117),Z6350,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3780,(R Z7625 u108 108),(R u68 Z379 68)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z4963 u15 15) u91 91),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z5750,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨Z2909,Z6562,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4063 u15 15) u91 91),(R (R Z7736 u31 31) u108 108),(R u78 Z628 78)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z5219 u91 91),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u112 Z2428 112),Z5958,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R Z3075 u64 64),Z6867,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3378,Z7191,(R u65 Z27 65)⟩,⟨Z935,Z4412,Z935,Z935⟩,⟨(R u68 Z1857 68),(R Z5479 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2681,(R Z6213 u108 108),Z2681,Z2681⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3615,(R Z7440 u110 110),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1124 86),Z4676,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2025,Z5584,Z2025,Z2025⟩,⟨(R u117 Z2782 117),Z6405,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3826,Z7660,(R u65 Z430 65)⟩,⟨(R u26 Z1314 26),(R Z4996 u15 15),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2215,Z5810,Z2215,Z2215⟩,⟨(R u121 Z2932 121),Z6642,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4105 u15 15),(R (R Z7781 u31 31) u64 64),(R u78 Z689 78)⟩,⟨(R u32 Z1618 32),Z5256,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2444,Z5990,Z2444,Z2444⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6917,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3425,Z7250,Z88⟩,⟨(R u4 Z976 4),Z4500,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1917 117),(R Z5502 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2705,Z6261,Z2705,Z2705⟩⟩,⟨⟨(R Z307 u15 15),Z3677,Z7468,(R Z307 u15 15)⟩,⟨Z1160,Z4708,Z1160,Z1160⟩,⟨Z2059,Z5693,Z2059,Z2059⟩,⟨(R u53 Z2820 53),(R Z6460 u31 31),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z532,Z3861,(R Z7693 u110 110),Z532⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z5025 u15 15),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R (R Z2264 u42 42) u48 48),Z5834,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 Z2948 57),(R (R Z6700 u64 64) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z738,Z4209,(R Z7822 u64 64),Z738⟩,⟨Z1706,Z5290,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6042,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3209 u110 110),(R Z6983 u31 31),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3493,(R (R Z7286 u64 64) u108 108),(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),Z4545,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1963,Z5533,Z1963,Z1963⟩,⟨(R u53 Z2726 53),Z6309,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3732,(R Z7551 u64 64),(R u4 Z341 4)⟩,⟨(R u32 Z1187 32),(R Z4926 u15 15),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2097 57),Z5724,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2881 u64 64),(R Z6514 u108 108),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z3884,(R Z7717 u64 64),(R u4 Z566 4)⟩,⟨Z1472,(R Z5049 u15 15),Z1472,Z1472⟩,⟨Z2334,Z5867,Z2334,Z2334⟩,⟨(R u57 Z3010 57),(R Z6792 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z755,(R Z4325 u91 91),(R (R Z7847 u64 64) u108 108),Z755⟩,⟨Z1779,(R Z5419 u91 91),Z1779,Z1779⟩,⟨Z2602,Z6105,Z2602,Z2602⟩,⟨Z3261,(R Z7021 u64 64),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3339,Z7126,(R u1 Z9 1)⟩,⟨Z859,(R Z4366 u91 91),Z859,Z859⟩,⟨(R u4 Z1825 4),(R Z5456 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,Z6173,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z192 1),Z3574,Z7381,(R u1 Z192 1)⟩,⟨(R u86 Z1110 86),Z4632,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2008,Z5572,Z2008,Z2008⟩,⟨(R u117 Z2750 117),Z6361,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3789,(R Z7639 u110 110),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z4968 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z5792,Z2189,Z2189⟩,⟨(R u57 Z2916 57),(R Z6573 u31 31),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4068 u15 15),(R Z7749 u108 108),(R u78 Z633 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5224,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u112 Z2432 112),Z5966,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3089,(R (R Z6877 u64 64) u108 108),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,Z7220,(R u65 Z31 65)⟩,⟨Z942,Z4420,Z942,Z942⟩,⟨(R u53 Z1874 53),(R Z5484 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2690,(R Z6230 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u78 Z256 78),Z3620,(R Z7449 u110 110),(R u78 Z256 78)⟩,⟨(R u86 Z1128 86),Z4683,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2029,Z5661,Z2029,Z2029⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6414 u31 31),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3830,(R Z7672 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1363 u31 31),(R Z5000 u15 15),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2233,Z5814,Z2233,Z2233⟩,⟨(R u121 Z2936 121),(R Z6652 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4112 u15 15),(R (R (R Z7790 u31 31) u64 64) u108 108),(R u78 Z699 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5263,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2453,Z5997,Z2453,Z2453⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6937 u31 31),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3443,(R Z7256 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),Z4507,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1937,(R Z5506 u91 91),Z1937,Z1937⟩,⟨Z2710,(R Z6277 u110 110),Z2710,Z2710⟩⟩,⟨⟨Z322,Z3686,(R Z7474 u108 108),Z322⟩,⟨Z1164,Z4720,Z1164,Z1164⟩,⟨(R u112 Z2065 112),Z5700,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u117 Z2834 117),(R Z6477 u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z544 u91 91),Z3868,(R Z7698 u31 31),(R Z544 u91 91)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R Z5030 u15 15),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R (R Z2268 u42 42) u48 48),Z5855,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 (R u26 Z2955 26) 57),Z6716,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨Z743,Z4220,(R Z7827 u110 110),Z743⟩,⟨(R Z1736 u42 42),Z5300,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6053,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3234 u31 31) u64 64),Z6990,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3500,(R Z7292 u64 64),(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),Z4549,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1974 u110 110),Z5539,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2732 53),Z6321,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3738,(R Z7577 u64 64),(R u4 Z351 4)⟩,⟨(R u32 Z1202 32),(R Z4933 u15 15),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5729,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2891,Z6526,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z583 68),(R Z3914 u91 91),(R Z7722 u64 64),(R u68 Z583 68)⟩,⟨Z1481,(R Z5053 u15 15),Z1481,Z1481⟩,⟨(R Z2346 u110 110),Z5871,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 Z3014 57),Z6829,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4340 u91 91),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1789,(R Z5425 u91 91),Z1789,Z1789⟩,⟨Z2611,Z6114,Z2611,Z2611⟩,⟨(R u112 Z3293 112),(R Z7026 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R Z7151 u64 64),(R u1 Z16 1)⟩,⟨(R Z887 u22 22),Z4380,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1833 4),(R Z5461 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2671,Z6185,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z208 65),Z3589,(R Z7429 u108 108),(R u65 Z208 65)⟩,⟨(R u86 Z1116 86),Z4637,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2012,Z5576,Z2012,Z2012⟩,⟨(R u53 Z2754 53),Z6373,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3795,Z7649,(R u1 Z405 1)⟩,⟨(R u26 Z1300 26),(R Z4974 u15 15),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2194,Z5802,Z2194,Z2194⟩,⟨(R u57 Z2921 57),(R (R Z6600 u31 31) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z641,(R Z4079 u15 15),(R Z7760 u108 108),Z641⟩,⟨Z1599,Z5230,Z1599,Z1599⟩,⟨(R u112 Z2436 112),Z5974,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R Z3099 u108 108),Z6902,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3412,Z7238,(R u4 (R u1 Z36 1) 4)⟩,⟨Z956,Z4480,Z956,Z956⟩,⟨(R u117 Z1900 117),(R Z5494 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2696,Z6237,Z2696,Z2696⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3637,(R Z7455 u31 31),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1141,Z4689,Z1141,Z1141⟩,⟨Z2040,Z5677,Z2040,Z2040⟩,⟨Z2806,Z6442,Z2806,Z2806⟩⟩,⟨⟨Z493,Z3835,(R Z7682 u110 110),Z493⟩,⟨(R Z1367 u31 31),(R Z5006 u15 15),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2237 u108 108),Z5824,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 Z2940 121),(R Z6672 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4117 u15 15),(R (R Z7796 u31 31) u64 64),(R (R u78 Z703 78) u110 110)⟩,⟨Z1659,Z5277,Z1659,Z1659⟩,⟨(R u112 Z2500 112),Z6021,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨(R Z3179 u64 64),(R Z6962 u31 31),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3470,(R Z7273 u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),Z4520,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1945,Z5523,Z1945,Z1945⟩,⟨Z2716,Z6293,Z2716,Z2716⟩⟩,⟨⟨Z329,Z3692,(R Z7483 u110 110),Z329⟩,⟨Z1175,Z4728,Z1175,Z1175⟩,⟨(R u112 Z2070 112),Z5705,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u117 Z2844 117),Z6493,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3876,(R Z7702 u31 31),(R u4 Z551 4)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5034 u15 15),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2302,Z5859,Z2302,Z2302⟩,⟨(R u121 Z2977 121),Z6745,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z747,Z4244,(R Z7832 u64 64),Z747⟩,⟨(R u106 Z1749 106),Z5304,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2576,Z6069,Z2576,Z2576⟩,⟨Z3244,(R (R Z7005 u31 31) u110 110),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3538,(R Z7342 u64 64),(R u68 Z162 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4600,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1981,Z5553,Z1981,Z1981⟩,⟨(R u117 Z2737 117),(R Z6330 u108 108),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3747,(R Z7587 u64 64),(R u68 Z365 68)⟩,⟨(R u86 Z1212 86),(R (R Z4952 u15 15) u91 91),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u121 Z2123 121),Z5741,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2899,(R Z6533 u31 31),Z2899,Z2899⟩⟩,⟨⟨Z599,Z3942,(R (R Z7726 u64 64) u108 108),Z599⟩,⟨Z1496,(R Z5208 u91 91),Z1496,Z1496⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z5898,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨(R u121 Z3028 121),(R Z6838 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u112 Z791 112),(R Z4349 u91 91),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1799,(R Z5429 u91 91),Z1799,Z1799⟩,⟨Z2635,Z6126,Z2635,Z2635⟩,⟨Z3301,(R Z7031 u110 110),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R Z7162 u64 64),(R u65 Z22 65)⟩,⟨(R Z914 u90 90),Z4402,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1838 4),(R Z5475 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2677,(R Z6198 u31 31),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z218 65),Z3595,(R Z7435 u31 31),(R u65 Z218 65)⟩,⟨(R u86 Z1120 86),Z4645,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2018,Z5580,Z2018,Z2018⟩,⟨(R u53 Z2759 53),(R Z6382 u108 108),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3801,(R (R Z7656 u31 31) u110 110),(R u65 Z422 65)⟩,⟨(R u26 Z1310 26),(R Z4978 u15 15),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2204,Z5806,Z2204,Z2204⟩,⟨(R u57 Z2928 57),Z6621,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4089 u15 15),(R Z7768 u64 64),(R u78 Z681 78)⟩,⟨(R Z1603 u96 96),Z5234,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2440,Z5982,Z2440,Z2440⟩,⟨(R Z3103 u108 108),Z6911,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3418,(R Z7243 u108 108),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z968 u91 91),Z4493,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1909 117),(R Z5498 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2700,Z6249,Z2700,Z2700⟩⟩,⟨⟨Z291,Z3647,(R (R Z7460 u31 31) u64 64),Z291⟩,⟨(R Z1154 u31 31),Z4700,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2053,Z5683,Z2053,Z2053⟩,⟨(R u53 Z2810 53),Z6450,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z517,Z3854,(R Z7687 u64 64),Z517⟩,⟨(R u32 Z1399 32),(R Z5010 u15 15),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2241,Z5830,Z2241,Z2241⟩,⟨(R u121 Z2944 121),(R Z6682 u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z734,Z4199,(R Z7818 u108 108),Z734⟩,⟨(R u65 Z1694 65),Z5283,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6033,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3183,Z6972,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3475,(R Z7278 u108 108),(R u4 Z147 4)⟩,⟨(R u68 Z1006 68),Z4538,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1951,Z5528,Z1951,Z1951⟩,⟨(R u53 Z2722 53),Z6301,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z334,Z3726,(R Z7530 u64 64),Z334⟩,⟨Z1179,Z4732,Z1179,Z1179⟩,⟨(R u112 Z2076 112),Z5720,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u117 Z2848 117),Z6501,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3880,Z7712,(R u4 Z560 4)⟩,⟨Z1464,(R Z5045 u15 15),Z1464,Z1464⟩,⟨Z2319,Z5863,Z2319,Z2319⟩,⟨(R u57 Z3000 57),Z6782,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z751,Z4252,Z7840,Z751⟩,⟨Z1765,Z5309,Z1765,Z1765⟩,⟨Z2584,Z6094,Z2584,Z2584⟩,⟨Z3256,(R Z7017 u108 108),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3547,(R Z7348 u108 108),(R u68 Z170 68)⟩,⟨(R u117 Z1064 117),Z4612,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1995,Z5557,Z1995,Z1995⟩,⟨(R u117 Z2741 117),Z6341,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3763,(R (R Z7604 u31 31) u64 64),(R u68 Z372 68)⟩,⟨(R u86 Z1224 86),(R (R Z4958 u15 15) u91 91),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u106 Z2171 106),Z5746,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2905,Z6545,Z2905,Z2905⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3966,Z7730,(R (R Z622 u14 14) u15 15)⟩,⟨Z1500,(R Z5214 u91 91),Z1500,Z1500⟩,⟨Z2413,(R Z5918 u31 31),Z2413,Z2413⟩,⟨Z3052,(R (R Z6855 u31 31) u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z814 1),(R Z4356 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,(R Z5446 u91 91),Z1808,Z1808⟩,⟨Z2648,Z6141,Z2648,Z2648⟩,⟨(R Z3312 u96 96),(R Z7036 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,(R Z7117 u64 64),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z4363 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R Z5452 u91 91),Z1817,Z1817⟩,⟨Z2661,(R Z6165 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z176 1),Z3566,(R Z7364 u31 31),(R u1 Z176 1)⟩,⟨(R u86 Z1104 86),Z4625,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2004,Z5563,Z2004,Z2004⟩,⟨(R u117 Z2747 117),Z6353,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z384,Z3784,(R (R Z7626 u64 64) u108 108),Z384⟩,⟨(R u57 Z1248 57),(R (R Z4964 u15 15) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5751,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z2910,(R Z6565 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4064 u15 15) u91 91),(R Z7739 u31 31),(R u78 Z629 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5220 u91 91),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u112 Z2429 112),Z5961,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3083,(R Z6868 u64 64),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3380,Z7196,(R u65 Z28 65)⟩,⟨Z938,Z4413,Z938,Z938⟩,⟨(R u68 Z1860 68),(R Z5480 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2683,(R Z6214 u108 108),Z2683,Z2683⟩⟩,⟨⟨(R Z250 u14 14),Z3616,Z7441,(R Z250 u14 14)⟩,⟨(R u86 Z1125 86),Z4677,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2026,Z5585,Z2026,Z2026⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6406,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3827,Z7665,(R u65 Z431 65)⟩,⟨Z1343,(R Z4997 u15 15),Z1343,Z1343⟩,⟨Z2226,Z5811,Z2226,Z2226⟩,⟨(R u121 Z2933 121),Z6646,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4106 u15 15),(R (R Z7782 u31 31) u108 108),(R u78 Z690 78)⟩,⟨(R u32 Z1620 32),Z5257,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2445,(R Z5993 u31 31),Z2445,Z2445⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6931 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3427,(R Z7252 u108 108),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),Z4501,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1919,(R Z5503 u91 91),Z1919,Z1919⟩,⟨Z2706,Z6270,Z2706,Z2706⟩⟩,⟨⟨Z315,Z3680,(R Z7469 u108 108),Z315⟩,⟨Z1161,Z4713,Z1161,Z1161⟩,⟨(R u112 Z2061 112),Z5696,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u53 Z2821 53),Z6461,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z540 u91 91),Z3862,Z7694,(R Z540 u91 91)⟩,⟨(R u26 Z1409 26),(R Z5026 u15 15),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R (R Z2265 u42 42) u48 48),Z5835,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u57 (R u26 Z2950 26) 57),(R Z6708 u64 64),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨Z740,Z4211,(R Z7824 u108 108),Z740⟩,⟨Z1712,Z5291,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6045,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3211,Z6985,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3495,(R (R Z7289 u64 64) u110 110),(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),Z4546,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1966,Z5534,Z1966,Z1966⟩,⟨(R u53 Z2728 53),Z6310,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3733,(R Z7566 u64 64),(R u4 Z345 4)⟩,⟨(R u32 Z1190 32),(R Z4928 u15 15),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u57 Z2099 57),Z5726,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2883 u64 64),(R Z6520 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z3885,(R Z7718 u108 108),(R u68 Z574 68)⟩,⟨(R Z1473 u31 31),(R Z5050 u15 15),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R Z2342 u110 110),Z5868,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 Z3011 57),Z6818,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z756,(R Z4328 u91 91),(R (R Z7848 u64 64) u108 108),Z756⟩,⟨Z1782,(R Z5420 u91 91),Z1782,Z1782⟩,⟨Z2607,Z6109,Z2607,Z2607⟩,⟨Z3263,(R Z7022 u108 108),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3341,(R Z7127 u64 64),(R u1 Z11 1)⟩,⟨Z864,(R Z4367 u91 91),Z864,Z864⟩,⟨(R u4 Z1827 4),(R Z5458 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,Z6174,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z202 65),Z3575,Z7416,(R u65 Z202 65)⟩,⟨(R u86 Z1113 86),Z4633,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2009,Z5573,Z2009,Z2009⟩,⟨(R u117 Z2751 117),Z6362,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3792,Z7640,(R u1 Z395 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z4970 u15 15),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2190,Z5793,Z2190,Z2190⟩,⟨(R u57 Z2917 57),(R (R Z6581 u31 31) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4073 u15 15),Z7751,(R u78 Z634 78)⟩,⟨Z1593,Z5226,Z1593,Z1593⟩,⟨(R u112 Z2433 112),Z5969,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3091,(R (R Z6880 u64 64) u110 110),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3386,Z7224,(R u65 Z32 65)⟩,⟨Z944,Z4469,Z944,Z944⟩,⟨(R u53 Z1879 53),(R Z5485 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2691,(R Z6232 u64 64),Z2691,Z2691⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3632,Z7450,(R u86 (R u78 Z262 78) 86)⟩,⟨Z1129,Z4684,Z1129,Z1129⟩,⟨Z2030,Z5674,Z2030,Z2030⟩,⟨(R u117 Z2787 117),(R Z6416 u31 31),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u106 Z470 106),Z3831,(R Z7677 u64 64),(R u106 Z470 106)⟩,⟨(R Z1364 u31 31),(R Z5001 u15 15),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2234,Z5815,Z2234,Z2234⟩,⟨(R u121 Z2937 121),(R Z6654 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4113 u15 15),(R (R Z7791 u31 31) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5264,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u112 Z2488 112),Z6002,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6939,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3445,(R (R Z7261 u31 31) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),Z4508,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1938,(R Z5507 u91 91),Z1938,Z1938⟩,⟨Z2713,Z6285,Z2713,Z2713⟩⟩,⟨⟨Z323,Z3689,(R Z7478 u64 64),Z323⟩,⟨Z1165,Z4721,Z1165,Z1165⟩,⟨Z2066,Z5701,Z2066,Z2066⟩,⟨(R u117 Z2835 117),Z6485,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z545 u91 91),Z3873,(R Z7699 u31 31),(R Z545 u91 91)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R Z5031 u15 15),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨Z2295,Z5856,Z2295,Z2295⟩,⟨(R u121 Z2973 121),Z6719,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z744,Z4224,(R (R Z7829 u64 64) u110 110),Z744⟩,⟨(R Z1738 u42 42),Z5301,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6057,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z6991 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3501,Z7296,(R u4 Z158 4)⟩,⟨(R u53 Z1041 53),Z4552,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1975 u110 110),Z5540,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2734 53),Z6322,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3739,Z7578,(R u4 Z352 4)⟩,⟨(R Z1205 u22 22),(R Z4934 u15 15),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5730,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2892,(R Z6529 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z586 68),Z3926,(R (R Z7723 u108 108) u110 110),(R u68 Z586 68)⟩,⟨Z1485,(R Z5054 u15 15),Z1485,Z1485⟩,⟨Z2347,Z5872,Z2347,Z2347⟩,⟨(R u57 Z3015 57),(R Z6830 u31 31),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z785 78),(R Z4345 u91 91),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1790,(R Z5426 u91 91),Z1790,Z1790⟩,⟨Z2613,Z6117,Z2613,Z2613⟩,⟨Z3295,(R Z7028 u108 108),Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,Z7155,(R u1 Z18 1)⟩,⟨(R u86 Z891 86),Z4385,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u4 Z1834 4),(R Z5462 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2672,Z6189,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z212 65),Z3591,Z7431,(R u65 Z212 65)⟩,⟨(R u86 Z1117 86),Z4640,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2013,Z5577,Z2013,Z2013⟩,⟨(R u53 Z2755 53),Z6374,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3797,(R Z7651 u64 64),(R u65 Z415 65)⟩,⟨(R u26 Z1302 26),(R Z4975 u15 15),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2195,Z5803,Z2195,Z2195⟩,⟨(R u57 Z2922 57),Z6601,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z651,(R Z4080 u15 15),(R (R Z7762 u64 64) u108 108),Z651⟩,⟨(R (R Z1600 u91 91) u96 96),Z5231,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u112 Z2437 112),Z5977,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3100,Z6904,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3413,(R Z7239 u31 31),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u91 91),Z4484,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1903 117),(R Z5495 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2697,Z6238,Z2697,Z2697⟩⟩,⟨⟨(R u78 Z269 78),Z3641,(R (R Z7456 u31 31) u108 108),(R u78 Z269 78)⟩,⟨(R Z1150 u31 31),Z4692,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2042,Z5678,Z2042,Z2042⟩,⟨(R u53 Z2807 53),(R Z6446 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z503,Z3837,(R (R Z7684 u64 64) u110 110),Z503⟩,⟨Z1394,(R Z5007 u15 15),Z1394,Z1394⟩,⟨(R Z2238 u108 108),Z5825,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u121 Z2941 121),(R (R Z6673 u108 108) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4118 u15 15),(R Z7807 u64 64),(R (R u78 Z704 78) u110 110)⟩,⟨(R u1 Z1663 1),Z5280,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 (R (R Z2501 u108 108) u110 110) 112),Z6022,(R u112 (R (R Z2501 u108 108) u110 110) 112),(R u112 (R (R Z2501 u108 108) u110 110) 112)⟩,⟨(R Z3180 u64 64),Z6965,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3471,Z7275,(R u4 Z144 4)⟩,⟨(R u68 Z999 68),Z4524,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1947,Z5524,Z1947,Z1947⟩,⟨Z2717,Z6294,Z2717,Z2717⟩⟩,⟨⟨Z330,Z3696,(R Z7487 u64 64),Z330⟩,⟨Z1176,Z4729,Z1176,Z1176⟩,⟨(R u112 Z2071 112),Z5706,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u117 Z2845 117),Z6494,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3877,(R Z7703 u31 31),(R u4 Z554 4)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z5035 u15 15),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2308,Z5860,Z2308,Z2308⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6749,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z748,Z4245,(R Z7834 u108 108),Z748⟩,⟨(R u106 Z1752 106),Z5305,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2581,Z6074,Z2581,Z2581⟩,⟨Z3246,(R (R Z7008 u31 31) u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3540,Z7343,(R u68 Z163 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4604,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1982,Z5554,Z1982,Z1982⟩,⟨(R u117 Z2738 117),(R Z6333 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3749,(R Z7596 u64 64),(R u68 Z366 68)⟩,⟨Z1215,(R (R Z4954 u15 15) u91 91),Z1215,Z1215⟩,⟨(R u121 Z2125 121),Z5742,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2902,(R Z6534 u31 31),Z2902,Z2902⟩⟩,⟨⟨Z618,Z3950,(R Z7727 u110 110),Z618⟩,⟨Z1497,(R Z5210 u91 91),Z1497,Z1497⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z5906,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R u121 Z3036 121),(R Z6839 u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u112 Z793 112),(R Z4352 u91 91),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1802,(R Z5430 u91 91),Z1802,Z1802⟩,⟨Z2639,Z6129,Z2639,Z2639⟩,⟨(R u112 Z3302 112),(R (R Z7033 u64 64) u110 110),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3373,(R (R Z7169 u64 64) u110 110),(R u65 Z24 65)⟩,⟨Z917,Z4404,Z917,Z917⟩,⟨(R u68 Z1848 68),(R Z5476 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2678,Z6201,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z219 65),Z3596,Z7437,(R u65 Z219 65)⟩,⟨(R u86 Z1121 86),Z4647,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2021,Z5581,Z2021,Z2021⟩,⟨(R u53 Z2761 53),(R Z6385 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3803,(R Z7657 u31 31),(R u65 Z424 65)⟩,⟨(R u26 Z1311 26),(R Z4991 u15 15),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2207,Z5807,Z2207,Z2207⟩,⟨(R u57 Z2929 57),(R Z6628 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4092 u15 15),(R (R Z7778 u31 31) u110 110),(R u78 Z683 78)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5249,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2441,Z5985,Z2441,Z2441⟩,⟨(R Z3104 u108 108),Z6914,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3420,Z7245,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z969 u91 91),Z4496,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1911 117),(R Z5499 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2701,Z6250,Z2701,Z2701⟩⟩,⟨⟨(R Z302 u15 15),Z3651,Z7461,(R Z302 u15 15)⟩,⟨Z1156,Z4701,Z1156,Z1156⟩,⟨(R Z2055 u48 48),Z5684,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u53 Z2817 53),Z6453,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3858,(R Z7688 u31 31),(R Z518 u15 15)⟩,⟨(R u32 Z1401 32),(R Z5011 u15 15),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2250,Z5831,Z2250,Z2250⟩,⟨(R u121 Z2945 121),(R (R Z6686 u64 64) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z735,Z4200,(R Z7819 u110 110),Z735⟩,⟨(R u65 Z1698 65),Z5284,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 (R Z2505 u108 108) 112),Z6034,(R u112 (R Z2505 u108 108) 112),(R u112 (R Z2505 u108 108) 112)⟩,⟨(R Z3205 u110 110),Z6980,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3488,Z7280,(R u4 Z148 4)⟩,⟨(R u68 Z1008 68),Z4540,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1954,Z5529,Z1954,Z1954⟩,⟨(R u53 Z2723 53),Z6302,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3727,(R Z7537 u31 31),(R u4 Z335 4)⟩,⟨Z1180,(R (R Z4922 u15 15) u91 91),Z1180,Z1180⟩,⟨Z2079,Z5721,Z2079,Z2079⟩,⟨Z2859,Z6505,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z561 4),Z3881,(R Z7713 u108 108),(R u4 Z561 4)⟩,⟨(R Z1469 u31 31),(R Z5046 u15 15),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2320,Z5864,Z2320,Z2320⟩,⟨(R u57 Z3001 57),Z6783,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z752,(R Z4316 u91 91),(R Z7841 u64 64),Z752⟩,⟨Z1770,Z5310,Z1770,Z1770⟩,⟨Z2585,(R Z6098 u64 64),Z2585,Z2585⟩,⟨Z3258,(R Z7018 u110 110),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3548,Z7350,(R u68 Z171 68)⟩,⟨(R u117 Z1065 117),Z4613,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1998,Z5558,Z1998,Z1998⟩,⟨(R u117 Z2742 117),Z6342,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3775,Z7616,(R u68 Z373 68)⟩,⟨(R Z1233 u96 96),(R (R Z4960 u15 15) u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u106 Z2182 106),Z5747,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2906,(R Z6549 u108 108),Z2906,Z2906⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3970,(R Z7731 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z5216 u91 91),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨Z2415,Z5953,Z2415,Z2415⟩,⟨Z3072,(R Z6862 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z823 1),(R Z4357 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1813,(R Z5448 u91 91),Z1813,Z1813⟩,⟨Z2649,(R Z6149 u108 108),Z2649,Z2649⟩,⟨Z3317,Z7038,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3331,(R Z7119 u31 31),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4364 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z5453 u91 91),Z1818,Z1818⟩,⟨Z2662,(R Z6168 u64 64),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z180 1),Z3570,(R (R Z7369 u31 31) u64 64),(R u1 Z180 1)⟩,⟨(R u86 Z1105 86),Z4626,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2005,Z5564,Z2005,Z2005⟩,⟨(R u117 Z2748 117),Z6357,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z387,Z3786,(R Z7631 u64 64),Z387⟩,⟨(R u57 Z1250 57),(R (R Z4965 u15 15) u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5752,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z2911,(R Z6566 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z631 78),(R Z4065 u15 15),(R (R Z7740 u31 31) u64 64),(R u78 Z631 78)⟩,⟨(R u86 Z1535 86),(R Z5221 u91 91),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u112 Z2430 112),Z5962,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3085,(R Z6873 u64 64),Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3382,(R Z7197 u108 108),(R u65 Z29 65)⟩,⟨Z940,Z4416,Z940,Z940⟩,⟨(R u68 Z1863 68),(R Z5482 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2684,Z6222,Z2684,Z2684⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3617,Z7442,(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1126 86),Z4680,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2027,Z5586,Z2027,Z2027⟩,⟨(R u117 Z2784 117),Z6409,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z436,Z3828,(R Z7666 u64 64),Z436⟩,⟨Z1349,(R Z4998 u15 15),Z1349,Z1349⟩,⟨Z2230,Z5812,Z2230,Z2230⟩,⟨(R u121 Z2934 121),(R Z6649 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4108 u15 15),(R Z7785 u31 31),(R u78 Z692 78)⟩,⟨(R u32 Z1623 32),Z5259,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2446,(R Z5994 u31 31),Z2446,Z2446⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6934,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3430,(R Z7253 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),Z4504,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1924,(R Z5504 u91 91),Z1924,Z1924⟩,⟨Z2707,(R Z6273 u108 108),Z2707,Z2707⟩⟩,⟨⟨Z316,Z3683,Z7472,Z316⟩,⟨Z1162,Z4716,Z1162,Z1162⟩,⟨Z2062,Z5697,Z2062,Z2062⟩,⟨(R u53 Z2822 53),Z6465,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z541,Z3864,Z7695,Z541⟩,⟨(R u32 Z1412 32),(R Z5027 u15 15),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2266 u42 42),Z5836,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2951 57),(R Z6710 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z741,Z4212,(R Z7825 u108 108),Z741⟩,⟨Z1724,Z5298,Z1724,Z1724⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6046,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3232 u64 64),Z6986,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3496,Z7290,(R u4 Z155 4)⟩,⟨(R u68 Z1016 68),Z4547,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1971 u110 110),Z5537,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2729 53),(R Z6314 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3735,Z7567,(R u4 Z346 4)⟩,⟨(R u32 Z1191 32),(R Z4929 u15 15),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2102 57),Z5727,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2884 u64 64),Z6524,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z3886,Z7720,(R u68 Z577 68)⟩,⟨Z1474,(R Z5051 u15 15),Z1474,Z1474⟩,⟨(R Z2344 u110 110),Z5869,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 Z3012 57),Z6819,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z757,(R Z4336 u91 91),(R (R Z7850 u64 64) u110 110),Z757⟩,⟨Z1787,(R Z5422 u91 91),Z1787,Z1787⟩,⟨Z2608,Z6110,Z2608,Z2608⟩,⟨Z3291,(R Z7023 u110 110),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,(R Z7136 u64 64),(R u1 Z12 1)⟩,⟨(R u26 Z873 26),(R Z4368 u91 91),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u4 Z1828 4),(R Z5459 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,Z6177,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z206 65),Z3577,(R Z7418 u108 108),(R u65 Z206 65)⟩,⟨(R u86 Z1114 86),Z4635,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2010,Z5574,Z2010,Z2010⟩,⟨(R u117 Z2752 117),(R Z6365 u31 31),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3793,Z7641,(R u1 Z396 1)⟩,⟨(R u26 Z1290 26),(R Z4971 u15 15),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2191,Z5794,Z2191,Z2191⟩,⟨(R u57 Z2918 57),(R (R Z6588 u31 31) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4076 u15 15),(R Z7753 u64 64),(R u78 Z635 78)⟩,⟨Z1594,Z5227,Z1594,Z1594⟩,⟨(R u112 Z2434 112),Z5970,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3093,Z6898,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3388,(R Z7226 u64 64),(R u65 Z33 65)⟩,⟨Z947,Z4472,Z947,Z947⟩,⟨(R u53 Z1881 53),(R Z5486 u91 91),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2693,Z6233,Z2693,Z2693⟩⟩,⟨⟨(R u78 Z263 78),Z3633,(R Z7452 u64 64),(R u78 Z263 78)⟩,⟨Z1132,Z4685,Z1132,Z1132⟩,⟨Z2033,Z5675,Z2033,Z2033⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6417,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3832,(R Z7680 u108 108),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1365,(R Z5003 u15 15),Z1365,Z1365⟩,⟨Z2235,Z5816,Z2235,Z2235⟩,⟨(R u121 Z2938 121),Z6666,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4115 u15 15),(R (R (R Z7793 u31 31) u64 64) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5266,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u112 Z2489 112),(R Z6009 u108 108),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6945 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3446,(R (R Z7264 u31 31) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),Z4509,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1939,(R Z5508 u91 91),Z1939,Z1939⟩,⟨Z2714,Z6286,Z2714,Z2714⟩⟩,⟨⟨Z327,Z3690,(R Z7481 u108 108),Z327⟩,⟨Z1169,Z4724,Z1169,Z1169⟩,⟨(R u112 Z2067 112),Z5702,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u117 Z2836 117),(R Z6490 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z546,Z3874,(R (R Z7700 u31 31) u108 108),Z546⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R Z5032 u15 15),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨Z2296,Z5857,Z2296,Z2296⟩,⟨(R u121 Z2974 121),Z6725,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z745,Z4232,Z7830,Z745⟩,⟨(R u106 Z1743 106),Z5302,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6058,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z3237 u31 31),Z6995,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3505,Z7332,(R u68 Z160 68)⟩,⟨(R u53 Z1043 53),Z4589,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1976 u110 110),Z5541,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2735 53),Z6326,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3741,(R Z7579 u31 31),(R u4 Z353 4)⟩,⟨(R u86 Z1209 86),(R Z4935 u15 15),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5739,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2893,(R Z6530 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z589 68),Z3930,(R Z7724 u108 108),(R u68 Z589 68)⟩,⟨Z1487,(R Z5055 u15 15),Z1487,Z1487⟩,⟨Z2356,Z5874,Z2356,Z2356⟩,⟨(R u121 Z3026 121),Z6836,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z786 78),(R Z4347 u91 91),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1796,(R Z5427 u91 91),Z1796,Z1796⟩,⟨Z2623,Z6121,Z2623,Z2623⟩,⟨(R u112 Z3296 112),(R Z7029 u108 108),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R Z7157 u64 64),(R u65 Z20 65)⟩,⟨(R u86 Z897 86),Z4388,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1836 4),(R Z5463 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2674,Z6190,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z213 65),Z3593,(R Z7433 u64 64),(R u65 Z213 65)⟩,⟨(R u86 Z1118 86),Z4641,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2014,Z5578,Z2014,Z2014⟩,⟨(R u53 Z2756 53),Z6378,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3799,(R Z7654 u31 31),(R u65 Z418 65)⟩,⟨(R u26 Z1305 26),(R Z4976 u15 15),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2196,Z5804,Z2196,Z2196⟩,⟨(R u57 Z2926 57),(R Z6609 u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4085 u15 15),(R (R Z7765 u64 64) u110 110),(R u78 Z679 78)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5232,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2438,Z5978,Z2438,Z2438⟩,⟨(R Z3101 u108 108),Z6906,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3415,Z7241,(R u4 (R u1 Z38 1) 4)⟩,⟨Z966,Z4489,Z966,Z966⟩,⟨(R u117 Z1905 117),(R Z5496 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2698,Z6241,Z2698,Z2698⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3642,(R (R Z7457 u31 31) u110 110),(R u86 (R u78 Z274 78) 86)⟩,⟨(R Z1151 u31 31),Z4693,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2046,Z5679,Z2046,Z2046⟩,⟨(R u53 Z2808 53),(R Z6448 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3839,Z7685,(R Z514 u15 15)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z5008 u15 15),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R Z2239 u108 108),Z5826,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 Z2942 121),(R Z6678 u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z732,(R Z4120 u15 15),(R (R Z7811 u64 64) u108 108),Z732⟩,⟨(R u65 Z1689 65),Z5281,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 (R (R Z2502 u108 108) u110 110) 112),(R Z6028 u64 64),(R u112 (R (R Z2502 u108 108) u110 110) 112),(R u112 (R (R Z2502 u108 108) u110 110) 112)⟩,⟨(R Z3181 u64 64),(R Z6970 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3472,Z7276,(R u4 Z145 4)⟩,⟨(R u68 Z1002 68),Z4532,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1948,Z5526,Z1948,Z1948⟩,⟨Z2718,Z6297,Z2718,Z2718⟩⟩,⟨⟨Z332,Z3719,(R Z7500 u64 64),Z332⟩,⟨Z1177,Z4730,Z1177,Z1177⟩,⟨Z2072,Z5707,Z2072,Z2072⟩,⟨(R u117 Z2846 117),(R Z6497 u31 31),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3878,(R (R Z7704 u31 31) u64 64),(R u4 Z555 4)⟩,⟨Z1447,(R Z5043 u15 15),Z1447,Z1447⟩,⟨Z2316,Z5861,Z2316,Z2316⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6763 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z749,Z4247,(R Z7837 u110 110),Z749⟩,⟨(R u106 Z1755 106),Z5307,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2582,Z6078,Z2582,Z2582⟩,⟨Z3247,(R Z7015 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3543,(R Z7344 u31 31),(R u68 Z168 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4605,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1984,Z5555,Z1984,Z1984⟩,⟨(R u117 Z2739 117),(R Z6334 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3750,(R Z7598 u31 31),(R u68 Z367 68)⟩,⟨Z1218,(R (R Z4955 u15 15) u91 91),Z1218,Z1218⟩,⟨(R u121 Z2126 121),Z5743,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2903,Z6537,Z2903,Z2903⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3958,(R Z7728 u110 110),(R (R Z620 u14 14) u15 15)⟩,⟨Z1498,(R Z5211 u91 91),Z1498,Z1498⟩,⟨Z2401,Z5910,Z2401,Z2401⟩,⟨(R u121 Z3037 121),(R Z6847 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4353 u91 91),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1803,(R Z5443 u91 91),Z1803,Z1803⟩,⟨Z2645,Z6130,Z2645,Z2645⟩,⟨(R u112 Z3304 112),Z7034,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,Z7189,(R u65 Z25 65)⟩,⟨Z922,Z4408,Z922,Z922⟩,⟨(R u68 Z1851 68),(R Z5477 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2679,Z6206,Z2679,Z2679⟩⟩,⟨⟨Z225,Z3613,Z7438,Z225⟩,⟨(R u86 Z1122 86),Z4648,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2022,Z5582,Z2022,Z2022⟩,⟨(R u117 Z2780 117),Z6394,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3806,(R Z7658 u31 31),(R u65 Z427 65)⟩,⟨(R u26 Z1312 26),(R Z4993 u15 15),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2210,Z5808,Z2210,Z2210⟩,⟨(R u121 Z2930 121),Z6630,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4100 u15 15),(R Z7779 u31 31),(R u78 Z684 78)⟩,⟨(R Z1605 u91 91),Z5254,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2442,Z5986,Z2442,Z2442⟩,⟨Z3105,Z6915,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3422,Z7246,(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,Z4497,Z970,Z970⟩,⟨(R u117 Z1913 117),(R Z5500 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2703,Z6252,Z2703,Z2703⟩⟩,⟨⟨(R Z303 u15 15),Z3671,Z7466,(R Z303 u15 15)⟩,⟨Z1157,Z4704,Z1157,Z1157⟩,⟨(R Z2056 u48 48),Z5685,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2818 53),Z6454,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z520,Z3859,Z7689,Z520⟩,⟨Z1403,(R Z5021 u15 15),Z1403,Z1403⟩,⟨Z2252,Z5832,Z2252,Z2252⟩,⟨Z2946,(R (R Z6688 u64 64) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z736,Z4205,Z7820,Z736⟩,⟨(R u65 Z1700 65),Z5288,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 (R (R Z2506 u108 108) u110 110) 112),Z6037,(R u112 (R (R Z2506 u108 108) u110 110) 112),(R u112 (R (R Z2506 u108 108) u110 110) 112)⟩,⟨Z3206,(R Z6981 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3489,(R Z7282 u64 64),(R u4 Z150 4)⟩,⟨(R u68 Z1010 68),Z4541,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1957,Z5530,Z1957,Z1957⟩,⟨(R u53 Z2724 53),Z6305,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3729,(R (R Z7538 u31 31) u64 64),(R u4 Z339 4)⟩,⟨Z1181,(R Z4923 u15 15),Z1181,Z1181⟩,⟨Z2083,Z5722,Z2083,Z2083⟩,⟨Z2878,Z6506,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z563 4),Z3882,Z7715,(R u4 Z563 4)⟩,⟨(R Z1470 u31 31),(R Z5047 u15 15),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2321,Z5865,Z2321,Z2321⟩,⟨(R u57 Z3002 57),Z6786,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z753,(R Z4321 u91 91),(R Z7842 u64 64),Z753⟩,⟨Z1771,Z5311,Z1771,Z1771⟩,⟨Z2598,(R Z6100 u64 64),Z2598,Z2598⟩,⟨Z3259,Z7019,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3550,(R Z7352 u64 64),(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),Z4616,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2000,Z5560,Z2000,Z2000⟩,⟨(R u117 Z2743 117),(R Z6346 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3776,(R Z7617 u64 64),(R u68 Z377 68)⟩,⟨Z1235,(R (R Z4961 u15 15) u91 91),Z1235,Z1235⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z5748,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z2907,Z6557,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z626 78),(R Z4056 u15 15),(R Z7732 u64 64),(R u78 Z626 78)⟩,⟨(R u32 Z1504 32),(R Z5217 u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2418,Z5954,Z2418,Z2418⟩,⟨(R Z3073 u64 64),(R Z6864 u108 108),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4359 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R Z5449 u91 91),Z1814,Z1814⟩,⟨Z2658,Z6157,Z2658,Z2658⟩,⟨Z3319,(R Z7048 u108 108),Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37422 ok37422)
