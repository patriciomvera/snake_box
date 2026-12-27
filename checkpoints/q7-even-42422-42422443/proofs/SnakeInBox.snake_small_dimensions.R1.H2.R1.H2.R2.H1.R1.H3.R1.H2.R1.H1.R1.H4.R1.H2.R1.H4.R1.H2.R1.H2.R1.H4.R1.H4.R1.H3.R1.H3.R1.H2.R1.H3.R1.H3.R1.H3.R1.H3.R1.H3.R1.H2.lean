import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s20160 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981886979388424244) (lf 90117) (lf 90117)) (node (lf 1564823) (lf 1022438072698765348) (lf 1564823) (lf 1564823)) (node (lf 128108541542600) (lf 1153025969217847332) (lf 128108541542600) (lf 128108541542600)) (lf 3187075)) (node (node (lf 1812062219) (lf 1026922976333529146) (lf 1812062219) (lf 1812062219)) (node (lf 1630279) (lf 140752723869788) (lf 1630279) (lf 1630279)) (node (lf 9445818464107210014896) (lf 999920076306743358) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 131950321729588)) (node (node (lf 6107389979) (lf 1035945568885276758) (lf 6107389979) (lf 6107389979)) (node (lf 101553901350691461298454544) (lf 7969930266636251168782) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1711431637323710524) (lf 126450683084807)) (node (node (lf 3288670245) (lf 1044959917650018318) (lf 3288670245) (lf 3288670245)) (node (lf 9224371956933029675162) (lf 999917874599100438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3359035) (lf 1026938369496236076))) (node (node (node (lf 1335431) (lf 139646433132596) (lf 1335431) (lf 1335431)) (node (lf 9224227823600260169882) (lf 1022425978875985968) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056431) (lf 1153049059096592422) (lf 2056431) (lf 2056431)) (lf 95666437472300)) (node (node (lf 79174434898054) (lf 131948912214094) (lf 79174434898054) (lf 79174434898054)) (node (lf 5973286983) (lf 999917873928011788) (lf 5973286983) (lf 5973286983)) (node (lf 2007267) (lf 8560262142076933308496) (lf 2007267) (lf 2007267)) (lf 119855827861582)) (node (node (lf 14832279693) (lf 1080983765390327898) (lf 14832279693) (lf 14832279693)) (node (lf 51133264076869) (lf 972858889278554132) (lf 51133264076869) (lf 51133264076869)) (lf 17249067249) (lf 126452897874022)) (node (node (lf 33538124849165) (lf 1022401787874983958) (lf 33538124849165) (lf 33538124849165)) (node (lf 53332555800657) (lf 140747823611930) (lf 53332555800657) (lf 53332555800657)) (lf 3342663) (lf 1080990361923141676))) (node (node (node (lf 1613957) (lf 1144039658134208564) (lf 1613957) (lf 1613957)) (node (lf 17114325167) (lf 127558583386172) (lf 17114325167) (lf 17114325167)) (node (lf 16175177957) (lf 1153049059767681072) (lf 16175177957) (lf 16175177957)) (lf 131950321729580)) (node (node (lf 11879456911) (lf 126451891093582) (lf 11879456911) (lf 11879456911)) (node (lf 15638077641) (lf 7010456380421731205134) (lf 15638077641) (lf 15638077641)) (lf 8121131061) (lf 8926265428)) (node (node (lf 1288063580436119566) (lf 1144046255204139120) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 9076798002144061571270) (lf 1153006177068728342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260685) (lf 117653515960364)) (node (node (lf 131403384938639) (lf 1022407285701640218) (lf 131403384938639) (lf 131403384938639)) (node (lf 107598678076773038304280644) (lf 8117360113933724549152) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391835) (lf 8855274920576303972398))) (node (node (node (lf 598033) (lf 981886979388637242) (lf 598033) (lf 598033)) (node (lf 4765294659) (lf 1022435875957178438) (lf 4765294659) (lf 4765294659)) (node (lf 16175194287) (lf 140752253059132) (lf 16175194287) (lf 16175194287)) (lf 1080959577006932014)) (node (node (lf 46732801155093) (lf 131948912312404) (lf 46732801155093) (lf 46732801155093)) (node (lf 14832672909) (lf 1153018271159943182) (lf 14832672909) (lf 14832672909)) (lf 2089207) (lf 117656670634070)) (node (node (lf 125355399856260) (lf 1044959917515800588) (lf 125355399856260) (lf 125355399856260)) (node (lf 1777878) (lf 122055857504278) (lf 1777878) (lf 1777878)) (lf 3195173) (lf 1144016568389681196)) (node (node (lf 3959857203) (lf 1022424878290599968) (lf 3959857203) (lf 3959857203)) (node (lf 9076870068535266394310) (lf 999907979665391648) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457383) (lf 8855419035764380090414)))) (node (node (node (node (lf 548871) (lf 1144016568389681204) (lf 548871) (lf 548871)) (node (lf 1531963) (lf 1022413883576811558) (lf 1531963) (lf 1531963)) (node (lf 893003) (lf 122056931246118) (lf 893003) (lf 893003)) (lf 3416479)) (node (node (lf 11476787339) (lf 1144016568389992506) (lf 11476787339) (lf 11476787339)) (node (lf 98530627489893313900199942) (lf 1152999579327774732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9445818463007429755056) (lf 8560262135479863541828) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 139646903238708)) (node (node (lf 14698111115) (lf 1026938370838528086) (lf 14698111115) (lf 14698111115)) (node (lf 131955422724240) (lf 8117540248023215046670) (lf 131955422724240) (lf 131955422724240)) (lf 210015244697662) (lf 8926462048)) (node (node (lf 3154485291) (lf 1022405086275698708) (lf 3154485291) (lf 3154485291)) (node (lf 1810525) (lf 1044957169407819798) (lf 1810525) (lf 1810525)) (lf 3522875) (lf 1026940568519524396))) (node (node (node (lf 1597579) (lf 1144031961552699444) (lf 1597579) (lf 1597579)) (node (lf 4094074925) (lf 1044959919931719728) (lf 4094074925) (lf 4094074925)) (node (lf 1859755) (lf 1153025970023153712) (lf 1859755) (lf 1859755)) (lf 3490021383)) (node (node (lf 1140973581) (lf 117654187327566) (lf 1140973581) (lf 1140973581)) (node (lf 7047028805) (lf 7674512145478718750734) (lf 7047028805) (lf 7047028805)) (node (lf 2023635) (lf 1153042464845299792) (lf 2023635) (lf 2023635)) (lf 126452763508814)) (node (node (lf 120956615032972) (lf 1080989262411497568) (lf 120956615032972) (lf 120956615032972)) (node (lf 102762974726248130400632900) (lf 999903580813508628) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3416479) (lf 139646903238776)) (node (node (lf 34637904994343) (lf 1022413882503069718) (lf 34637904994343) (lf 34637904994343)) (node (lf 1585320401323098192) (lf 1153025968546758682) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260753) (lf 1144046255204073516))) (node (node (node (lf 319495) (lf 131949449314356) (lf 319495) (lf 319495)) (node (lf 17114325167) (lf 1022431477373730878) (lf 17114325167) (lf 17114325167)) (node (lf 7584211047) (lf 972885277557686332) (lf 7584211047) (lf 7584211047)) (lf 9060679724)) (node (node (lf 14027202705) (lf 1026938369496236116) (lf 14027202705) (lf 14027202705)) (node (lf 6107553867) (lf 720654009731645454) (lf 6107553867) (lf 6107553867)) (lf 7852564565) (lf 126452763508820)) (node (node (lf 1319057) (lf 1022401787203895308) (lf 1319057) (lf 1319057)) (node (lf 9076798001593970114710) (lf 7674566193072293806102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178773) (lf 131948911951916)) (node (node (lf 8781505959783715651726) (lf 1022424877887946778) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134705812644005) (lf 936836688792485920) (lf 134705812644005) (lf 134705812644005)) (lf 3539291) (lf 95663954706478))) (node (node (node (lf 79791760605869320014184452) (lf 102262635135034) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 14161600707) (lf 140752723689542) (lf 14161600707) (lf 14161600707)) (node (lf 1974385) (lf 7674737351848366751806) (lf 1974385) (lf 1974385)) (lf 1144009971790233646)) (node (node (lf 10256777027746147745798) (lf 1080989262411497556) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1062970472298791052) (lf 140747018305550) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 13872496543863466164312) (lf 119853210615815)) (node (node (lf 1368103) (lf 1022401787338113038) (lf 1368103) (lf 1368103)) (node (lf 1794139) (lf 8117423158830949711894) (lf 1794139) (lf 1794139)) (lf 3211559) (lf 126450682937388)) (node (node (lf 1532083) (lf 1022438072430329888) (lf 1532083) (lf 1532083)) (node (lf 1908841) (lf 8560226086891635212320) (lf 1908841) (lf 1908841)) (lf 3375473) (lf 1035923578652721198)))) (node (node (node (node (lf 286739) (lf 8053702708) (lf 286739) (lf 286739)) (node (lf 11584834534455804051482) (lf 1022425978204897318) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 614443) (lf 1153025969352065062) (lf 614443) (lf 614443)) (lf 3539325)) (node (node (lf 1206973497100812292) (lf 1035930176930496570) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 963880284776317062) (lf 7231862344203410636812) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 958515) (lf 999913479773749318) (lf 958515) (lf 958515)) (lf 1026922978548154426)) (node (node (lf 10805797005) (lf 1144031961552978006) (lf 10805797005) (lf 10805797005)) (node (lf 6107619411) (lf 1153042460416114702) (lf 6107619411) (lf 6107619411)) (lf 141304358887647) (lf 1035953267681312868)) (node (node (lf 12550791339) (lf 124804502355988) (lf 12550791339) (lf 12550791339)) (node (lf 6510321749) (lf 7969714100451206758426) (lf 6510321749) (lf 6510321749)) (lf 3178821) (lf 125351037239340))) (node (node (node (lf 7158066364012550996100) (lf 1144034160575987764) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 69823216705583) (lf 124807320944700) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224444023323630321834) (lf 8117504237917893689392) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 8926117932)) (node (node (lf 2214731789) (lf 119854821228622) (lf 2214731789) (lf 2214731789)) (node (lf 13490512069) (lf 675618013457858574) (lf 13490512069) (lf 13490512069)) (node (lf 1859795) (lf 8560280160873489334360) (lf 1859795) (lf 1859795)) (lf 8926462030)) (node (node (lf 4228128795) (lf 1144040757645852768) (lf 4228128795) (lf 4228128795)) (node (lf 12618104419557713788950) (lf 1153040261795479572) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3211529) (lf 95663149137964)) (node (node (lf 91277957943850287122169870) (lf 1022431474689376278) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 827491) (lf 999920073890824218) (lf 827491) (lf 827491)) (lf 3424599) (lf 95665565106222))) (node (node (node (lf 1368199) (lf 981886979388588090) (lf 1368199) (lf 1368199)) (node (lf 12819243169) (lf 140750239850558) (lf 12819243169) (lf 12819243169)) (node (lf 8523735143) (lf 972891874627551292) (lf 8523735143) (lf 8523735143)) (lf 837765197128482862)) (node (node (lf 1812111379) (lf 119853210615892) (lf 1812111379) (lf 1812111379)) (node (lf 1663115) (lf 8117288046444081840142) (lf 1663115) (lf 1663115)) (lf 8523817079) (lf 9060679764)) (node (node (lf 1351717) (lf 1022413881831981068) (lf 1351717) (lf 1351717)) (node (lf 66526963769431) (lf 1153009475603660822) (lf 66526963769431) (lf 66526963769431)) (lf 3293461) (lf 102260219002924)) (node (node (lf 62125695688749) (lf 1022438072027676698) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003074083391570215076) (lf 140748226265120) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490145) (lf 981880382318870574))) (node (node (node (lf 1646725) (lf 8855401027962940342330) (lf 1646725) (lf 1646725)) (node (lf 55531042054213) (lf 1044959922079203408) (lf 55531042054213) (lf 55531042054213)) (node (lf 13577312605488510795824) (lf 7969930293024530235454) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 9060335668)) (node (node (lf 2214797335) (lf 126451891093588) (lf 2214797335) (lf 2214797335)) (node (lf 44535523106831) (lf 999903580410855438) (lf 44535523106831) (lf 44535523106831)) (lf 2089211) (lf 1080983766396960858)) (node (node (lf 11745419427) (lf 1022413881966198798) (lf 11745419427) (lf 11745419427)) (node (lf 12765561280206010400794) (lf 999906879482658838) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3408175) (lf 117653516222508)) (node (node (lf 12550824083) (lf 1022408385884373028) (lf 12550824083) (lf 12550824083)) (node (lf 66528037642343) (lf 1153040262600785952) (lf 66528037642343) (lf 66528037642343)) (lf 3391859) (lf 8486529190285791756334)))) (node (node (node (node (lf 1204357) (lf 6443139124) (lf 1204357) (lf 1204357)) (node (lf 1126004372998078634) (lf 1044959919260631078) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056429) (lf 999913477626265638) (lf 2056429) (lf 2056429)) (lf 3441023)) (node (node (lf 1171471) (lf 1144016568390189114) (lf 1171471) (lf 1171471)) (node (lf 1035945575395639430) (lf 140746884087820) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811059) (lf 1153042464174211142) (lf 811059) (lf 811059)) (lf 1144016568860000314)) (node (node (lf 14832328845) (lf 119854821277786) (lf 14832328845) (lf 14832328845)) (node (lf 14698569923) (lf 7305631310497920057364) (lf 14698569923) (lf 14698569923)) (lf 9445881521099734106302) (lf 125353386246244)) (node (node (lf 837765199679471754) (lf 1022435872601735188) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14967062742) (lf 1153018271965249562) (lf 14967062742) (lf 14967062742)) (lf 3342661) (lf 1035953265466703916))) (node (node (node (lf 565253) (lf 139646433230900) (lf 565253) (lf 565253)) (node (lf 12819325103) (lf 118753900298300) (lf 12819325103) (lf 12819325103)) (node (lf 7584194605) (lf 1153040263674527792) (lf 7584194605) (lf 7584194605)) (lf 119855693643820)) (node (node (lf 5436088337) (lf 131948912312398) (lf 5436088337) (lf 5436088337)) (node (lf 14027399365) (lf 8117243010447808053262) (lf 14027399365) (lf 14027399365)) (node (lf 2007157) (lf 140753059430504) (lf 2007157) (lf 2007157)) (lf 139646433083399)) (node (node (lf 1812127759) (lf 1144039658134372452) (lf 1812127759) (lf 1812127759)) (node (lf 119311441649815) (lf 693636810013884438) (lf 119311441649815) (lf 119311441649815)) (lf 3326217) (lf 1144009971319816236)) (node (node (lf 105015240155279) (lf 138003608682518) (lf 105015240155279) (lf 105015240155279)) (node (lf 1859779) (lf 7969741125347505913888) (lf 1859779) (lf 1859779)) (lf 3211609) (lf 7896044228741662457902))) (node (node (node (lf 204807) (lf 1080966172667134010) (lf 204807) (lf 204807)) (node (lf 2105521) (lf 124809469526084) (lf 2105521) (lf 2105521)) (node (lf 8523735087) (lf 990910671452045372) (lf 8523735087) (lf 8523735087)) (lf 95666437783598)) (node (node (lf 14161207443) (lf 119854821228628) (lf 14161207443) (lf 14161207443)) (node (lf 15906513093) (lf 8117315068041846112270) (lf 15906513093) (lf 15906513093)) (lf 8523800663) (lf 1026938371845161046)) (node (node (lf 88253503491431971867082756) (lf 1022425976460066828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103972048106303450790821912) (lf 1153018271696814102) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3490079) (lf 1026922976333217836)) (node (node (lf 16174686383) (lf 1022408385615937568) (lf 16174686383) (lf 16174686383)) (node (lf 108203214782563847118798886) (lf 999903581618815008) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424613) (lf 1144009971320127534))) (node (node (node (lf 1006739467) (lf 8486484160886587736122) (lf 1006739467) (lf 1006739467)) (node (lf 11953940565910847266820) (lf 1044959922616074328) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 141303419314353) (lf 8117540274411494113342) (lf 141303419314353) (lf 141303419314353)) (lf 119855693643828)) (node (node (lf 5972959257) (lf 139646433427540) (lf 5972959257) (lf 5972959257)) (node (lf 62128917192783) (lf 1153029266276384782) (lf 62128917192783) (lf 62128917192783)) (lf 208914994790492) (lf 1144034161180262490)) (node (node (lf 1035923583015338118) (lf 1022431474152505358) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122610379350171) (lf 1153030366324899862) (lf 122610379350171) (lf 122610379350171)) (lf 3260721) (lf 131948912214060)) (node (node (lf 93091568025196665124454420) (lf 1022424878559035428) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66527500738601) (lf 140752387833888) (lf 66527500738601) (lf 66527500738601)) (lf 3408249) (lf 1144009971320422446))))) (node (node (node (node (node (lf 90119) (lf 102261024309300) (lf 90119) (lf 90119)) (node (lf 1368215) (lf 124809469263908) (lf 1368215) (lf 1368215)) (node (lf 131957033582792) (lf 8117360117232259432486) (lf 131957033582792) (lf 131957033582792)) (lf 3219847)) (node (node (lf 9597722763) (lf 1035930175722487866) (lf 9597722763) (lf 9597722763)) (node (lf 56630151028807) (lf 127558584352872) (lf 56630151028807) (lf 56630151028807)) (node (lf 8892402629997261095088) (lf 1153042463637340222) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 131950455947316)) (node (node (lf 12550627475) (lf 1080981565830070358) (lf 12550627475) (lf 12550627475)) (node (lf 12396716473473078722576) (lf 8117504219226196017166) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 2089087) (lf 126452897726560)) (node (node (lf 7046766629) (lf 140752723230734) (lf 7046766629) (lf 7046766629)) (node (lf 9224371956933029609626) (lf 1153040261929697302) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391803) (lf 117655797940268))) (node (node (node (lf 1597575) (lf 117654187327540) (lf 1597575) (lf 1597575)) (node (lf 33539064504365) (lf 1022431476434206768) (lf 33539064504365) (lf 33539064504365)) (node (lf 1958091) (lf 140749300006960) (lf 1958091) (lf 1958091)) (lf 95666571690028)) (node (node (lf 95667176464518) (lf 8053751886) (lf 95667176464518) (lf 95667176464518)) (node (lf 7047028807) (lf 999920072951300108) (lf 7047028807) (lf 7047028807)) (node (lf 2007251) (lf 1153040265822011472) (lf 2007251) (lf 2007251)) (lf 9060483150)) (node (node (lf 87971266199692) (lf 9372026973210245202010) (lf 87971266199692) (lf 87971266199692)) (node (lf 51133264076821) (lf 990873288056471572) (lf 51133264076821) (lf 51133264076821)) (lf 17249059056) (lf 131950321795184)) (node (node (lf 90673421238059478307651620) (lf 1022405086409916438) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53332555800609) (lf 7674701303260138422298) (lf 53332555800609) (lf 53332555800609)) (lf 3457359) (lf 126451891093548))) (node (node (node (lf 1105927) (lf 1080990361923141684) (lf 1105927) (lf 1105927)) (node (lf 12819325103) (lf 17181728828) (lf 12819325103) (lf 12819325103)) (node (lf 1974509) (lf 936853181466918972) (lf 1974509) (lf 1974509)) (lf 131948911886343)) (node (node (lf 14026940559) (lf 131949449314382) (lf 14026940559) (lf 14026940559)) (node (lf 15638143177) (lf 7969687072256372719630) (lf 15638143177) (lf 15638143177)) (lf 958565) (lf 6443139079)) (node (node (lf 1318945) (lf 1022395190134030348) (lf 1318945) (lf 1318945)) (node (lf 8191327264458147414166) (lf 720658407778156566) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293453) (lf 119852807651372)) (node (node (lf 7010555477762724118670) (lf 1022408385213284378) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 107598678076773038304280612) (lf 999895885037305888) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440987) (lf 837765196256067630))) (node (node (node (lf 335897) (lf 102261024522298) (lf 335897) (lf 335897)) (node (lf 13356277955) (lf 1022438074980466758) (lf 13356277955) (lf 13356277955)) (node (lf 17114718439) (lf 17181687868) (lf 17114718439) (lf 17114718439)) (lf 1080959577141149742)) (node (node (lf 10182836929063844724740) (lf 8053850196) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1062970472298791108) (lf 855761998687207438) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 16577781975) (lf 117655797940231)) (node (node (lf 125355399856260) (lf 140752723214348) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564376776) (lf 140747555176470) (lf 14564376776) (lf 14564376776)) (lf 3260709) (lf 5637783596)) (node (node (lf 3557187619) (lf 1022425977802244128) (lf 3557187619) (lf 3557187619)) (node (lf 9076870068535266394278) (lf 1153030366995988512) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359083) (lf 981880384332185646)))) (node (node (node (node (lf 155659) (lf 119852807864372) (lf 155659) (lf 155659)) (node (lf 34638710399003) (lf 124805710315558) (lf 34638710399003) (lf 34638710399003)) (node (lf 892971) (lf 140748628918310) (lf 892971) (lf 892971)) (lf 3441021)) (node (node (lf 13624270987) (lf 1026922977675739194) (lf 13624270987) (lf 13624270987)) (node (lf 98531217821732469624815622) (lf 666609714691473420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 974965) (lf 1153040265016705092) (lf 974965) (lf 974965)) (lf 102263641718842)) (node (node (lf 14698373275) (lf 1035945570093285462) (lf 14698373275) (lf 14698373275)) (node (lf 1728595) (lf 999917874062229518) (lf 1728595) (lf 1728595)) (lf 210015244632126) (lf 139646903238752)) (node (node (lf 3959791659) (lf 1022407285298987028) (lf 3959791659) (lf 3959791659)) (node (lf 53332555817045) (lf 140752387751958) (lf 53332555817045) (lf 53332555817045)) (lf 3309885) (lf 1080983764853276716))) (node (node (node (lf 1335443) (lf 119853210615860) (lf 1335443) (lf 1335443)) (node (lf 1423171021246464044) (lf 140749300326448) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 2056395) (lf 1153029268558086192) (lf 2056395) (lf 2056395)) (lf 9060122668)) (node (node (lf 2214731791) (lf 117655797940302) (lf 2214731791) (lf 2214731791)) (node (lf 5973352521) (lf 1153002877996924942) (lf 5973352521) (lf 5973352521)) (node (lf 2023603) (lf 140752388227152) (lf 2023603) (lf 2023603)) (lf 126452897726542)) (node (node (lf 120957017686156) (lf 1144039658134208608) (lf 120957017686156) (lf 120957017686156)) (node (lf 1761367) (lf 1153025968144105492) (lf 1761367) (lf 1761367)) (lf 3514795) (lf 139647037456504)) (node (node (lf 26941189316623) (lf 124804636573718) (lf 26941189316623) (lf 26941189316623)) (node (lf 1585320401323098144) (lf 999917874867535898) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3342673) (lf 139646433427500))) (node (node (node (lf 581639) (lf 1144046255204073524) (lf 581639) (lf 581639)) (node (lf 1564849) (lf 972881979761164350) (lf 1564849) (lf 1564849)) (node (lf 8523751535) (lf 990899676335603772) (lf 8523751535) (lf 8523751535)) (lf 139646903238700)) (node (node (lf 7674638256168252850316) (lf 1080981565829988436) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 5302214667) (lf 7010483402019495477262) (lf 5302214667) (lf 5302214667)) (lf 7852564533) (lf 131950321729620)) (node (node (lf 2617548835) (lf 1022405085738827788) (lf 2617548835) (lf 2617548835)) (node (lf 1777753) (lf 7969714098252183502870) (lf 1777753) (lf 1777753)) (lf 3195157) (lf 8053489708)) (node (node (lf 8781505959783715618958) (lf 1022425977399590938) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128108474179749) (lf 972865486348320800) (lf 128108474179749) (lf 128108474179749)) (lf 3318163) (lf 1035923578652573742))) (node (node (node (lf 1187975) (lf 1144016568389894202) (lf 1187975) (lf 1187975)) (node (lf 8338874188302428700867) (lf 1022435876628267088) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454063665) (lf 8117459209618201296958) (lf 62129454063665) (lf 62129454063665)) (lf 1144009971924451374)) (node (node (lf 14429642899) (lf 125352379449428) (lf 14429642899) (lf 14429642899)) (node (lf 1062970471896088716) (lf 7674701296663068655630) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 1693419988264583272) (lf 119855827910746)) (node (node (lf 10846892702916925472774) (lf 1022405085873045518) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1558296054712647754) (lf 999903580947726358) (lf 1558296054712647754) (lf 1558296054712647754)) (lf 3309863) (lf 131948912164908)) (node (node (lf 1466531) (lf 124809469231136) (lf 1466531) (lf 1466531)) (node (lf 62129454243941) (lf 1153035864554209312) (lf 62129454243941) (lf 62129454243941)) (lf 3408241) (lf 1080959575597514798)))) (node (node (node (node (lf 548883) (lf 139646433083444) (lf 548883) (lf 548883)) (node (lf 11584834534455803985946) (lf 1022431475763118118) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 13355938164704931299370) (lf 999907980068044838) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3359103)) (node (node (lf 1206988890464952324) (lf 9371981919621785370682) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 1035937878814244998) (lf 1153011673955860492) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974931) (lf 999917877820325958) (lf 974931) (lf 974931)) (lf 1080966174076698682)) (node (node (lf 14832378011) (lf 1026940568519573594) (lf 14832378011) (lf 14832378011)) (node (lf 14698602707) (lf 140752387686414) (lf 14698602707) (lf 14698602707)) (lf 141304358756543) (lf 1080989263820882020)) (node (node (lf 11745452171) (lf 1022424877485293588) (lf 11745452171) (lf 11745452171)) (node (lf 1810651) (lf 999887088541499418) (lf 1810651) (lf 1810651)) (lf 3195205) (lf 131948912312364))) (node (node (node (lf 106501) (lf 126450683084852) (lf 106501) (lf 106501)) (node (lf 8523341883) (lf 124807723647036) (lf 8523341883) (lf 8523341883)) (node (lf 1941613) (lf 1153035865627951152) (lf 1941613) (lf 1941613)) (lf 9060335660)) (node (node (lf 3288473613) (lf 1144034160575987790) (lf 3288473613) (lf 3288473613)) (node (lf 14027399367) (lf 7010438366023221690382) (lf 14027399367) (lf 14027399367)) (node (lf 1859763) (lf 1153042465382170712) (lf 1859763) (lf 1859763)) (lf 9060679758)) (node (node (lf 2214780943) (lf 139646433427552) (lf 2214780943) (lf 2214780943)) (node (lf 119311441748119) (lf 1153042460818767892) (lf 119311441748119) (lf 119311441748119)) (lf 3227913) (lf 1026916379263352876)) (node (node (lf 91277957943849737030778894) (lf 1022435872735952918) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 843875) (lf 1153042461221421082) (lf 843875) (lf 843875)) (lf 3473751) (lf 1144009971319865390))) (node (node (node (lf 1630343) (lf 102261024473146) (lf 1630343) (lf 1630343)) (node (lf 17248542897) (lf 1022425980218163268) (lf 17248542897) (lf 17248542897)) (node (lf 7449927759) (lf 990906273405468732) (lf 7449927759) (lf 7449927759)) (lf 837765197262700590)) (node (node (lf 10134659219) (lf 1026940568519524436) (lf 10134659219) (lf 10134659219)) (node (lf 14698504387) (lf 999887087736193038) (lf 14698504387) (lf 14698504387)) (lf 8121147495) (lf 139646903238740)) (node (node (lf 29140078338083) (lf 124803965485068) (lf 29140078338083) (lf 29140078338083)) (node (lf 66526963769429) (lf 999889287296352278) (lf 66526963769429) (lf 66526963769429)) (lf 3326229) (lf 963872580610506796)) (node (node (lf 11215841098488869093392) (lf 1044959918455324698) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1892455) (lf 7674701306558673305632) (lf 1892455) (lf 1892455)) (lf 3514795) (lf 95663954755630))) (node (node (node (lf 1646737) (lf 963872582892437562) (lf 1646737) (lf 1646737)) (node (lf 11953868501719538221060) (lf 140752723771472) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132507192074417) (lf 8117504245614475083838) (lf 132507192074417) (lf 132507192074417)) (lf 8926167092)) (node (node (lf 5972893719) (lf 1144040757645852756) (lf 5972893719) (lf 5972893719)) (node (lf 12322920481182758551622) (lf 8560145012202737745934) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2056411) (lf 119855693889626)) (node (node (lf 127005338427555) (lf 124804099702798) (lf 127005338427555) (lf 127005338427555)) (node (lf 1558295504352788506) (lf 7674737329858134196246) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440943) (lf 119852807913516)) (node (node (lf 33538661720085) (lf 1022413883442593828) (lf 33538661720085) (lf 33538661720085)) (node (lf 66527500755017) (lf 999920074293477408) (lf 66527500755017) (lf 66527500755017)) (lf 3424627) (lf 8855473078959908634670)))) (node (node (node (node (lf 1597573) (lf 125351037141044) (lf 1597573) (lf 1597573)) (node (lf 1126004372998078618) (lf 140752723427366) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1941707) (lf 1153035864956862502) (lf 1941707) (lf 1941707)) (lf 3473791)) (node (node (lf 5301985295) (lf 117653516222542) (lf 5301985295) (lf 5301985295)) (node (lf 1646665) (lf 999903580276637708) (lf 1646665) (lf 1646665)) (node (lf 679987) (lf 140752388145222) (lf 679987) (lf 679987)) (lf 8926167118)) (node (node (lf 10805747853) (lf 1144034160576036954) (lf 10805747853) (lf 10805747853)) (node (lf 14698569875) (lf 7674566191972782178324) (lf 14698569875) (lf 14698569875)) (lf 9445881521099733975230) (lf 1080990363332509798)) (node (node (lf 33538393350181) (lf 1022438071625023508) (lf 33538393350181) (lf 33538393350181)) (node (lf 139652943790294) (lf 855768595756974106) (lf 139652943790294) (lf 139652943790294)) (lf 3162439) (lf 1080989262411497516))) (node (node (node (lf 1155205) (lf 1035953265466703924) (lf 1155205) (lf 1155205)) (node (lf 17114325179) (lf 124809065988156) (lf 17114325179) (lf 17114325179)) (node (lf 893029) (lf 999920075367219248) (lf 893029) (lf 893029)) (lf 9060483116)) (node (node (lf 5436219409) (lf 8053850190) (lf 5436219409) (lf 5436219409)) (node (lf 14564270277) (lf 999881590177972238) (lf 14564270277) (lf 14564270277)) (lf 991349) (lf 139647037456462)) (node (node (lf 4228079639) (lf 1080990362460094566) (lf 4228079639) (lf 4228079639)) (node (lf 122609976631447) (lf 7010456384819777716246) (lf 122609976631447) (lf 122609976631447)) (lf 3178765) (lf 102258474123308)) (node (node (lf 131403519221903) (lf 1044959918186889238) (lf 131403519221903) (lf 131403519221903)) (node (lf 1859747) (lf 999890387479085088) (lf 1859747) (lf 1859747)) (lf 3227993) (lf 8043618181331607306286))) (node (node (node (lf 335879) (lf 102262635085882) (lf 335879) (lf 335879)) (node (lf 2105505) (lf 1044959921273897028) (lf 2105505) (lf 2105505)) (node (lf 7449731119) (lf 122060286918716) (lf 7449731119) (lf 7449731119)) (lf 981880385204600878)) (node (node (lf 12013756563) (lf 1144034160575987796) (lf 12013756563) (lf 12013756563)) (node (lf 14027366541) (lf 1153012773601722382) (lf 14027366541) (lf 14027366541)) (lf 7986798679) (lf 1035945571099918422)) (node (node (lf 88255274414894044026257412) (lf 1022431474018287628) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103972048137830297584074776) (lf 855766396733718550) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3211553) (lf 1035930175722176556)) (node (node (lf 16174686353) (lf 1022413883174158368) (lf 16174686353) (lf 16174686353)) (node (lf 108203214782563297027211302) (lf 1153025968949411872) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457381) (lf 963865984212058158))) (node (node (node (lf 1812045835) (lf 8855419042361449857082) (lf 1812045835) (lf 1812045835)) (node (lf 13490495683) (lf 140752723837016) (lf 13490495683) (lf 13490495683)) (node (lf 132506789224625) (lf 999917877283455038) (lf 132506789224625) (lf 132506789224625)) (lf 8926265396)) (node (node (lf 1269787) (lf 981902372954128470) (lf 1269787) (lf 1269787)) (node (lf 62128917192777) (lf 7674737325460087685134) (lf 62128917192777) (lf 62128917192777)) (lf 208914994790460) (lf 125353251864672)) (node (node (lf 2751782949) (lf 1022435872199081998) (lf 2751782949) (lf 2751782949)) (node (lf 122610245066907) (lf 8117504223624242528278) (lf 122610245066907) (lf 122610245066907)) (lf 3309873) (lf 8053751852)) (node (node (lf 1466535) (lf 1022425978070679588) (lf 1466535) (lf 1466535)) (node (lf 132506789404901) (lf 1153018272636338212) (lf 132506789404901) (lf 132506789404901)) (lf 3424633) (lf 102259816349748))))) (node (node (node (node (node (lf 155655) (lf 1080966172666970164) (lf 155655) (lf 155655)) (node (lf 2023575) (lf 1044959919126413348) (lf 2023575) (lf 2023575)) (node (lf 131957033566408) (lf 999895885439959078) (lf 131957033566408) (lf 131957033566408)) (lf 3375485)) (node (node (lf 10403029131) (lf 1080966172667281466) (lf 10403029131) (lf 10403029131)) (node (lf 56630687899719) (lf 17181728990) (lf 56630687899719) (lf 56630687899719)) (node (lf 9445818464107209818288) (lf 140752388079678) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 8926462004)) (node (node (lf 14698111123) (lf 117655798022230) (lf 14698111123) (lf 14698111123)) (node (lf 16174948553) (lf 999913476015652878) (lf 16174948553) (lf 16174948553)) (lf 210015244697710) (lf 131948912312327)) (node (node (lf 7046832169) (lf 1022399588717477908) (lf 7046832169) (lf 7046832169)) (node (lf 9224362949183415074970) (lf 999920073622388758) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473723) (lf 1144031961552699436))) (node (node (node (lf 1204363) (lf 1080981565829988404) (lf 1204363) (lf 1204363)) (node (lf 4094124085) (lf 1022435874480783408) (lf 4094124085) (lf 4094124085)) (node (lf 1958059) (lf 8117423173124600873008) (lf 1958059) (lf 1958059)) (lf 3490021381)) (node (node (lf 95667109314694) (lf 139646433132622) (lf 95667109314694) (lf 95667109314694)) (node (lf 5436416069) (lf 140752387670028) (lf 5436416069) (lf 5436416069)) (node (lf 2007219) (lf 999920077514702928) (lf 2007219) (lf 2007219)) (lf 125353251864654)) (node (node (lf 120957017735316) (lf 1144034160576233562) (lf 120957017735316) (lf 120957017735316)) (node (lf 48933972254741) (lf 122055723286548) (lf 48933972254741) (lf 48933972254741)) (lf 3227907) (lf 131950456012912)) (node (node (lf 90673421238057828838834188) (lf 1022407285433204758) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53332555735073) (lf 7969849208440028119066) (lf 53332555735073) (lf 53332555735073)) (lf 3211601) (lf 1144040757645852716))) (node (node (node (lf 122887) (lf 126451891093556) (lf 122887) (lf 122887)) (node (lf 17114325179) (lf 17181925436) (lf 17114325179) (lf 17114325179)) (node (lf 1941733) (lf 122058541875260) (lf 1941733) (lf 1941733)) (lf 131950455947308)) (node (node (lf 14026940557) (lf 981902372551442516) (lf 14026940557) (lf 14026940557)) (node (lf 8560262142083443769540) (lf 999883789201260558) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 958549) (lf 9060483156)) (node (node (lf 6509830169) (lf 1022398488668962828) (lf 6509830169) (lf 6509830169)) (node (lf 9076770979996205891734) (lf 7010483406417541988374) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326221) (lf 6442876972)) (node (node (lf 8781505959783715651750) (lf 1022413882771505178) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 107598678076771388835266596) (lf 1153018272367902752) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473755) (lf 9371783754641110941742))) (node (node (node (lf 598041) (lf 1035930175722389562) (lf 598041) (lf 598041)) (node (lf 14161584323) (lf 124809469542470) (lf 14161584323) (lf 14161584323)) (node (lf 16040911023) (lf 140753058463804) (lf 16040911023) (lf 16040911023)) (lf 95666438078510)) (node (node (lf 10182981044251920580612) (lf 139646433230932) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 990906280788394124) (lf 990869989521588238) (lf 990906280788394124) (lf 990906280788394124)) (lf 2023655) (lf 117656804851798)) (node (node (lf 125355399856260) (lf 1022398488803180558) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564376776) (lf 7674701301061115166742) (lf 14564376776) (lf 14564376776)) (lf 3309861) (lf 119852807864364)) (node (node (lf 3959840803) (lf 1022431475360464928) (lf 3959840803) (lf 3959840803)) (node (lf 8781695141208057757862) (lf 8117504229121800667168) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457387) (lf 9371927869829187059758)))) (node (node (node (node (lf 286731) (lf 6443089972) (lf 286731) (lf 286731)) (node (lf 34638576115739) (lf 1022421580158320678) (lf 34638576115739) (lf 34638576115739)) (node (lf 909387) (lf 8117423167627042734118) (lf 909387) (lf 909387)) (lf 3473789)) (node (node (lf 13624369291) (lf 9371972912422530613306) (lf 13624369291) (lf 13624369291)) (node (lf 118210990497987) (lf 999881590043754508) (lf 118210990497987) (lf 118210990497987)) (node (lf 958563) (lf 1153042464039993412) (lf 958563) (lf 958563)) (lf 102263641767994)) (node (node (lf 981886983751221386) (lf 1080981566367072342) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5839167571) (lf 1153040261392826382) (lf 5839167571) (lf 5839167571)) (lf 1720444884563640382) (lf 139647037456480)) (node (node (lf 3959808043) (lf 1022408384810631188) (lf 3959808043) (lf 3959808043)) (node (lf 6510321755) (lf 720660606801412122) (lf 6510321755) (lf 6510321755)) (lf 3350935) (lf 119854821228588))) (node (node (node (lf 1597587) (lf 1080983764853276724) (lf 1597587) (lf 1597587)) (node (lf 1564735) (lf 140752723509296) (lf 1564735) (lf 1564735)) (node (lf 2056363) (lf 1153030368069730352) (lf 2056363) (lf 2056363)) (lf 102263507337260)) (node (node (lf 3288473615) (lf 119853210615886) (lf 3288473615) (lf 3288473615)) (node (lf 7047094345) (lf 5682272792713718054926) (lf 7047094345) (lf 7047094345)) (node (lf 2056419) (lf 1153049061915164752) (lf 2056419) (lf 2056419)) (lf 131950321729614)) (node (node (lf 2214813719) (lf 1080990361923141728) (lf 2214813719) (lf 2214813719)) (node (lf 48934106488855) (lf 1153029266679037972) (lf 48934106488855) (lf 48934106488855)) (lf 3383707) (lf 95661001654316)) (node (node (lf 34637904994319) (lf 1022424877619511318) (lf 34637904994319) (lf 34637904994319)) (node (lf 1585320401323032608) (lf 8560262112390119358490) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3424597) (lf 837765192095268910))) (node (node (node (lf 1171591) (lf 139646433427508) (lf 1171591) (lf 1171591)) (node (lf 1564833) (lf 1022435875420307518) (lf 1564833) (lf 1564833)) (node (lf 7584211023) (lf 140750642249788) (lf 7584211023) (lf 7584211023)) (lf 139647037456428)) (node (node (lf 1204243) (lf 117655797940308) (lf 1204243) (lf 1204243)) (node (lf 1663171) (lf 7674566188674247294990) (lf 1663171) (lf 1663171)) (lf 7852433461) (lf 131950455947348)) (node (node (lf 11208532131) (lf 1022407284762116108) (lf 11208532131) (lf 11208532131)) (node (lf 53332287348821) (lf 8117288050842128351254) (lf 53332287348821) (lf 53332287348821)) (lf 3227925) (lf 139646432870444)) (node (node (lf 8781505959233624260750) (lf 1022431474957811738) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705543946405) (lf 990879885126238240) (lf 134705543946405) (lf 134705543946405)) (lf 3375457) (lf 1080959575597367342))) (node (node (node (lf 1646727) (lf 963872581281824826) (lf 1646727) (lf 1646727)) (node (lf 1613893) (lf 1022438075651555408) (lf 1613893) (lf 1613893)) (node (lf 13577312605488510992464) (lf 999907981678657598) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 102263507337268)) (node (node (lf 117657878806662) (lf 1144039658134208596) (lf 117657878806662) (lf 117657878806662)) (node (lf 1062970472298741900) (lf 7969849201842958352398) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 1693419988264583256) (lf 1026940570734198874)) (node (node (lf 10847144904496058220550) (lf 1022407284896333838) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1558296054712647706) (lf 1153025968278323222) (lf 1558296054712647706) (lf 1558296054712647706)) (lf 3457325) (lf 8053702700)) (node (node (lf 1466515) (lf 1044959918857977888) (lf 1466515) (lf 1466515)) (node (lf 66527500755045) (lf 999917875270189088) (lf 66527500755045) (lf 66527500755045)) (lf 3457393) (lf 95665565466670)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117653516222516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11584825526706189451290) (lf 1022435873809694758) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1958125) (lf 1153030367398641702) (lf 1958125) (lf 1958125)) (lf 3383707)) (node (node (lf 1155211) (lf 1080966173204283450) (lf 1155211) (lf 1155211)) (node (lf 8486466154191170060422) (lf 999890386136907788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 974899) (lf 1153040265150922822) (lf 974899) (lf 974899)) (lf 1080966174210916410)) (node (node (lf 10403094669) (lf 1035947767908532314) (lf 10403094669) (lf 10403094669)) (node (lf 14430134467) (lf 1153049057485979662) (lf 14430134467) (lf 14430134467)) (lf 140203773386943) (lf 1080989263955099748)) (node (node (lf 12550758563) (lf 1022425976996937748) (lf 12550758563) (lf 12550758563)) (node (lf 140202699612375) (lf 1153009475872096282) (lf 140202699612375) (lf 140202699612375)) (lf 3227973) (lf 8053850156))) (node (node (node (lf 172037) (lf 131948912312372) (lf 172037) (lf 172037)) (node (lf 8523341871) (lf 124807857881148) (lf 8523341871) (lf 8523341871)) (node (lf 7584194661) (lf 8117540266714912718896) (lf 7584194661) (lf 7584194661)) (lf 8926167084)) (node (node (lf 5435957261) (lf 125351037239374) (lf 5435957261) (lf 5435957261)) (node (lf 14564270279) (lf 7674521152677973508110) (lf 14564270279) (lf 14564270279)) (node (lf 1728691) (lf 140752388292696) (lf 1728691) (lf 1728691)) (lf 139646433083397)) (node (node (lf 4228128791) (lf 9371981942711529554020) (lf 4228128791) (lf 4228128791)) (node (lf 122610110881991) (lf 140752387735572) (lf 122610110881991) (lf 122610110881991)) (lf 3260681) (lf 1080959575597105196)) (node (node (lf 97318524510351) (lf 1022438071759241238) (lf 97318524510351) (lf 97318524510351)) (node (lf 1876195) (lf 140752387784730) (lf 1876195) (lf 1876195)) (lf 3490135) (lf 837765193437495342))) (node (node (node (lf 57349) (lf 1026922976333381690) (lf 57349) (lf 57349)) (node (lf 17248542881) (lf 1022431477776384068) (lf 17248542881) (lf 17248542881)) (node (lf 7449927727) (lf 122059749982268) (lf 7449927727) (lf 7449927727)) (lf 95666437734446)) (node (node (lf 10403094675) (lf 1035947767908483156) (lf 10403094675) (lf 10403094675)) (node (lf 14698504331) (lf 1153009475066789902) (lf 14698504331) (lf 14698504331)) (lf 8121147479) (lf 139647037456468)) (node (node (lf 55528357437477) (lf 1022421578413490188) (lf 55528357437477) (lf 55528357437477)) (node (lf 53332287332377) (lf 999890386807996438) (lf 53332287332377) (lf 53332287332377)) (lf 3211543) (lf 981886979388424236)) (node (node (lf 11216124826914795094032) (lf 140752723329050) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 57731273252903) (lf 7969849211738563002400) (lf 57731273252903) (lf 57731273252903)) (lf 3375461) (lf 1080959575597416494))) (node (node (node (lf 109960827551876) (lf 9371909862027747311674) (lf 109960827551876) (lf 109960827551876)) (node (lf 11953940559313576148996) (lf 1022438076188426328) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132507057856689) (lf 999913479236878398) (lf 132507057856689) (lf 132507057856689)) (lf 9060384820)) (node (node (lf 2214797333) (lf 131949449314388) (lf 2214797333) (lf 2214797333)) (node (lf 12322920481182758551566) (lf 1153025967741452302) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2056379) (lf 119855828107354)) (node (node (lf 15503515811) (lf 1022424877082640398) (lf 15503515811) (lf 15503515811)) (node (lf 122610379350227) (lf 8117459187627968741398) (lf 122610379350227) (lf 122610379350227)) (lf 3457327) (lf 6443139116)) (node (node (lf 11363716799950764785700) (lf 124805576097828) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 66527500754985) (lf 8560280130087163756576) (lf 66527500754985) (lf 66527500754985)) (lf 3252619) (lf 1080959576134516782)))) (node (node (node (node (lf 1138823) (lf 131948912214068) (lf 1138823) (lf 1138823)) (node (lf 1126004372998013082) (lf 124806381404208) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1941675) (lf 999917875672842278) (lf 1941675) (lf 1941675)) (lf 3506559)) (node (node (lf 81605370723237347941498886) (lf 119852807913550) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4899528773) (lf 1153025967607234572) (lf 4899528773) (lf 4899528773)) (node (lf 13651122103079349665842) (lf 1153049061244076102) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 9060384846)) (node (node (lf 14832378005) (lf 8855464095949909688410) (lf 14832378005) (lf 14832378005)) (node (lf 48933972369429) (lf 1153018271562596372) (lf 48933972369429) (lf 48933972369429)) (lf 9445881521099197104318) (lf 1080990363466727526)) (node (node (lf 26941055082509) (lf 1044959918052671508) (lf 26941055082509) (lf 26941055082509)) (node (lf 17047478490) (lf 972862187813437466) (lf 17047478490) (lf 17047478490)) (lf 3211591) (lf 125352379449388))) (node (node (node (lf 1220741) (lf 1080989262411497524) (lf 1220741) (lf 1220741)) (node (lf 1564847) (lf 124809334456380) (lf 1564847) (lf 1564847)) (node (lf 7315693613) (lf 1153042462697816112) (lf 7315693613) (lf 7315693613)) (lf 125351036813319)) (node (node (lf 9731956877) (lf 139646433230926) (lf 9731956877) (lf 9731956877)) (node (lf 15638012101) (lf 1153003977508569102) (lf 15638012101) (lf 15638012101)) (lf 8121131109) (lf 117656804573268)) (node (node (lf 4228079631) (lf 9372026979807314968678) (lf 4228079631) (lf 4228079631)) (node (lf 122609976533143) (lf 7969687076654419230742) (lf 122609976533143) (lf 122609976533143)) (lf 3195149) (lf 5234917420)) (node (node (lf 96218744414351) (lf 140752723296278) (lf 96218744414351) (lf 96218744414351)) (node (lf 1876069) (lf 7674638256163890004000) (lf 1876069) (lf 1876069)) (lf 3277145) (lf 837765194645454894))) (node (node (node (lf 204817) (lf 1144016568389845050) (lf 204817) (lf 204817)) (node (lf 17248428193) (lf 140752723673156) (lf 17248428193) (lf 17248428193)) (node (lf 16175194343) (lf 140751984590908) (lf 16175194343) (lf 16175194343)) (lf 95666572099630)) (node (node (lf 14161240211) (lf 125351037239380) (lf 14161240211) (lf 14161240211)) (node (lf 14832771213) (lf 8117360104038119899150) (lf 14832771213) (lf 14832771213)) (lf 17114783975) (lf 1080981567373705302)) (node (node (lf 88255274414894044227608580) (lf 1022435872064864268) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 103972048137830297449857048) (lf 936831191234347030) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3244321) (lf 1080966172666970156)) (node (node (lf 131953275027600) (lf 124805307662368) (lf 131953275027600) (lf 131953275027600)) (node (lf 128108608413863) (lf 7674728328156437577760) (lf 128108608413863) (lf 128108608413863)) (lf 3359079) (lf 963865985822670894))) (node (node (node (lf 2885787659) (lf 981886981401952314) (lf 2885787659) (lf 2885787659)) (node (lf 15369543875) (lf 124809469722716) (lf 15369543875) (lf 15369543875)) (node (lf 141303419117745) (lf 8560262132181328658494) (lf 141303419117745) (lf 141303419117745)) (lf 9060483124)) (node (node (lf 6107127827) (lf 8855419057754612645974) (lf 6107127827) (lf 6107127827)) (node (lf 12396644407632502259728) (lf 999907978457432078) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 208914994659388) (lf 125351037239303)) (node (node (lf 3288670247) (lf 1022438071222370318) (lf 3288670247) (lf 3288670247)) (node (lf 122610245001371) (lf 999913476552523798) (lf 122610245001371) (lf 122610245001371)) (lf 3424565) (lf 139646433132588)) (node (node (lf 1466519) (lf 1022431475628900388) (lf 1466519) (lf 1466519)) (node (lf 131957033582820) (lf 140748494700580) (lf 131957033582820) (lf 131957033582820)) (lf 3449251) (lf 102260219002932))))) (node (node (node (node (node (lf 286727) (lf 102262634922036) (lf 286727) (lf 286727)) (node (lf 1107989973884518550) (lf 140752723410980) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 909421) (lf 1153018272770555942) (lf 909421) (lf 909421)) (lf 3391869)) (node (node (lf 10403045515) (lf 102262635233338) (lf 10403045515) (lf 10403045515)) (node (lf 56630687948871) (lf 140753059471464) (lf 56630687948871) (lf 56630687948871)) (node (lf 9445818464106941382832) (lf 1153049060707205182) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 9060679732)) (node (node (lf 12550627467) (lf 1144031961552781398) (lf 12550627467) (lf 12550627467)) (node (lf 16174948497) (lf 1153035863346249742) (lf 16174948497) (lf 16174948497)) (lf 1720444884563640382) (lf 131950455947360)) (node (node (lf 1400875) (lf 1022401787740766228) (lf 1400875) (lf 1400875)) (node (lf 9224371956382669815962) (lf 1153042460952985622) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3506491) (lf 119853210615852))) (node (node (node (lf 1335435) (lf 117655797940276) (lf 1335435) (lf 1335435)) (node (lf 4094124077) (lf 1022438073504071728) (lf 4094124077) (lf 4094124077)) (node (lf 1859787) (lf 999903582692556848) (lf 1859787) (lf 1859787)) (lf 8925904940)) (node (node (lf 1187857) (lf 981902372551442510) (lf 1187857) (lf 1187857)) (node (lf 5973286981) (lf 5903624714399380570126) (lf 5973286981) (lf 5973286981)) (node (lf 2023651) (lf 8560280156475442823248) (lf 2023651) (lf 2023651)) (lf 125353386082382)) (node (node (lf 120957017735308) (lf 1035953265466703968) (lf 120957017735308) (lf 120957017735308)) (node (lf 51132995510293) (lf 140747420958740) (lf 51132995510293) (lf 51132995510293)) (lf 3293443) (lf 1144046255673950320)) (node (node (lf 1433647) (lf 1022408384944848918) (lf 1433647) (lf 1433647)) (node (lf 53332287299617) (lf 999903581216161818) (lf 53332287299617) (lf 53332287299617)) (lf 3244369) (lf 131949449314348))) (node (node (node (lf 188423) (lf 1144040757645852724) (lf 188423) (lf 188423)) (node (lf 140200551866543) (lf 1022424880303865918) (lf 140200551866543) (lf 140200551866543)) (node (lf 1957999) (lf 140750239547452) (lf 1957999) (lf 1957999)) (lf 8926461996)) (node (node (lf 14027071633) (lf 117654187327572) (lf 14027071633) (lf 14027071633)) (node (lf 5302214723) (lf 1153006176531857422) (lf 5302214723) (lf 5302214723)) (lf 958517) (lf 125353386082388)) (node (node (lf 1297089471455625232) (lf 1022399588180606988) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 9076798002144061472918) (lf 7305631311597431685142) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162383) (lf 125351036878892)) (node (node (lf 8781442908838841073806) (lf 124804905009178) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134705812644037) (lf 855771894291857440) (lf 134705812644037) (lf 134705812644037)) (lf 3490139) (lf 981880382318821422))) (node (node (node (lf 598057) (lf 1080966172667183162) (lf 598057) (lf 598057)) (node (lf 13624729795) (lf 1044959921408114758) (lf 13624729795) (lf 13624729795)) (node (lf 17114718383) (lf 999906882167013438) (lf 17114718383) (lf 17114718383)) (lf 95666572296238)) (node (node (lf 10000416900) (lf 1035953265466703956) (lf 10000416900) (lf 10000416900)) (node (lf 1062963874826322060) (lf 122055320633358) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 2023639) (lf 119855693693018)) (node (node (lf 15302172804) (lf 1022399588314824718) (lf 15302172804) (lf 15302172804)) (node (lf 1777864) (lf 7969849206241004863510) (lf 1777864) (lf 1777864)) (lf 3162407) (lf 125351037091884)) (node (node (lf 3959840787) (lf 1022435873407041568) (lf 3959840787) (lf 3959840787)) (node (lf 9076870067985174806694) (lf 999913477223612448) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391) (lf 1026916379263762478)))) (node (node (node (node (lf 548875) (lf 131948912164916) (lf 548875) (lf 548875)) (node (lf 11584834534455804051498) (lf 1022424878693253158) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 909355) (lf 999903582021468198) (lf 909355) (lf 909355)) (lf 3506557)) (node (node (lf 9887652990688889487364) (lf 8855473085556978401338) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 127008023044291) (lf 999887087601975308) (lf 127008023044291) (lf 127008023044291)) (node (lf 958547) (lf 140752388128836) (lf 958547) (lf 958547)) (lf 102261024309255)) (node (node (lf 10805797013) (lf 9372026971011221946454) (lf 10805797013) (lf 10805797013)) (node (lf 6107603027) (lf 999920073085517838) (lf 6107603027) (lf 6107603027)) (lf 141304358953183) (lf 1035953267547095140)) (node (node (lf 11745452195) (lf 1022413882368851988) (lf 11745452195) (lf 11745452195)) (node (lf 6241869909) (lf 7010483408616565243930) (lf 6241869909) (lf 6241869909)) (lf 3547567) (lf 1144034160575987756))) (node (node (node (lf 1597603) (lf 119854821228596) (lf 1597603) (lf 1597603)) (node (lf 4228341807) (lf 140754334122032) (lf 4228341807) (lf 4228341807)) (node (lf 1663147) (lf 7969930285327948841008) (lf 1663147) (lf 1663147)) (lf 102263641554988)) (node (node (lf 5435957263) (lf 1035947767908483150) (lf 5435957263) (lf 5435957263)) (node (lf 7047159881) (lf 5903633721598635327502) (lf 7047159881) (lf 7047159881)) (node (lf 2056371) (lf 999920078051573848) (lf 2056371) (lf 2056371)) (lf 131950455947342)) (node (node (lf 2214813711) (lf 126451891093600) (lf 2214813711) (lf 2214813711)) (node (lf 12618104419557713788998) (lf 8560262109091584475156) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3178761) (lf 837765192095219756)) (node (node (lf 34637770711055) (lf 1022425977131155478) (lf 34637770711055) (lf 34637770711055)) (node (lf 1859683) (lf 1153040262198132762) (lf 1859683) (lf 1859683)) (lf 3408215) (lf 95663954493486))) (node (node (node (lf 1237127) (lf 102260219166778) (lf 1237127) (lf 1237127)) (node (lf 2105535) (lf 1044959920871243838) (lf 2105535) (lf 2105535)) (node (lf 7584210991) (lf 140750776483900) (lf 7584210991) (lf 7584210991)) (lf 95666437521454)) (node (node (lf 1543675923) (lf 1144031961552699476) (lf 1543675923) (lf 1543675923)) (node (lf 1794251) (lf 7969714093854136991758) (lf 1794251) (lf 1794251)) (lf 2007268) (lf 8926462036)) (node (node (lf 12013838499) (lf 1022408384273760268) (lf 12013838499) (lf 12013838499)) (node (lf 66526426882133) (lf 999887088273063958) (lf 66526426882133) (lf 66526426882133)) (lf 3277077) (lf 102259816349740)) (node (node (lf 1450033) (lf 1022435873004388378) (lf 1450033) (lf 1450033)) (node (lf 8707908163813707907236) (lf 122056528592928) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3408225) (lf 95665565319214))) (node (node (node (lf 1187973) (lf 8486466146488078221370) (lf 1187973) (lf 1187973)) (node (lf 55531042021443) (lf 124809469624400) (lf 55531042021443) (lf 55531042021443)) (node (lf 13577312605488510992432) (lf 1153030369009254462) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 8926117940)) (node (node (lf 1677910037) (lf 1080990361923141716) (lf 1677910037) (lf 1677910037)) (node (lf 44535523139655) (lf 8117423154432903200782) (lf 44535523139655) (lf 44535523139655)) (lf 1693419988130267224) (lf 1080983766262743130)) (node (node (lf 10847144907794660253702) (lf 1022408384407977998) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1558296054712582170) (lf 7674728322658879438870) (lf 1558296054712582170) (lf 1558296054712582170)) (lf 3522861) (lf 139646433083436)) (node (node (lf 12550824099) (lf 140752723378208) (lf 12550824099) (lf 12550824099)) (node (lf 57731273498665) (lf 8560262115688654241824) (lf 57731273498665) (lf 57731273498665)) (lf 3482023) (lf 1144009971320225838)))) (node (node (node (node (lf 1138821) (lf 119852807913524) (lf 1138821) (lf 1138821)) (node (lf 11584834533905444192282) (lf 1022438072832983078) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1941731) (lf 7969930279830390702118) (lf 1941731) (lf 1941731)) (lf 3408255)) (node (node (lf 1187981) (lf 9372026955618059157562) (lf 1187981) (lf 1187981)) (node (lf 1035945575462789254) (lf 1153018271025725452) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 811091) (lf 999920076843614278) (lf 811091) (lf 811091)) (lf 102263642062906)) (node (node (lf 14832328853) (lf 1080983764853325914) (lf 14832328853) (lf 14832328853)) (node (lf 14430134419) (lf 7674521155976508391444) (lf 14430134419) (lf 14430134419)) (lf 9445881521099734106334) (lf 125353252028516)) (node (node (lf 12550758539) (lf 1022431474555158548) (lf 12550758539) (lf 12550758539)) (node (lf 139652943790294) (lf 999890387076431898) (lf 139652943790294) (lf 139652943790294)) (lf 3260741) (lf 139646433230892))) (node (node (node (lf 303109) (lf 8053850164) (lf 303109) (lf 303109)) (node (lf 1564859) (lf 124808529051708) (lf 1564859) (lf 1564859)) (node (lf 925805) (lf 999917876343930928) (lf 925805) (lf 925805)) (lf 9060384812)) (node (node (lf 3288604689) (lf 126450683084878) (lf 3288604689) (lf 3288604689)) (node (lf 15638012103) (lf 7969669057857863204878) (lf 15638012103) (lf 15638012103)) (node (lf 9224480056518695862450) (lf 140752388325468) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 139646903238734)) (node (node (lf 4228128783) (lf 9372026978707803340900) (lf 4228128783) (lf 4228128783)) (node (lf 122610110881943) (lf 5903651740395191353366) (lf 122610110881943) (lf 122610110881943)) (lf 3293449) (lf 95665565057068)) (node (node (lf 97318524477583) (lf 124809469149206) (lf 97318524477583) (lf 97318524477583)) (node (lf 1892579) (lf 7674593220167616217120) (lf 1892579) (lf 1892579)) (lf 3178841) (lf 837765193840148526))) (node (node (node (lf 139271) (lf 1035930175722340410) (lf 139271) (lf 139271)) (node (lf 1450145) (lf 1022435875822960708) (lf 1450145) (lf 1450145)) (node (lf 8523735119) (lf 140751447654460) (lf 8523735119) (lf 8523735119)) (lf 95666571952174)) (node (node (lf 10403111059) (lf 1080983764853276756) (lf 10403111059) (lf 10403111059)) (node (lf 14832771269) (lf 1153011674090078222) (lf 14832771269) (lf 14832771269)) (lf 8523800679) (lf 117656804655190)) (node (node (lf 55528894341157) (lf 1022424876948422668) (lf 55528894341157) (lf 55528894341157)) (node (lf 103971162662587912732344344) (lf 999895884366217238) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3326231) (lf 102261024309292)) (node (node (lf 11216124826914660876304) (lf 1022407286104293408) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 108203214782563847118798918) (lf 8117423164328507850784) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391845) (lf 95665565368366))) (node (node (node (lf 1138699) (lf 981886979791339578) (lf 1138699) (lf 1138699)) (node (lf 97926681115941660810297348) (lf 124809469689944) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141303419314385) (lf 1153035866567475262) (lf 141303419314385) (lf 141303419314385)) (lf 117656670355508)) (node (node (lf 5972893717) (lf 1144046255204073556) (lf 5972893717) (lf 5972893717)) (node (lf 1712209) (lf 7674728318260832927758) (lf 1712209) (lf 1712209)) (lf 7315628093) (lf 1144034161046044762)) (node (node (lf 15503581351) (lf 1022425976594284558) (lf 15503581351) (lf 15503581351)) (node (lf 122610379350219) (lf 999907978994302998) (lf 122610379350219) (lf 122610379350219)) (lf 3211569) (lf 125351037141036)) (node (node (lf 11363716799950764785684) (lf 1022421580024102948) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 66528037642341) (lf 1153042461624074272) (lf 66528037642341) (lf 66528037642341)) (lf 3375481) (lf 9372026949020989390894)))) (node (node (node (node (lf 1204359) (lf 8053751860) (lf 1204359) (lf 1204359)) (node (lf 1126002723126591642) (lf 1022424879364341808) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1958115) (lf 1153040263003439142) (lf 1958115) (lf 1958115)) (lf 9060483077)) (node (node (lf 783705509597364358) (lf 6443139150) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 5436416071) (lf 1153035863212032012) (lf 5436416071) (lf 5436416071)) (node (lf 2023669) (lf 999917878491414608) (lf 2023669) (lf 2023669)) (lf 117656804573262)) (node (node (lf 14832377997) (lf 8855473103149164445786) (lf 14832377997) (lf 14832377997)) (node (lf 46734814781461) (lf 882786895388966932) (lf 46734814781461) (lf 46734814781461)) (lf 9408965512754617893054) (lf 126452763656294)) (node (node (lf 33538393350157) (lf 140752723279892) (lf 33538393350157) (lf 33538393350157)) (node (lf 17047478486) (lf 122056125939738) (lf 17047478486) (lf 17047478486)) (lf 3293511) (lf 1144039658134208556))) (node (node (node (lf 1351813) (lf 125352379449396) (lf 1351813) (lf 1351813)) (node (lf 2089151) (lf 15235530812) (lf 2089151) (lf 2089151)) (node (lf 892973) (lf 140752387964976) (lf 892973) (lf 892973)) (lf 126452897726508)) (node (node (lf 10805715087) (lf 1080990361923141710) (lf 10805715087) (lf 10805715087)) (node (lf 14564335817) (lf 5903651735997144842254) (lf 14564335817) (lf 14564335817)) (lf 8121131093) (lf 119855827861588)) (node (node (lf 4228046863) (lf 1144040757646000230) (lf 4228046863) (lf 4228046863)) (node (lf 135804653068439) (lf 999883789738131478) (lf 135804653068439) (lf 135804653068439)) (lf 3244301) (lf 5637570604)) (node (node (lf 105015105872015) (lf 1022405086678351898) (lf 105015105872015) (lf 105015105872015)) (node (lf 57731139018789) (lf 7969786161343779700768) (lf 57731139018789) (lf 57731139018789)) (lf 3359067) (lf 8486340039101441851438))) (node (node (node (lf 335889) (lf 963872580610719802) (lf 335889) (lf 335889)) (node (lf 140750240481440) (lf 1022431477910601798) (lf 140750240481440) (lf 140750240481440)) (node (lf 17114734831) (lf 122060555386940) (lf 17114734831) (lf 17114734831)) (lf 1035923580867362862)) (node (node (lf 7748434236364146507923) (lf 126450683084884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906611397) (lf 999895883829346318) (lf 15906611397) (lf 15906611397)) (lf 17114783959) (lf 117655797940229)) (node (node (lf 11074289796) (lf 124809469067276) (lf 11074289796) (lf 11074289796)) (node (lf 14564376776) (lf 990874387568099350) (lf 14564376776) (lf 14564376776)) (lf 3277089) (lf 102262634922028)) (node (node (lf 1466419) (lf 1022421579755667488) (lf 1466419) (lf 1466419)) (node (lf 131407143297191) (lf 8117459193125526880288) (lf 131407143297191) (lf 131407143297191)) (lf 3424615) (lf 981880382721572910))) (node (node (node (lf 5033271307) (lf 9371927876426256826426) (lf 5033271307) (lf 5033271307)) (node (lf 1026930679425286276) (lf 1044959922884509788) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9445818464107210014928) (lf 1153040264614051902) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 126452897726516)) (node (node (lf 6107127819) (lf 981902374564741206) (lf 6107127819) (lf 6107127819)) (node (lf 12396716465226540187664) (lf 1153030365788028942) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 208914457788476) (lf 125353386082400)) (node (node (lf 7046766631) (lf 124809469083662) (lf 7046766631) (lf 7046766631)) (node (lf 9224371956933029675210) (lf 1153035863883120662) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473717) (lf 117654187327532)) (node (node (lf 1564839) (lf 1022435873675477028) (lf 1564839) (lf 1564839)) (node (lf 1080992019110461640) (lf 999903581887250468) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473785) (lf 963872580610506804))))))
set_option maxRecDepth 524288 in
private def p20160 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16242c785c88a2b13c426e84630a31087628a8807068e213410e841d0832105411d8219843214622d8c5fd0b61184e2c785888a2b14543a545e18bde178228ac433044e145430a86051a6114560c582270b02184c28a884d046633941074515843a106420a84e1047e146210ec515043a21342258347100e3384119850a99c308744268347100e10cc30986150c0a14a469845bf8c261604283852d892a083a10ec8371a3216fc4178d23106e20446708395104e0874403852d0c0e18242e783a9069a207a691c419082a08fc65d4d1f8b9e0eaa68bccf10c09174623781cf038916fe10e88071a4e14b430286150b7e3494110452d886613fc294c2270e950886080836e843b1074110882f1a4e1074110882f10220b242e88513086608741b785bf0c2a181427c84c3088a20fa10ec41d083203ec10e43778c12173a110c8370a5a08841bb8d19106e2044670843308862124222874b107e130c27c86070a5217ac23881d10f62042c6b44ce185f21456221884884430d1c42685d1072a209c408883709ea1a1c1db83b90966211414c828714d2144c11083791ab6298a1bbc347109a174427a83770862145467043778ba21a1c342837706fa087a296c347109a204427a8447089a116c22988490f62211412384dd0a4214621a3cd67068e1ec468f85c10a52185c6bb884508ca0edc6a685bf0a5a18140c885d109ea357c282837d091610c46918d1687b70ecc1ed4d4d9a9a20426bbc4d708a214126abc42709620e126a0c28707ad34e666f8d389a3f35040858d1e9a831a1c3428d41043e347e68f882e9a83347c1c9882e9a3f349468f4d2b81820282661c33d040d0d1e6618cc5068d345e21984f8998b330c07d8d27198a14a42e08d1706d9331611a84590c2e142a661ccc3105e349c11a84590a16185c29485c1198620bc40f830f1aed330e11a84590d0e1a1410f83890a16184c29686051a56355a10fc4f51986087c66281ef03e235026bbcd2506d535d66868068998713d42178195032e330a255cd27105d0cc61888330843312ac10c4d73889614122f2c4610909104e2f284129ae311840e24d6f89be145a69fc4f5096a07bc0f88d3f070d35b629486069ad714b430284fa9ad313d40c882390439359e22b88109acb06442184d638c2a16fa69cc36f06da103469c4d6188ae142a28ec45f0a39357e11b8d588ba308dc2e84d5d898a207a2e8c5d11ab313d40f4821a9aaf355440f4d1d81362bc266fc6130c2e14b429486050b82355a2e8c5d1106e356c6ac8c8102322a6c62284f50d0a07a410c81950e9606840af8bfe8ba320dc6ad8d5919bd14ae29585d099bf13d466f87b1046a21340f48d1d1975337e27a8cde9ab70e341a34d59845a03ec11d884d04721ec422c850b0c26185c29685290c0a1704085882f1aaf0dbc1b68409091e13e26aac4c509f1354e27a821c868f042c4174343868e12a41a14d5189ae11442834d4f876e0eec0bc45e38a5a178c2094d4d905e35343a545c78a56171a6a6c43f1a4e351a6a5c43f09f5352627a821e9a8f351427c8cc78c0a14b42df8613198d351616484570916123c2828cdd99ba0daa6a1c6090b81350616a8d3f85a600c269ec2d1059a00c266eccdd0b8134ee2ef86189a73124c2824d3787720eec0184d31888a34c441f4d3589ea08dc10e4d3389b21412698c4c309f534be2378d2d8c0e18242f54d2b887e1d2a694cd130c25349e1c7881e9a4b0b244084d23903e042c1c7882e9a4307a468e45df8bfa177a68fcccf103d1086212842104310f6e14383da9a3b109421082370431346e186832e9a330e4440f4d17861e207a670c4250842338268ac5bf1a27185430245758bde15d2286c18d046206cc28685750bde186a688c0a5004a03b2687c0d301cd34362f385349a17098c1494d0989ce03b265fc4e5197d0f7e1db83df086105860a681609a0b014c6824d07844e160a682c267052132f665e82971a070ac415982e29a03014403a4cff86fa10c267ec2cf086133ee159830899f3093c1258bc499ef0b0423b84028ac3093412b825b18510a2630185608003003c001800100d20a24297859b8c02166a67ac5810b0e14b429586050b8e0db41b7848f08121402679c467048214620a0c22f01360502678c6150b0133762948616998333041c343c58762132c21e83c499b70d341d44cd989ce12da664c4f319b9331e22b82c90a0a124c1b548bf8202085a3f9c93d0fe6223c45f852d0c0a331c66d84fd044e1e8245fc2330c2622fa3f9ccd919e23324302852d0c26142c22c82430fe533263d08cdb1991339e263843f19cd33c666b81910fe61e8422c843f0a16184c29686051086131c673c22909f533860f4821899b313d4670458399ce14b43028cd90b0614a4677c61719db1424285848b080e13ea66cc21109223362675c61719d318242c14ce78b02184c1088ce5892a142245fc8bf0a15338e0f0820e99c308b411a87f319bf07a40c88218878b055c1e24cdd859e0e1266dc39111dd3366109840b09f5335e0f48cd589ea0862669c5bf0b8214b429486050c2e334627c84070a09333e187838f06d533360808212999718543094cc9887e13e4663c4c511dd22fe22b88be998b0e1425a821e99870e14660c319063600c265fc3b708ca05dc1f34cbd84ce0a6265dc4e10a3d) (ReplayFast.packedGroup 6 0x14242078495042d379611a8de49b8f0c3c2688dc69bfb08942ed4de588b2142a2e6c3690b9a0e726c2c4e119e522fe26985f28e9308bc0c688be8b9b17346f283891b0a171c30784f9087e13f43ae82250e9137ee05880929beb040410a4de3844a089c3a44d859bea04046f188668b9b07a427082451ace0e2410d8cd501f6041c08c8103083a10bc0ca8df51bca171c6b1860f0b9a13e421f8df90f261de432087a71b0a00c417b827d05cd108612281e909c210826fcc43b087e1e6a6fbc30f06d937d61b6836f061e0b244504df389f234a42844ded898e10fc6f64df1810600c26f7c43f09f137b611485009bd7337c284460388b6180a48fc3ed123d37a604d845b0361379e096813116cd379625d84c511e9378e66688589bc30dbc16488c28843108428c421988ce064410c4ddf832a33526eec23b0435094e129851e9bb72e040998b0a9bb3042c6ebc2cf07260e12698cd3105fd334e26884bb19a5375621d84c309f1374e04480a49ba30c3c6e34dcf898a13641a68dcd9b920eaa11cc2391b55334e669836b0812103427c8d290a09371e262838f1a46334c1b586171b8d372e09883aa9b93173c2e68d6d199633426e3c40d0a0937161f4828107c1370e69484fa829f053c0af4dc18216087a6dfc263052133e667c860e97c7118c26e840507c116765f58be305e22b5213ac2610516167429c82749b7b183c27c4dbb84e616340344db9897a0f026dbc5dd09d216a42fb45af9ada16ba6dac087013d347e6b685f88ad70e341a68d231a3d14c62b585309b67021c0524db18a6215ac0ea4daf9a2a14026d6c43f0a0136ae0c88cd49a47350c6b68d229b530b3c1bf4da7810e34aa6d2c0870141368e26f8cf29b43345427c4d8d8186028a6c2c35307160ea26a0c12f0759344619a836499f314ac1d44cdb8722336a670cad5026a2af2666c30f19830b241b54cbd897e0d4c2744c958a6215ac0eb4c1f831a085a30ac15f079d182606080a28c0706242094601983e0f5464a45fd869e13a22fdc04b1b4117d60198d8c8bdf062c66645ed9ace33822f3c4f31981177626d8d40843313c410c450d88b214322ecc0531979175e1d98d848ba7013c68845cb849a33e21e0c3b10781038e01a80e287af0ecc1eb415b806e056a0acc03702b109d601c827484e700e41394277807209da047c033011d02460198090812700cc04940e9808e03a204ec045013905b6024816c82d701240b54279807209e20aec03702b905be024816e81cb00d4072428b80960a2a1ecc3b307b1170630485d68b5318542ee45978bce165a2b1c5e70ac515062f385408af3179c2bc45958bce16a2292c5f50a49163e2fa85948a9b17d42a6456f8b1e15ba2dac5d30b6915662e98558882717bc20945ad8bde17b22d5c5fd0bf515f62fe857c8b4317f42d645998bfa17622c6c58d0b31164e2c685aa8b1716342d0457b8b96162a2b5c5cb0af5159e2e5856a8acb172c2b245398c06164a29bc6010acd01a629c80688a6314dc034452f8a6201a2293c52f00d1005629380148a4b149400a421384660404108849b0426104424a840f0a0e185c30485c106e50f0e1d883c284cf014c1334d97809a365a6c5c4f11b1534ae0268d2a99cb014c672451d89e214726b7c4f11add34260278d089a1f00f46874d0b80a6342a679c4f119e505e60288178852b014c14a429980a60a62149c05305250a460298290852f014c14b451b89e2146a28cc4f10a31145e27885168a3f13c428f4cbb89e232ea1c1c4f307050e062798380870f13cc1c3437f89e60dfa1c2c4f3070909ae1dc826a814b013405243e7876e0f9a076c04f01d9028e02680a2813f013404f40a1809a0282073c03d01cd0f961db83e487c70edc1f143e1876e0f820afc03f02bd059e01f816682cb00fc0b2427f808209fa10dc4f504350f3e1da83ce87a30ed41e84d99809a36620b1c03f02c5355e2798d569a9f01446a74ccd844e040467a8ccc9527067c0cd8a929b4302ec14f83009b3f022c2184269852a0ee413484b69b3b10a40cb8195096e0c5618a83170061366e5e88c57074e31726ccc0c31b2d099e13382929b2f022c0504d95887a055c0d14b1b80a60d0a58ccaf503563042553cb1b154e0bc458c41638042058a636caf118ea0bc463645d599961752689c18d0c0f08c4689437786ee181a6b5c6270cda08a43164d1388b216fa671c4c3087613ea2b6c5ef0ad9333e1648cce8bb7063467145bf89f6344c2df45a38bde168a1bec019002e0df408645819ad616022bfc1f50bb617bc2bf4d93884a12126c8c15713e9363e0bd8a189af735ec0344d8d80d235ec0494d8b88be14626c4c46103b212026c3c5ef0bb5361622883d68a6717d4299806886030c04698cd3100d117c62ec85fd0c15127630485f10939351e1c68d468a6b14d40344d838b72152e301854a9b0308943ab4d7f8e9a08943b04d7d80d2023c6bdc53d0a6135e62ae81469acf013c02882068be717f42f9849c8b7717d42dd45478c02151a29ec6030a79189e11382250c4d356e06380749a9b0e3446946fb8df61bfc03a45358a6a03942f3854e9a1b01a468685bc9a6314cc2fa85a69a4f062c11382129a4b11840e44d23999e131420484f89a33084c2c4837299cb0c4c134829099c3081c06b80ec83e307c40f78d3c8b13)) (q (ReplayFast.packedGroup 6 0x163c299800904e5019671580649dfb110c2184efb89be362a77cc107020634da194c353072213b4249832883970acc14941c3839610940e141b1889e06c277bc3b30892178a77ac383070a0c4c1cf4ef3817e3692778c313072a0dfa777c25d090536de26d834f1b6d3bb625d848899272c2c64f82f11925056607781589a13342476384b69dd70cf40764ee98a42362a773c53d1dad23261df88c88a8703742a14ee580f23b92771c1af1dc53b9605480909dc70f540b74ee180f63b62688c2b51a213896719853f0121155e0748557051516e61ac8e250b71396e1d38e5b028d3b7e15e827e9dbb0adc1484edb864a154a76cc0b501213b5e03d80909dab02fc0504e3581a603b2719c04b1c69004e29e8e328017004c0058e3b01213b4e02582611b753b4619b8e048a6b00d429a41bb897613ea0dac1b5037610c2767c0d1064e154a766c2b707ba099a765c33701d905b62b3816c9d93034407b83231b0703946c183569d8f0cec14cc0d901d90a5e14b829900e600a404f4ec580e60d7a761c3091d83110c1754dbf856236fa75fc1b702f2009c04f498d931a0f544ca4ebd865a26ea75dc95b074e2572526ca4d074e292275cc0871a6d3ade4e783a713993ad605589789d6711ac4f24eb1931203dc4f348e787e2239a6c7c0b5012520fe1da83b7107b20ec41f83f1107927c64f88d8f14092b2e0f98aca88f311e41fe4eaf81f203d44cc4e9f817a3a7a756c0b11d5701ec0474e97817602b44bc48459d2e2112754c1f310353a9e51b83a7147527c60c1817f13e13a9601c803713f13a8e05880b912b53a86299852f0a7e38ce2a58e329d3f020c04f4a09941228a40be8a18941306140bf8a089cff0ad473f4e9d93d629be53783a714ed3a6e15a83669d332654196898491e311ac51348eb91d60fac4784e9787d6212274ac3b507760592749ce93124e0fdc4964e9387da0fc44944e91877e2782747c04b008e26ba746c0b719293a2e25384b1076e0ee414983449d130c9c40d4e799d0e27a473c89e69d0f3a1c1d383a514e93a1e53683a314d53a1652e832514f53a0e188836c9d030ed41dc827e9cff0edc1dc8335052939f653d8a73074e27ba73cc3a113c91c1601e8e7884f301a42c682788e0300ec213804105d51bf61da83b70e061bfc1f587068a630ed41db86fd0e020fac38241d38a62074a73dca6514ee0cb44db4e7981aa021469b436f85920dba082c109020a00c26efc0471bbe2af2686cd0d06ad39de20a841d039139d6131827e9ce7165c2de4e7186720ad41b14e5b8ab6152c0714ddf8092080c56d414d829a057a0f7c1ef1bbd12f625e8e5a843f042c1c9821e9cdf02fc6da4d3f896a34fa2f3c42f032a065c2f34e5986220dca2fbce590bed12266e18504890f122420a84868bbb0ecc2ee4ac9827e2b22736c4f91a2a330268fc4f91a3e13a26a0c2f90592113421b838d09f21834302860f0b46358c29582f51a820dba735c3950a3d36de22683b307e236da2d4c5a90c0939a630685ad08d934fe1c382d51a7d35e62998d78863b02cc0e9808f0a7a15da0fbc57d0b5617cc0fb831d09d9399e1fd845d08fd399622f8d6e9cc70e3466085c70c1e13fa730c18b041d397e1f481cf08dd397616083088b830fdc1e185c109d5396e1fb83c08b8317042fc4e599996141272bc4c7044a13ea72ac10b1ca70c4c6eb4d5587223552728c7f31259393e7278391071a1dca727c775071e1e1a726c1af02d5392e23281c49c9314dc29342ed882a108c17342e585da106c1724553853a0984072855304e5391e00180908a6f14dc0b58e45834e027a721c41d085e0ba22c5c2c308020f4420184410801155e2c585569c83012c0238b769c7f118c28f4e3d874e32d271dc2730b1a151271cc41508460ba23b8ce3906a60d443b84e398ef60d343c145538b1a154a71bc46b197134be21b8d2e9c6b0a8c299456589ca11940bb83e28a87036c25b4159819e0392033c3c902c90196032806100ce05642b285510a8638ce071800b011d38ae0328061001a00447154e31840a07f425b4e2f8aca150a716c53f011d38ae0478e299c220392713c0d101c938962a580e49c47020c05e80a09c43141c70fcceb041d34be69784f89bd70e346f54e1d898a0e4427e430185560e9c05c83009c3705f40b64e199c32237c1c688d49c330e441c789149c2b17c41e04d5182fa05ba69dc2ab14e128565308a1507aa29e25f1c43f098a13ea5e0cbc1186a0e9c61845d789ae354469d85d69597052c0ac491f933a07cc502427b808200ec17341f9872609ea0f1c43f09fd054e0f1815303f1247605f80a284f709ec1ce45cd88b2141a25cc139159509ee1c983990b9a08ec0f4878b087e138448b86f10dde13d41c48ddd1c06335470a81070206046420e842f032a12e4490860d0c1e00c46c3852b11ae0d4c1d482f705ce09b413d827d04c624745f1891f0781385e25d84fc9c2b0e2449084bb1bde1e2a6d6c4c51b5937760f48ddc9c270d341d54e118a82153a706cd751c19383e26885088433091c10c4e0d8b7a0d62465ce0b11960d4c4864e0b86a20d3447a4cd59b3a3352704c1e90471381e0bb82069c0b035c07645c98a161424203848b09f1085e2e485c70c26187410b4e0383d208dc66a4e0182ae132c1e14dff846a142210bc2330a16) (q (ReplayFast.packedGroup 6 0xf5c0f484bf1c1237740f78d2101f617b40b483d902f215d421b84f90c1618140f58d631e7a23ea2bac917120637dc0f585c287b30e3c727882b07b223ec67381eb0c150f5e046824503d2138425f8f651a42380c6af823903de36dc0cb8dd301f6040c1eb8575086e13e430686050b5a358c6fb87c9122a1b9c456878708b6074478d8ce507c115d641a88b90f261fac114809b03f22b921ebc08d09c209140f48d5f020608e47018197085e10740f78f651ace0e241c7827b122e00c42ba827d05c63d2c72e861487670fdc493408d847e0232177c2cf1de107ae26a834f061a16c42d5832f1b8a15fa046c08d1e86138477482ef03d6221421b83b30eae200c4368ce70c1616ac78643b39152182c2d885ab07660c341a784d50afe0cbc1f48f4e8767208c2d487da85df138477481eb110a10dc69988a90c1a182c30285e10b5a16c41b084bf05de2034186834f09aa07842f983b3149608bc3f441eb89c23ba423383d702ee346465f8edd094a07ac6df80291a56107466e85c087af3d6c496843707ae22a672b877f97c61d121ebc43706c2183430586050bc216b42d8880d044a078451c82ef91521dfc480844d0316134c1f88ef708da0bbc1eb4a39897e0c341a784d5147217ca496c793106a240c4968be303c23d9a7a1cc8d08463d0a7b5c22f01362bb25f1c22717c5176e11285da9ed3358c6674f639baa345668a8f3c811b3d9411f808d1ed212fc44284371ec60e3c69184f90bf218146b18df71e1a04044364f69847e02341cc8f249ecf0f8c3054ccd99e237d248ac437097e13e430586050b56358c79a8915199a22da489c125025602140864575871e393c48987df1cc220aa046c08d1eca12fc4428575086e0e3c7b1c8770fbe16a44154575910a10dc2ba4f4b8712025c69e82ea8aeb15d427c48858f26221441a87eb087e16a61178dfc811b138427884671b0a16a412d8259038a070c20e84290326388c7a58207094a07b404680e702453d2e68780eb021a048a2d4cf6502ee05a425f83d9071e16a42e3860f09f210fc21b87928b533d8c7a543d98f0e0f6441585a919cd37a66fc84f88aeb183430285751ac63d2c7b18787122e22b43ef818b045e07446f443d9922e0f6448a4f6589c208fc7744f6382023cf27b0c3951e493c760f58f1c9ebf3bc42118d6e9ccb0e547324f5d9a2e349a7adcd3311091c061dc83bb1aae1c040824f5986260e541c34e6b88ce323626f8e6a842f040410b836c96672ccc659832519193d5e6bb832f11060a0465f4f0f97e22e0c0968bae8bb73c3c2ed4f5588c235927a9cc5d189a0c945934dc790ee371c4444f5185760d9a7a7c2811e893d361678f4387263bc2699c86d10a634cc4414da1871e36846674d6f872a35ba419c3fb09052036411880d10660c341a784d51e851f263ef8ccf0f913d2e43b8ccf10a53cb616783931bae355c18c831b1e5a10c213dc071008200ec0378ec304f53d2607d8f3c9b572bbc5b4813317ad30be1d28c2e848f091c6d54f47871633327a2c46307c10f46020803f07a13d0e143832e9e830b3c17443c189d20c841e0431781d60c5c06f48bf87f615921d9c3b3117d36762738d9c9e7f15342d343e3898a0c342b3417382e60f8a79ec38f1bed3c561c78f149e77116c2094f3980a2014c1f343d988920fc426983d89e6f03440714f3587e2134c2754f33888a0f3a798c2451b6d3cbe70382929e531134237456787663ca200ac56700293cb60c9818f00613cae18984b69e3b07b4018457f897e15fa786c4bf1e3917f613f82e48b8315947868cbe8aff13542fe43c38872055c1fb85c1078612542bf4f2989b617ca793c0d501cd07de25f81f68a87388c093408d811a150c218819302193c96233824919753c8e016810c99fb110c67e4f2196c204cc5734d3f861e0b241b945e78bce34fc6a445c1886a170278fc41508460b8a5afcae5179a04cc5af4f1d89aa0d3c2764f1b80a60a3c0184f1982ee392a703c4e51c0d3c5e1f889349e2b0c3c1b84d2b838a34ac0e64db799ae109465d4d33897e36da66ec15f07a117a6699831119b9178e2f185e89e1b0adc2024e5f9b0e16b41e1819b08dd34660bb8edd040e00b407643e388ca071472f83e299cb0fa423743838aca32fc15b8ce51a0a0e121bfc43b09860f0a16ac37f020a0e041c1831b05aa00c21bfc31905a60dfa2e8c4650aca05dc1f485d08927370c302840f1e191036080850b0a12103c20684931a313b7665f8edd0ac93c4e6738d291bc93986114818903a2339c6ca856f8ade18426e1cdc30a0d37f672b8d171bf933560f082231cc1239e1fb88e6885713d466a408d885602322dcc0f70b713b4e14e8ed2860303e41804d9d89ea3672134c05304d139ce1508e729dc705fc7714eed89a23bb26adc04f1ab52b2e0bd8aca9d7f030475f4701882e1c02691c38f1a4512f621a84bc8bbb114c2ee4e678882399a6fcc4371bf1377e0228dde9ceb0ac473a4f1185763a0271fc4dd1c7d342e1588d0a82c300fc0b0408d8a8602340864d8381ee360a787c6130c2213f2786ccf1041d3c2e167839307053c2621f87749c43101c2058e209e0f13941f34f0585860d9a661ccbf02ee330a739c0f304c20cb413b8e7306b13c0e15f83629e03011c07985329b3f064c0e08d9e9dff030c6d24e2b8072) (ReplayFast.packedGroup 6 0x357c229810b123134ce16688789a4f2b8c5e3813316b5333e5b1813315d1114e3ca843f11c6131441b8229199e22ea1edc45307b524be0428030920b13cc7954567845e36143f6430b845a39ac482830b0632159c76e892e8a9b36b4499834d1221126e567813f169501662a6852500b2038a1b6c1011bea126c1b64d17844e1dca496c2271a4e345c671458582020b2469985850b8a1d263a4849b06e5180e49683b10c0537ae21d8e151bd5388621d8da09c2730ac1df8bfa9c0308fc28a4deb871e37526dec1a50166068a6d6c3530119180e21e86029adf092c24343c1887613441f68d770c36186430b8d870b5635b41e08dd49acf320409b8b0e8a1733c466582330a1514b621d8d548a17142c284840f0a5934ce0c6851a9a3f0e341c788e2999f333c1c78dae847708ec7744d158466358267ec2270ef5337644382270f29336e07d8cc897c708cc6834bb397c61e9a5c3c4d91ba124b63068ce2836307440d8492786ee384a477c2f91aaa0ddc66d48a987d622a2475c461124d224e1208ee8912310dc6aa447588ea10c2447cd151aa9220e11f851890f3110c496486f88c207642414865866e0d8242bc4d3086e0fc468f47bf817e027a2f4c2c90bd11d6e47488f507da23ba2b5c8e711d50ca6194886511060e442628dbd170e15ac116875b11261efc5d9886e8eb72e1c4328891110515ae5c38dbd0652220c432875b0ad61efc4498d330c0a332c6b088568ad70ca443288830722320c437856b19b91efe77d8dac8eb736f419488830f7e224c42b82f9111e117c67e886f1ade1d6c43c4cfd970e21944418391098a2ece7098cfd0b9d1efe43288831a66181466587be970f36f4194886511060e446b383a70c2e37ac1c98cb3196e2e1c64187bf047e224a3dfcde5047a1efa5c3c131026a2ecc7688b869bd721e442b875b90ca0c3c4418391098a39b421f875a9b7b21944418d330c0a358c6de88791e8e215a6dec865110636f46b385cf19b621bc30b832907220b3c1c983131de232a46eb885711263bfc6b08dcd826e2c426b3c8831ace219267ecd6d19f936f6432888307220eb42e78d679ada34ca448c8910b430e44262835309a23732194cdbd112621944418391098a359c17b8deb088622442688dd110f20b3c1c982e30eb609b46f7860b0b4216ac1944deb9ace36b44414d67910636f44498865072222441a984d11ace0ea26dec86511060e44290888f112210dc1a98d550c1e14ac1d488830a4236b2249c23f092534e666f8d391bd6142c2e3848b080e36f26f9c0d71bbb021c0864dd98a420e726e3c2f116fd37167118ae89b870b0403a4db7962604cc5c545e988ae17a26b9c4d91ae536b644782f910ad359e6e484bb112134f617c843707520ddc27c450589a21412699c391098a33f66f7875a99bb0e4c43c4cd38a16348c30b4b2d859e3d62572c2bb008201340608074949730e458e8325185528e61888cc092630dfc2f88dd4842708cc10945ef876a17ba496c4f51ea9249e2798cfc90671104419491b887a380248ac0491c91241e2218480920703d429a490189ba3d1228ec5210a390fee1fd83ce91f70c8459648bd80e60d9a456c44d05f211b2454c44908d9222646883511189221617c847090db0d4c1d44853833e0c72419c45d106520d66e483a8904711640c68412881b0d441d44213842633ac206480d87e217721f2c45d07c917ce18a8d3d0be600c23f7c09505a20ba23f5cdb316220de458947e988ba138c1fd83e08fb70b3c1c98ef4803f007c07347c9841e345c28047af87ee397a3c9c5211cc90f9e78d83e68f0f3da4302477f886e13e210dc10b043612d46ec4173831e05ca373c0fb1ca518560c5822717c6345c107460789a235ca2f7c3b707fa2a1a0f5c45d09ca07aa2f2c1d90bc9170623084f308863cb22bfc2271eba36b228dc2c91e75124e27083990a350c360ec81c2842f0c3c10b408d861a08dc186808d0afe1344116823d09261ef440184590bde141a249c4d1097e124c3d784590a0e185c6b6877e8aff222441c823d0fde16a421f879687af0e4c6d4430d87ae0f642bf85c109a212fc303830d069e1854119823510061ef43ab8ce70c1618142d88ccb1ead18561a785c106c202341cf8c7a8c0f21b424988228be73c6c13ec27d04d517061eb83d90b8105c60b88d2a8b830f5c2bf84bf09a21704249885308ae14142f7c6171ada339c3ab45c18626200c1198dd701f6341c3a2457f87ae02342bf83d9111115fe04685c106c2241c41c81e10afe182c2f7457f89aa0d3c18684bf0b56159c2f9857f1262292c1f4822f0aca1fba2e0c08d0b820f5c1898dd701f620e411281e1042a184c30885ef99ce1e5a2e0c18b0f2d0f5e1eb808d097e1704187838f19a60e3c25f8797087e13e43028d63199e22f22e0c91b0f0e134421f8e090fbe116411a8dc3045220aa2bac227031610fc30343d7811a0f5c116823d1b8e02342ba808d071e246c3ef84d108b2141c30b8d6d17c6393a1ebc5c1011a0f5c6e34493846608940f08e210926395a1ebc08d097e17bc1eb830f0202334c79e85c70c1e2f8c3cb45ef811a0e3c48d8233188a089c72745c1811a0e722bac4bf07ae0c3c66987970fde08bc2f743d792361e1c2688233087e37ca046c08d07ae0f660858d5e87af023412284e11dd2)))) (q (q (ReplayFast.packedGroup 6 0x2eca134c1f301c505be51981a1159505ae0ff8a47040626b46a7841f08522f7c0b54063883e10a4031820303fe2f7c6a789ad148e05ae0e481350276278477989c881d3095c4f04063941e03a452c8201148e15a41da83b702d6018c07a80f713c2295c6888ecb14a600940b78a5b058610020b7cee307aa25d40b780bf1c8905ae1008a470ad200d41da83bb04d20a540b5814b0aab05944fc416b9c9a05ac4ba81a7014509a6134829582f60a1674a89f884d3029c0398049076a0edc29782950802296a074ca0f009215a42aa8035094e12cc25683b7094226b410380ef019e03a4195824b143e05f45f28073014e282c134852f12ea294c0d582851aa12f965f2824d12ea04cc4f04a0b894e12cc25683b7094201cc05380c304d2282c2974be5849a27840968da513912f7e0ff8d4f040606dc52389ad027e25d2006c00d011d282e52a829f14a50a5614d8a0b05460a545294bb381ea038a5d5c0ab016e25c25d1cd4f082e36243fa85e4973b0fb41f58168965b2cb4096812f12cd11be2378d2d1c29293652689de965b268c09c896a81ab00f41dd83b9010e03540184ae383161f224c6c98d133928b65168a5e9437286c4f14a37946e0abc1568a6a946f34ec53c4a2d94e20f545094a1b93b20f544f6493b92762a1a505c2a9055e295a4d0ca53077e27ea4a0c19f034227ca49fc3bf13fe0c944c5493d92ae257419289449277286c1ea8a6892572a1c52e83bf140d243642389ec90af24345124839885212cc42b45ff85863372180c9db033627720fbc1f70bfe11a420f8429076a105c1db84010fea24dc74a8073056e0b0c7528e03127227d451b8a3b146a012c41c85e5090a353c12b8a0b13ba05ec18082f1014625ca41cce9513ea0ed412d89dd1d4e24ac41c81570f2d07de0fb84291482380c49ccd7f0452089c4044937876a0edc15e8400926b3a144cf49339296276c0ce89d6918726844b48133137d0a561db83b906720a523d3c379073907de0fb83b5076e0eec0b287a7118608a46c848c38f560fb43d243af99ce395c3b041f7876e0ed449a893909a610a41d787a71c0622343cf822503c2339c30581f711d9215e77c8d48908f3a444eb47af9d4e27722ffc85708520ed41db83fd118617fc7018a41044a08a43b045ff91860edc1da83fd086e2104423884d0986112479a85ff14821ebc3a6492183c233540c581310429246621384171c3d238e1dd83b911c507d60f0822503e924364c78325143d23c64788a7e91eb281c516819d12c5230e1db88c291c704146ab48c391860fdc1f5893e91870ed41db8f17127122ee4f68eb313b5225606b8eb890af0ed449b83b7127a0ff40b48e9510960fb450281570f51212645e8837857e0c223cac79506151fd61608cdc8f4f213442083ed108d1e5604688e48e4b0234185417597ee32cc1d38ca8805f00bc0ba82928e4702343604615874a0e8c65146019b5a13b22f6cf1d19b1177e6528b0f05e2325a2d9c4bb10ad16be6558c9b05e22c4a2b9c3131b51146e26f8313052d141622b850489bb01b41b3436380da0d8a22ac46309ba3ce21edc13317be0bc45f2434985e22ae214bc04f00a60d2213dc2331bfe33ac60f41df885e107413d416982d2225428d89210e4a1c8c0ef81f91b81077e0b488950a36248439287230216179a0b4c8f5176618146658169128208cc3ca416982d203ec28d89211186077c3fa8467048232344868837052e0e0c49d84db050e0c2c47a85730b5e387214bc51b072624820efc51b124205a407d823f0366069c117809b106e2b8c05185d3017e2d6c0968bc683673d642118c8c82d306cc0b487f503be0a5c2898db3118608bc04d883715c50a5e0ef8169047e230c3fa8db3045e34720efc1df02d21fd40d9851b12420c2c1ca8513118608bc04d8ac11b1a028c5d180bf1d8a2e3c1d38ba482d3146c49081690f4e077c1ca8227121a0c2c1b08e0b1739077e28d8921059e146c490830b1eb224341b08e0b175505a63d3822703160c2c28d89211e4a0e5447a81b30a26143c70e890d1186183430285e119e208540ef85ed1a3205a41ed893a836722ec0d98e01127506ce117818d034e0c2c1e988c3013606cc0b48455121a177c2d985e10bba0d847058b0d052e18022efc8c3121a136c1438573861623d47058d1a88ab146c30a89208367146c49088c3013611540d381b30ae6177c1ed890d0c2b3d7c59683890fd5146e3d3884906160e346f6860519e2358c114851b112a062c1b6451b8a361fd4185838d1bda18146b186151ad1146e185838d1bda1834114843f0312230c73184970a3522ee6c287f4910f03ec4474459844e062c1188459091520de11288488fdb04bc57847959ac2230a30ac0fb021624841c68de08b7f0acc14a4453892213ea1edc4db07b50c2e45d88370b7e114c48c83931bea221c0f084c7044a395c2d4860b0c0a1fb467887950316335410a830b19b5159e3ca88e30ace185441b45679bea221c1198567126518566fa888703c21852724c1751e0d387e04a82ea8b03160410a4373892e0dca66ec3b7076a10022dfc5bf117710fc3ca45bf8b7e37d466e45bf9266392449988bb126637d4443848b03161e52245c5bf0916124470f448b8a0e122c2df4e5d8a2a05e2724cdf50466221a70ac43709f522ee22b88ba9beb) (ReplayFast.packedGroup 6 0x9a416b80b1076e3adc3e5807b0066389229bc18503023a5450245319d2a253223dc04f0aa909a600983b507723b7c009847b04d1130e05b80b112a10ba607c80f113650ac6096894884d3020417482691d2a28dc74385670562260453c8a051452011407c8037030235e2158c41f082e159c24180131d2a0ba40408a371d0e010429886fd11c63a0415885bd098609a42fd8a6b13fa03e401b85368bf711ac4b882f1144116f61da83b7116a22dc1f588b88acf0204743841f082e09642b345bb8096012450844c381023a1c1da88e11252130c48b45698fde298a261c4c301023a1c710838f1bd629b453a8a631402289c47880f9006e060c2fd42e9884e105c71182e88acf159c23f8569150d14de0c18d7886bb353c4f8426981723ad20a5c8df07da2372074c30b011a206206aca791d7a299a069c3b7107e16ec5ce83f710850206040825b01a50206069808100260ed41dc896b1dbe11ec4f68e9513ae060c01b89e5055a052c78889e704b2276c45d80bb01aa3c0468789a281ab02ec06a89bf1e22279c29f85a701d209a44f440e985c203a44a5426987420c0a0a5c9ed13ca0ab44c48269129602d41ae814b01ee2b944f3414b9d2a275c0b589d9029601244f68183006e14bc29e85371dae26fa29bc16b13b20304043891486bb2794134894b016a26244f682ad1d2a275c0c18037009a010420f84171176120c499864306ba22544d180ef0be90d76321894b131226fc755853f06ba14ca134c98904d20d7607b876884d327941ae80bb04b2276a066c9d702d627640a580cd010602f44c4853713ba1524134435d93da3a544eb8183006e279415688451aea16f429985a705c23c444f48989055a0ed41db89e707420c8c18188e706b921161da804b1cea278a3b4cf1113cd034e04089ef1306034c54245bb876e211441f40d3817e028c6d284a701a633cc1ce40d38726355a040c0130102034c0098e8105720edc685825b14d20bc4539429582fa067c0d5831c81a70edc68589e305e2255a040c013076e034c0408d0b13c50206009847b002624dc14a8991084e12c421484b3076a0edc0b78a67132a020408f8111070a28d46a489930b760ca4113876893271d9c11388548b7700d415680af008a0fac1f78d3101de03dc4d78a610b762992040c16f14ce264415680af010126461db87cb9a16297a069c01301a61f2c4ab42958236047414a47cb926e11ec140841f013210a41db89911492264c5168a13039a06bc3e54993840604fc4d8499184aa29ca142c3b5076e0a124abc9e508f70ae4740428588f60ffa069c013053e034c14289e9126e0bdc4f780af05c2252c03c80910a8a164c17f825911750a16069828500251fbe53a832d136914d61138500850b0bdc14f80af050a02062598295022610a46a48393023a3c441da83bb07723b7c0b28081130e25144c8898b03421d94080874e810300d402283b50776059429a89c712a628ec52089f50102024407b81831af514d625984291a9216fc0f989c1027a09344fb4285885212cc088811f0236352451e899b076a0eec0b289571401034e14082f7053e02bc0228013082e0e2414280d3052a044408d89870fde14d4740495783e616fe3fd82270e7914d602083b507760ee403682bd057600c40b289d3139e03344e080f70646060c29a40d3937e034c1c482f7052b109c20b82e881a7010406989a3022a262405783bb077216fc0828295071e0e340ac8f3f05f916fe1da83b700da0144355840114350a564ee86a11df20a5442845bb866e0e62142c3890962109c07d8385085212cc09e82851a9216ec428838f109d16ee0808295844e1d92142c9dd14620954521416f876e342a069c04f01ae05ba009c01313260edc52c8a0f065626b452b85bf067a294c02582a101a6045c08e8121139228cc4f0895701f200cc05882851d5a14fc2dd8533052a0e9c52a8a5d1d2a080c67b89f081a7004c4c985bf01a6283c4d68a1f148f129c25889f9809e014c1a249ad941e296419b85bf935a27e400989930b7e282e21384171415287e01e89191a6d283e00989931c6a26b44fc8a0f1aae043c2df4a0f87322962505c11b05d527e60098993023a16fe2df89e092eb01346f8492f857e0d9a2dfc013132604b409989c901aa25d22b4c3b5076e3a4a2aac0d31a6d0d6e23b83fc81ab013406a4357876e0ee42df428583420a1214ac3571b5a0d6a0b7c3bb077200ec497416b836e353a074c19d010b01ec059808e80c7044c175401382d605bc00989e114ba093c52381370109004e0098a1f02de05ac031853d022228cc4ab819f0166023c03c80859dfe25d2009c16f00c6152c1da83bb0026255c01d808502ca27e451981f30222278407a80e3019a033c69b804f1359004e074829500c63a544fc825713c203d400981a1146503a605880e8851306e46da416f8aaa2784031853d13920a244ab816f04ae287a0b7c0b302de3aaa2aac9c901ea15a2144c9c90aaa0a222b4ca3301a2018c2a580e303e60a122aac16b00760344031854b052a038c07b80ef14ae26b415f8d5a852b0eec1da816513f207cc519428993c22724711812f12e905be1da83bb033a15520b5c063051205ac507829512ae3a540b789f8852b0eec1da816513f2018c2a58a3303e6109c20b82e30232047c4e489e101a2)) (q (ReplayFast.packedGroup 6 0x26d44c280df13560c9c2618967010226ec0b289a5077e3aa2040c05d015e02b44d882851351018e51380ad12f90176008800104da109c20b805d02420b8c144801100ba046c03181150a620eec1da8165000209b408d8285121a12cc08a84291a9227741db816b05c2286c19482251075018e008805d022a0a2408d84b1084e04841c283b5077605944f489d70602393a030c73f044a1d4202ec0110512000402e8111023226244f4832700c2276c0568e2312d5018614489dd1312000413683b50776059403189d7019a25aa02ec011051212c425980df098614c425884b301be0184008803b00ba029c21383b50776047c1c28081015e02b41ab82bf02da05941428d01050204e44e84281800209b41db8e19123234dc029898d00a6000406783270aa619d451a81f313f505b609c89c48103047c00084c300ba25944be80cf064e154c0404061802200ec00084b109660ed41dd83b900c20594031828101be05b44bd896512e625b419281f30cea0254018416d8022018403182810aae047c1dd83b502ca00040578357050a05b453c899913fe28ec53a83bf03e63a221abc139139905b61dd83b502ca00042568357050a05b44cd898b1d32267419088c882db000413683b5064a05b45338a3513f62684754416d819e05b22abc2890a632cb44df428187760ed40b2800104da0a2408889e71312275c4b589dd064a03360f980af10362794142890c80c70eec00883b502ca0a2402e805f096212cc26180df02220332030c28900c2276c4f389890176033c4f282e102da278a030c011084e12c4259811f02220e1406f84c300c2018c4bd832d0a61018e19580af015a288c5128357065a2882030c061050214c405780ad144612b4031453192e225dc2988e96850312c403084a705020d1403180ad12ca033c0b6897a898700ec1dd83b912e905b602e8edb0001018e000826d144a263c42b8a27019e360c1c688c480230a2402e800104da018c05985670b7a12b41ab80111442276c4d484c3023a263c42b80cf0aa5004603180a9051200440b5825712d500462de82850ace12b41ab828900ba018402f80010bf6095c4f389d91436278c130832d0516155c2cf801102d917ee1448257134512b625384b1095a0d122dec063016602d414489e514460974539456780c602d44978a73016a0a244f280b304ba288a2aec00104da1556213841705cd14c61ab84ad85663a2a031c4ad12b2251c144894b000209b421384170a62018c4a44531814e04ec09c895512860b844ad80a3017606e44a844ad895a256c05d89510512095c4a544ad92be15544a1804d0a62017405384a7083e12b420b8eff0142028c00b855d057e0c244498f2d073915764a38945019e0004136893d0aa51556144894b015a095c4a845318512252c08e84c3800209b4158c427082e0baa144c0b10156130c75189430512251c77f82b0851302c426182891d460a144b080ab128605ac4a782e112b20f542aa804d112a14c22aac001076a0edc01f870f077e25322a2c545129114c605884c31292130c05882890156250c75185310a8b04c44aa453183723632261c0ab1c460a2412c898286b7013c03a42e1876e0ee40e5428585820a12144c4c31c462eaa0c1c18503060b82134c3b5076e0d6a040c9771cfe25fa03dce111dad004e14f8d748003004c7888013126e000403d817f010209a4000807b0306080c14442e1876a0eec0b289f2851307fc0408e9513ee04d44d2426984d228244d3812d138604cc09a896f02de2832134c3b50776080c0b289f080f700041da83bb02ca01ea0b7c0c1051101ee04089f103fe080c527813513750006009826905ae28dc040800114d629e405c807b02de0b844ae8117139e3b5c2a28593060611ac53d8259144905be000816f14c201ec040801304d20b5c53580b914f23abc4cc80351c66157203dc013076a39d42b3853100022574040801304d20b5c53580b9146e1bf403d89cf025a3b5c4d9853f0a66343c757407b802609a416b8a370002159c4ae85310dfa020453580b9076a0eec08b8eaf0a5e14f4049816513fe06847534001802609a416b80810286000473e83a700f602dc12c8a2280f70204000801304d20b5c51b816f0dfa16f407c8555006a14bc29e801304d20b5c0b78081074e29bc07c8041094e12c4170895b00f63b941bc8979009a22541a283988aab020400083a7002609a416b8a3702de1bf407c82e10aaa14c44ad8ee70a5d0006009826905ae02042fd826900260b5c51b85bd02de000437e808101f21da43f785310f9614bc034853d0b263b5c41f8995022e272a41fc2d7107e155408b830308d6275412c89c4907f265c4c3830305e211ac4b28da7131d1f2e37e808101f214c403485930f951fbe17080128ed309a400982d7146e05bc37e808101f200d4299855d8aba1da23e5c01305ae256c181846b12c609644a84769828e0202000c6fd010203e400982d700823a0403682e11d4614c429780690a7a164c17e8a5f12b63b5c4e680911dca00044bc832d112a26c2298c037006614c237ec5bb04063a3a2fdc2e11d4516f600983b71a160204009826905ae29c405c80f9146e299c025856712c200cc297853d1d0201cc0488ee500ee02844c0456780260b841344555932e045c4e6416f82de004a03dc0810026) (q (ReplayFast.packedGroup 6 0xe3c6d78f14805f2c5400dcc87035e308200cc09b045e2bca00bc017005e01bc01d804100e20c2400d8169098e006401f8713088a1b2c1738dad059e1bbc69185f909dd00fe020803b005e0b941c480171262055c320401980de01c401781c10612010401d801b05da0b9400c8661002e0fa401f8713087608fc65d85a903f21a4a00dc22300de01c40178309002e006401d804100361994263843705ca08841f4803f0e2e3984323401b8382088c21b831f07ee0fa400b84c100de01c401783090076006c02082ed007e1bec0b68901052208fc6468d4102c10c7e00b84c1044601bc038802f061200ec02082e504430e2427c860d0b5a22b4110422380de01c40178309002e006401d80410caa1ab435884c7089e0b941c482231a5e0744318422387d20fdc01f86a48383005c01781c100de01c439386b7098e1c2c18482f9038210dc00c8669089e00ec02082e507121dfc30685ad044611c216cc4c70efd088e0e8864a813f10dc2d44017805e1a0400c864f03821a24037801700e2088c33d809f061219bc17c809b1a820b645828679072a19da16cc67b005e1a0421b88ef0ce500be0e0802f1eca1ca2017c1c1005e3d94344402f9eca13040e0864b045200bc0e0864b0452130434c81e1038200643348189087e1b4c16c81c107221c2a16cc22f0f9100be36981c1087e0f6401786f684cf138444142218e461c220b6c16d07ee0fb438d41df97f62a5c0d08c2283830064110844b086e0704310864f04523bb4332403f807e010479941c1844207041118de50c2e35b43bf838903be380a0e0c223044210dc0e082d904ce18b216cc0190c4207061108437089600640e08651044e062c119848a8383088c1108437089600fc020857503a219b40e08e610c1a1a442d6844519ca0f3a133c6271a25088611082670c690a06113848a84cf088400c867319ce181466586cf04921962111c4bb098e1a12110c22305b20a0426884d70e3e131422182210d621c5c71082670de50b6630e852b0c2e35b4262803b0082110c1568d6b1c0610bc0ef82e707120bdc6f7872510da191a156ce1d0e490a0600c82810b9a141c22b8654850300646ff82331ba219441ec865a8447006433082230c0a332c0b4824989a237fa111c64119ce1a02110c03f00820fea106cded0be20f1200cc22104920064111860d0c0a361c6658d77041a1b22110c2490032088425d822307821814665850505020fa42b286a88503006411084d10446182c2d584bb09d5099e01d8041059e0e4c76042498032088c3028ccb1aee088400c82230c0a332c282824904ce22fc3544267844200641118605199614143524223844610fc11084bb1c120702124c0190442181c28286ac844718d41118019044213446b4810b1ba218e2111c2230c4e18b2111c019044212ec2688223089610dc2444223803208842688dd1097600ec02086390c820b3c22182e705d61c8c6d682f7071220d2110c647087e1b3c26280190076010411e822109f618343028d870b5a332c6bb871f0aca0fa4342891b0e2e22fc0b4844b0ba211b420e842f05ee0b9a110c2290d0908362b283e90c6a246c33941c199ce13ec113866c837b055c49841b788ae12220b6c3f10e1d058637783f70dd904a621b84fe821b0884208836c819b04e45a74059971e12e45a2403d886e23ba017c38f0a0218146b1870b1e8e1ada00cce0900321a64369802f007a0e24325818b0d1207843948ded0c0a183c678852b042a03ec066814300b100f6369804100e200f40868c4b064a0d9c62c410d808201c4191832706ce312201ec6d3007a01040388b1f16460c841b38b20819b00f401d812280b31c2c6d683aa805f1a24111864a803338240178019002e0434037803b008201c4792837d06f23b0c172402f9b0a0164017852102d21c2444886051ac61ac421b88ef1e8e1b847b086f2805f1484704805900de00ec0208071019a1a4c792824909c20d9c3918dad025200bc2228cbf07a233ec25282e719863412094c4bf007a010403884050e2615941d8871b09a60fb465e8b2f19122eb463e85f9063e083424e40cd80b2023402c80cd0c162242066c0590b56033426983f1197903361a984bf09de01c41f483f70aca00bc38740598d9e148436086cb097610dc02c860d0b5a03341f483f10aca1b22066c8ad0d35016601e803b0efe0e240944057887e2b8a02ace770bc900be01f8041088a100c1e74007809201147208b551576001c0178057151a110c222816100aa2d4c5c480cd16ae0674321863d02da0efc5be82d916e1015e01780451d3e2aea02ac2b707ba0ffa017cb6100922d540228abb036e2d5c017800700922d540cd8b53088a0582017c045157601245aa81b716ae069c001805b063a388c5464007808a2aec0248b551c8226e44db800700e600bc0de81c108623b342b28266805f011455d800700e601245aa8e41137200bc0228dd3157500be017817907be002604580a4800f011455d804916aa39044dc82810559001602a8009000e0014001805703e60164716416d82da11ac5ab42ad813e009c044808b07be05e2140c045157601245aa89b9136e367c050416d88d201245aa8045157606dc066c0c103b9020623582ad1b6101761c88d3c80230a2400084b109660ed41dd801100ba268c08f811b0222) (ReplayFast.packedGroup 6 0x2c1c0998b7e8be308041b843b387e20eca2f6c5ed185e30d22f6c3a7074630c22f3c3a5186511be21b84bb08dd177e5708bc502662d622edc40308aa01d22dec19f012515ee2bd83a5074e32c22bdcca7074632822b1c19d012515460ce85bc816f02dc0568ad4811f14f4001808e8a5b36240ec8e7689730cb436d422b854a0984296420b9e6e082c2a8857b045512760f484b8892f2f54576813316cd123659d8b8f02662b0222dc45b027a04c409d8aae88b70164097812d1565033622c80cd025a2aea22ccb93019a2b4a229cae105e230b20efc1df1526127218fc43f03120b2422d831f082617143068cc1091e37ba18fc497091a39b2140c5051a5237ba107c227031610fc229820e82db031c18f415d896605b20adc18b0501017e21f8458801b038c2a785410ac605740ad805f0019175601a8ea0819b04bc06645cd959a2edc0d58bbc87970f2c0b344cd80a201d2264c4c9099a21022e4ce3d195517060d085bd877e118a0f8c8210efa07c4435459f807200dc0198a908b0f2cfc0998ac48aeb08d43974567846a1eb228ac22f0f65118e28a875908c61e7c11985671c1e1e722b3c61706da1d1a2abc233020234e228ac4630f3e1e442b383d91abe1e2407d8cdf0aad118e3c8823f0a2a14843ce84bb0ace37a430685ad1bf21e6c2ba87810ece22b41f8879908c632346a087888aeb1454290879d0976159c3cd83511a7a1d9a28ac4e1047e146421285151c061d6228ac23f0a2a1e647b2879b1b0a1e741fe83f10e6608bc6434377875a0ddc27f456787221dda2abcde51aee1ccc0e687988a6b12fc30041cd88ca064412181771ad234ac04381cc8a631d0c113880086db08941b6452d9c763b62040c185010108c611885cc8a371874307838d0b91141e445880712361d7a23dcacb03e6158c2a780e2802f005c23d44f9802e20e2277c0170bd9135e00b85f287cf005c1f344c1802e179a25ec0171e3912e600b8d9c896f005c2e044af802e3cb216ac01705a912b600b8dc0843f005c10f4105802e0412215c01708550c5600b8314894b005c69b4031802e00c203ac01700e9127654c819d17f9122e6c28e5c8913338409f813716a1004e025801288e324fc000445d89923882202c4c51b410ffe21f853481c703bc07140058342001218bc3b91a6507b60f68316800f011c00343db872a146a1e1c4c107850f466d68888878b131c2ed43b180723b4a1bec3911b9d038e06780e2802702e4009437197f2321409b8b1286db35b467481e11cae102c10742998532081a1a4c6070baa12f213fc38d07221afa110c27f0d761c34026806d0e561b541b383911b5a0f141a48221161109fe1be83b106da0dc413f82f9059e3bd407d83d1080a0f6c1ff810b072211721ffc04d07fd0f6e1be83b104fe0dc41b682f9059e3bd41e88405004601b41d281351ac2185c6b6847108860f6a238cdd50e2910161a483a508090f4607d811102163d0422187150d2a0f44322440580a601340278aaf05e22d1a1a4c053009a013c1a48b7487ff0884568427f87fe0ec41e2836d06e2008c027806d059e3bd42028471064e09fc1728b6f022204cc5ee447186da0dc41678ef5021603ec22e446d826e04fc5a4445d8d8e18dc1e8868c880b0dc41678ef5004601b42fe8053009a013c08a8111162e04cc55343ff86da008c026806d07fe09fc57b43ff86e201341d88b05073e0c4c0278ab500a62bec1e2826d19920b9408a8aa907f70c9c06780ef0aa50f7e24f84a306890f16026804f07890ec61b6837d07621a9a1edc27f05c50ec61d886171ada14b434e43d1846624b21b6c36d0ce20ec430b8d6d19ce18ca1d8c0531bca35dc3558cbf0cad0db61be837106da0e4433a83b107420f44029804d00da0e7c1af8c9287630db41be8053009a013c1ed839f0b5e0ec45828be716fa04fc12a8c7487b70dc41be836d072219d41e8c31319920f4407d8233044a160a1e8ccc902161a321b6c37d06e20134027836d073e0f1402982f907a21a0c3f486750cfe13146bb86171ada37bc31543d18626013402784451e823324085811116be08a4112862e878b2dec581822180a60f6c029804d009e0f141788c9904422dd21e2c053009a013c5bd8ca9044304fc12a8220878303e4276437d8e4a1b121b8c04d009e0e741b8837d07821bac35183c5075e0f446b086171a860f7c55d812d1a7e1b121efc053009e04cc1eecb7705e22df21e8c04d009e0f2609b813515750f160298051009a097412a8c6d038608d432e43c18782013402786a1071a2c3c5c28133027e2fcc12a8c8087830db41d8825b075d0ec6026804f074a2c140998b7c875f014c0268be715a60bc45f0438b87422f9a1bec39d0e1a1be435d836d07161b521b8c39d00a601341b885af196e0e343504371873a014c02685af0d450db6029804d0bbd0d6e7638e30810b067c04243579b32028c05083090112118477e431f802e370a13bc261053a09da148c4b700ce0f24202840108ba3922139c4bb098a2362111c4bb098e3572110cc6b15de0bc46394209835a06ac60641f595ba2b640d48aee83e323b421e8209075e07060ab84cb0c1615f40fa416d802e12bc0f88d6482c30a9c139407181ee02e472d406f9b5a1c941a688728083161c30985c70c220dc420484fe807f005c1ad403b898a))))) (q (q (q (ReplayFast.packedGroup 6 0x7d238fc13502622ce238dcbc716b604b45cd448b89c2122a38bc29d054e2982389c4431e81122e24582068527340c149470f8f1a07443f141ad835a30a460381af15c11c2e20e8d92887b0fc41fb87f0834b055c21e81a4881b0be420646b1869a1ac2274c3a909d20bdc1f4886e8e130a7c69846fb88ca072237cc4bb09d11bde0bc820689f7338c27d843f08c51bce1f8846e8d33131434c42e385c6158e20d842308fd11ae2358c28835706ac2b18bd88ddf226c1a988aa852b01e414a46c9806a00cc54546b191460d4444d468990d20d4442f4683937e04f44b5464b8c960d4c1a688268c9720541a8881e81cf039c5c88bd502762d2a2e4c5c917f1025e04b864b17a919de3448bf88c97025c5c8813d159d1856025804515f906ae2b181aa89370af426641d38c2a126a0d4c1a902fa074a315c62b02621fb2315cba7026e2b122b1c5630c562cfa212c41d084a120a309cb9515aa04f45ed4563826204b45b540e79bce184a04bc097174a04bc5764097826204dc5614093812e024c27c80e7073628fc3588a7c81cf024c04b839b14fa27ac1d18a76812f1c04049c64b1abe192c256839f012e039c62f8bf3195e03e42b181151c6a2a8c5c280b1028e156c29e8ee501262c3c0cf8c3b026a05bc64045639c1204ac74f86830dee19da073c64b0ac6040c07346a195e22dac0998bd88ac70e7c04b812b0d42316c5e78b2506461b2462a80c51c0a36942b146c981f202e40a3855b0a9605647028b608d43192c25680971c9e08a4415838f1031192e1cf864b179e1a845cf86c90249192e3508125073e192c1cf86a1012e3c2c358ce4f044e1ac2364ce35025a2d82325ce350c951a8604b80fb06161e54046886317c61dd2322c6a10c8a36aa358c877071e218a2f6c52304bd17362e682291b01173640182270e890e9626381e10b0103361938b30812f033404b8e350249033604b81271c4603320d5cb9302762d3a066c0970dde03320c7c5ed0b9a0e941d08acf03562ee204bc6ef0d7e0e2c0c786b11c6a025c09546b187163bfc341418f8d921bbc35886bf031e1bcc727819f04b230dc1d18bc28d931bbc1c586bf012f025c36485228def035c11b89128de72a3c1d18aa08ddf063c1cb45ed8bda2f043778bbc8b9b17342f683a3182e06ac58046ef87422efa376c2330dc31d7411488048bef131c26288208aeb15d42fb83a107462f4a2bdc57b17d22fd41d08bee831f063c1cf85230d7d185609a8137156d063e256818e85ab0ae4159826a831f0e7c35f86b105aa063c49c8567049e1852367c22704521ff2348c43f0d2115d62fb8c71074a2f522b3c2330ace08a42ba45f798f231cc1d38bd689d713442fb84ea8d8f2a0453d83a313dd0e2e1c586c68d6f1adc36746b18d62317a30acbd918f60e8c640454d8a9a233c1a8834d11f105d630a81748d7f1afc65b418f831e23aa369cce91ada083a367cc59179a0e9c62946c78d8e2fca365c3070d930c1403a46b78d6e0e8c1d28c508d8f32941d38cae8d8b31fc1d18bda8c2b18545f883a117d50e2e362838b17d91b161d183a5193d1b061a68c928d7f2fe41d18cb48d6f2f2c1d08bc88d632f3c1d18c5a8d5b2b4c09f8b4e8d530e946404279800209e41d889fa86af030c1ab46a5887e062c2c046a18d4204d40998aee8d432da409b8ab88d370004154829d14cd0f1611783c480b3013c02680588d33131c40c46939a8a331c27e451b875614ac28d46918876118a346c3910afd06d66cb81b48d1304c46424685996e32ac1d28bf88d072fcc5c28133161d06b658c81a9035a2b6a340c6810d0604ec09e8abc8d072b1c09f8b408d032bd45b681391751161e130829d051511662cd828a819b03342c384588cff36dc5fc467b88d2212233cc31319910a6625a82988ac73c845e744e38166158a066c0fb01990b3621b88ac84fb0b3413e408181760202257c4f3095d0f9e27183e68cef359c5f9446b88d631da339c6730fa60e343e8427f84fe1b141c786ea8ceb12ec70a467387220e3c3ef407b816a01ea338ccab1c6e30fa20ac415083a0712325c64b17e519b63368bf88cdf030c6da466d976a04b45c54669822a0822332c0af01762b82330cccf17a1196e5ac81351851116e0008d7908b60a7452f4659815602c454445f38be62faa32ace3500b1194608f8f1e8c9f2cb4461446b88d6321a320c227065117f60978af4841317f41048ac702662d02104c12f025a2af20fac20903ea1904612464b976204b45c24647826a04dc5584645969a04fc56845558c8604842aa4643882e109c1714641835e300a06fc4b30962037a31ec83705cd082610481f48017002c2a94639844a1d7a31bc22504521d3a31ac4c71c2918c609a813315d518be1fb87a28c5b11a41db83fd117512960148f22891b00044a88a1d145217044f94059891a016206fc0df0949189e09d8b8c88db2ad42368b6488b700e405c862680b3016422d8abf027e2cda315c12d026a2e9a007ce2b0c5600e4299853f0122003c6dd462b8a7e391a313c2a51af109e601b83bf055209e2310cb99178a04b45ac448989122bd45ed813316d9184e59e813517490ece1d9830a8c232ed4589813d1909123622d848d026e04d4556460782920c22300c149106d17ee2fd8acc8bfb2e5456a813916a117ee2368bd28be7) (ReplayFast.packedGroup 6 0x41da83b713fe28541df87108023005c069801106560d8a01cc0170dde013c02689bb02662602008c6ef00a61a6c027801100a2010c0028001007226d450b8a6314fe03c40bf826107aa11642934017800a005c000826d117a01d4090c2bf0c85005e1da83b70242052c00b8391002e0edc00283b50242052c0aa87011c3205ae1f68d4c82ab001468f870111b1005e000826d000a0ac41db83b50242052c73c86c713d229d414480f905c2298c0a2832513361c1448c80170f35051600280010ad60ec423e8185144d048606a8005000200e41da8417076e29fc4f68a7905121e54153832101f2237436187011c9e048468683b1065617645334121876a0eec0aa816514090356002800104da1fd432140d3948e1bbc0298051009e00141db8a7f142e298c2b4871e811f00142dd4085876e0ed41fe8005000229d453f899b064a15aa032ca81000b001426e8005148e0194377805300a210a425983b5076e0eec042811f0226352412e8165091a15443a285cd0c7e1dc450a4065800a01b41b38005010a01940478521017701ac0368308811f00140478a4701760de41cb40bb8c9e0012042c005148e1bbc0298051009e0edc53d89bd127612e45344065882e107c00286ef00ca120c12c808480cb0014042806504b2013c17486ef00a600440288043009a000401c83b5141218b422d879d02661d9a047c6ef00a6013c25384b1076a0edc14b83631cf61b9436c86db07da2a0a042c6ef00a6013c1da83b7148e39f436b86ff01a9019652386ef00a6013c1da83b70dba1c5438e8b9d01a9001604284a7011e107c0028065150900163cf800480cb11f4032408f811e021405d8e950f1102ee047855d04d211d2047c121000b023c12b8004811f02141da808f01763a5424685c10aa102ee047816b04d21572047c11f000b02140028259150901961298522800b000401c83b5017605e43c88e9501a612342a8874508c600141548183028a0efc234894d1316075c07a8577011e3a32002c745000228144ce8961123e060400280f50baa09c403241798176107c20b817905ba120a0bcc16b010a129c20f824f0a3e148a05dc3b50776059404284f902d609a405d8001007209b41da83b70942162c20087291d3a072415b87250d86116c4f5416b950a02160428257010a05ac14282590f92129c0428259083e092c28c816b05ba1e9c091416b810a095c27c808502d605e4090874682f3096420f841708fe0ed41dd8165150e000413683b5076e24ac3d1883c82d70ed41db85ff08f20ff466e8e7d08d20adc0b58ba31d2a17344ee82890b25025606482bf00e9021604a811d010905161da83b708c62e7431787a0810b0254000826d010a24bc2aa4085812a048427c8117028a1e7c17087170f22000401c83b51d2a1bf4069848d0a6e15443a2870902f211a40eb8c950aee03e429e89cf010a25720bcc2e10dfa1c5c08b81210a46144c0bc8d0f05d105e62fa8544828b1fd420f83b7076a0ff420b8485085204841dd8165022e100415b86fd049e14840fb81c902f20ba43938203038a159c2e6814513bd07261dd83b502ca07244ed818113ad07260e48181143a289451183a70b9907264fa87990b9905e63998791000200e429787590a7a1ebc3b489410eed034e000826d076a0c0204ac0d3125e157406988650129034e240825b09861ca4240841f08520ed41db83bb0bde04641bc87810f220b8477f8e950dfa12342a8824f1bb207240bc835d09c609e406984710452118a2f7c12305ba120420f84f90246093c21480950406071474f85ee89871204134878102460edc1da83fd090213e4290824f04d217bc261839303da0e6a2f7c7230b9a17bc5264481883e105c24083b5076e0ff41c98f65073911d61db83b508ea0ff22f7c683026204dc4b44481890217ba3a3ce9504b21eca2c9c7330e4e164a2f7c00104da24d42f7856b876a0edc2b5875a8e4727744e3812f12e5164e2c98747028e157c2ca83030e45164e000803900d235e42c9830313c91d6e1da83b70eb5015e11380568f1328fc2e0c001076a2a0c4af85c11405037e3c48000812b025408c80de8f933a5409087b380020ed45218a8712c6170450347a39486267c0f98a0689c725844ce8a051432138c0cf8e2f15951d160cd819f12991c26000826d076a1c222ddc00104da190a0b5c74502d616ea3cfc00104da15523cec9b1074e26ca180c9d7121a0c04231464f809e193a3cdc9e913a204b44da479993fe0e9c4fe479594fe0e8c53c455180020ed44a989f50aa229023c8c28913b602cc4a5478986420c9c4cc4781800209b4213841702320b9a3bbceab1b1e27323b4cebb12951d9e4b58979074e25ea05dc28913ca02ec4ed464f809a193a38bc71700011d6600080390a5e35e429e89e5137e3b844a5474793ae05ec4ec472793ba03e451d42e985d21c9a3a2c04b008a25da399c001054a0a9c53547299d5e3ac2393c9e701e6268a391ca1302f627f20a5c30b011a052a049c36101251c7e1ea86da8dff0c2c37f83ed0e051c2649588f508c511d620f841708ea1202377c06d19b911d63fa848488bf0bc4384400988be110c6e9800888e711cc23a46b18d621bba38dc4f319fd184e309813702622b1a004c0090861189e38d871f0c4e2d0a0facc6118ba0e8462b418f831e)) (q (ReplayFast.packedGroup 6 0x274417830b071a04a43028d6319e2043204ec09d061502862908168813b1a1c10f8807013a05a4291807f87260bbc03f8826813b148442682330726207c1c8809d0cf203ec2bf874a813b207c4268687104e0df40a1809280ff207c01e881080e317ec318846c80cf139c4fc811a806f2f6c2fe8ba880330ff41d988b5110200643f3401389ce17440bb8cbf08ca05cc0c9828f07ce12f40758e06801b2ba40098ad5001a0444027801f849a1a02006c01f15562a240278abd00a22b6c01b8ad7001a058a01bc1a108f500360278abd00420ef4006803680270084009803782be2b5a009c04f157a03c40298aff00a22b6c01b817b00fe2be404e80711556019c2a782db00262c1a038c04f157a0454038409d80a22b6c0278abd1512068423d801f155501fe0288adb02f6013c55e80f100a62bfc6ef829d00fe2a2432c81a10be901fe04e807f155502760288adb02f600dc0278abd01e2014c57f80670a9e004c58382dd07f62c4203fc04f028619a2038c12d158d019e0f980e2801b06840f9800c801701c45e2800b00ce2d645cc813b049a30a2033c071178a002c5ac8ef315c204fc2b0400b80ce30cc0638d0f163a01fc0888ef3152e2b84054803f05360afc15c82b3187230ac5258c2d01ee002a03fc0671866343c58e807f01ee30e415f809c80ff343c58e8b9901a2019c619804f02da310404e82bf00fd02760338c33018e00fa03fcc39055e2c7415c82b31856292c61680e50a92153c2cd859704ee0ef4709807f065616e41f680c080ff03b4015816480cf019c0a185ca80cf343c04e8b1d1846080c5cc8c290292029c0f6804f00ea0a6c603804905ee00d45178c3f027a3b2c775815b15c230e407b806717f607cc0bd8f370416153c0ef807f1ae9019e03380270141019e0338165079a0b12053cb99185203b4012813d01422b8204ecef315c2044454b8ee50a76151c03c80b501ae080c2b08c07035e027461f8eeb08a5021e16084cc80ff388c332407d9c523b92038c143015618842ef812f16b230fc77f8c330186021c05380470cb603d45158071187a179c6bc8145028e07f454b855b0abe14f42ca8dfb01220bf4181843900fe01f4794844d0bc501c60a180ab0c4201c408c8a9680e302ac5ac81430c42177c61f8117163a196c611812f1dfe30cc0618087014e011c07a8071188207f46ba854f01c608a42fa407181562d640a186210bbe045c58e80cf18463bfc61981591e0a30e4525807103e60f2c5fd4159828602ac2ef862116b230fc77f8c33010e029c07a80cf02b2152c2ad8147074e30e46888f51185a154c61541fd82fe07fc60341458156050c71185de825f00d40198b1d022a2a5a061c2ab053e0a9461c8c2d18560cd46df40ab987e0a6461c812f173202ac1d38c331dfe2b8409b82a881570a6461c80c3067a30b46878b1d006a02ac150804b01ea05146bc40ab816202ac54b8e2315c105160978b9901860cfc19d833d145e080410181fd1852301c09b817b02fe2b845fd8c41028a01cc6d2412f82620aa2061c0ed01ae2e640978ae1004a0a6461c80a1018630cc1d3808c814f029c050429985320aa61008c28853304c45cc8ed1187d03d607880f516b2343c58e429787ba2aea149c3a119690a46233851885171194685428982020b243a4428591221eda141c5c9011b0c2c04680e884f30a0c1f985d684d314c411482250ea9068e21f8d4b0ade068a129c04f163503a612980e911c1094e13c826881d3094c074886284f3206413c87d31e261dd213cc2531c12218a134cf6511c9094e40c8f091cae1814665826911ca08cc12942699e12089434c827903c21dd40c5858101f609a213cc1e11e1223440808699044a16040c5877484d3227c784823f1eca06cc47088c70b52395c18587d30c1a178440688df07260e0a129cd61113d03a6185808d113e03a4226877519ce18343028d631e120f647018d5f11a2061c07d82c906e6104a127c23303ef0894285836d0c0a33ba086c38d0219075e2e3852b0b6a3a0c1d5812d0661072612c82570911071e38581c6836b19dc5da4183898a1dfa030c6cf00c100ee08084c503c20894280803b0c0a1044666400180021c6a0bcc00108e50026000800882d70004475415b80020d6a0aac00110f1052e0008356828b00041484121800238c208dc00109dd037e000890481ab000468440d3800210c2060c2610515023e11982350f8502163048001018206d2041cddb17d901963fc822f1131018e031862b172604f456940638c562f6201cc22d0c25005e11283a4802312a414c4005887e056a000c01700da0d9c00b80d3000a0044000826d04fe0ac40888d56802f005c49780630072004420f84171dde11fa031c08f0022180400b40398bfe005e01c80d5002e037c0028701002200041368427076a105c1db83b91c320ac4088829300c6052c0b5815480c7000453c899d13a6299c07b8ece80730014008800104da282a00bc017000a0004136812106cd005e0088005000209b432182b102361fd40028a7f000209b4158864314ea00442138417076e0ee44cd8085064a03dc1498a6300ca11f40a2806301063b52008c00104da0ed41db83bb002e014402986ef0022286c4f6871102ca211a008c01700da0ed41db83bb00721bfc00883a302be0d9c377805300a2) (q (ReplayFast.packedGroup 6 0x161198004815f02bc46d8f6511ae03a405d886111b209cc3b982271a9618342d6889d086e028405a82cc815f02ec0578860816b02d40e887d0817738243e887730312236413980bb11ae113c0e888170452398423781a30de6234c1f4815111aa380c6af8d2109ca10740cb819502060f841e78263004502ee3b988d904e602ec11488168177352c3028ccb1c121f447b2824911b502d61f483f10aca2352057c2331a2e142c3028ced0c2e33a41078772812b0d841c5401381f23832000c0010025024e0008094810700040b640758002024a036c0010d9501ae000811a80cf000426b405980021302029c0010939014600084b6809f0004257404d800212b2021c001020900c6000842a805f000418a4023800200c200fc00100e9007617c8376803739a40dd400d886a22a2000c001001a140c00d839e8003006c04680c100023c0c026804f010632d45c08b0b04aa04fc63d401b80a6013c00d84dd0685006e0068503073a0c4c2798053003a008c027806d06ce0f7c033400d801a1cac00082f70daa12ec38683911b5a0ea42e78d6d1bde1932006c00d0a42006a006c01f0019008611f8efa803f0004035806d1eca0c2200dc0bb00010036000806b00da0c2435d804d001a026c335823d01e9000600d8001009a013c110801f0cfe1e9c104401f8002006c110804d009e044c00f401b8086000401086af009a003422a86ab00a201b46c2823f0cae100c35983f10035008600080430042014c026800d047e02aa010c22d005e008402781e9091500be22a8053009a01b46c28059080600bc331865f07e2003464e8cad05e2195a017c45500da0164201804d015e00bc00681af016902be117869480b33614333822f0d2d00be22a802f07e21aaa017c22d00a201340174043800201640618043015e13846c540af8d7608d407a8656808701640008c7700a631bc026800d015e0144608804f16da11a4021802101a22cac01a80ef08be05ec0af8c0081a301640008c7700a631bc14f804d001a013c5b680c308d202bc17f85a50a7a04e47728ba9022a2a72061c0590002014c026804f001a02ac09f8dc716f102ae63b82f118dd016602c8001047e02aa05ac04d001a014c0288c1505e2306a055c6bb009a0034028809b015619ac1288461038d02ae02680530b3a003402785f302660bc45bc405980020164055822d1ac2185c6b6861b1b0e115c0298051016a1c6467180c30e420f941f4824b06fe19240cd800a818701b41e984011add02d625d80b509d502ae0558001009a026c00640b587d235ba055c22d0882115c00085e50c46001411b865280b308b43598e0f0c36186430b8d870b5635b402c86a71cce1aac3198451045a001411b868a80b3134402980511baa01641f483ed07ca1aaa02cc43b0df236e4190869c80330e840e94001816a0004068816901c6144c18580190dea1acc21b84050da1006622a872100a6013402783950d661b9417c828718d22dcc09f8afa800302d406885230a1e144c028804f00da00041cc83670186081a000c5230a26000412d8058800301b4291839506ca0e4c289821b00d6176c22a8051009a00040e1825d011a013402785750af61adc00c83f10156074a00cc6410c7d00060368523072a0d941c985130436144400e802103320004222806b03ba01b429185db08aa013412d81250e0e173400c863b078619f2092c051009a063c2bd843d0cc503d6028804d0619034605a852101a103ae1ce8e55073d038e05a80d181ea0e72061c4e7096a27e205ac0c3016a096c0688f310d150346027804d01a208fc35040d1845e3c9432b40b5818602d4071845500a601340758afd160a0be429080d1050e1c72075c04d00a6013c14b8133027e0ebc12a8c6c81c71154029804d0dd61c0c1ed86d7050e2bf404d8f250cb902d6029804d016a137464940b5818603ac0718053009e0d2c1a180b50d7903ae0718053009a1374649834d06a21b42071c0e30dae1154381861f009a014c027829705920da40288311050e136c57e8c13192202bc09c8e590b8a170c2e385e10b62183c2ee832f055e05fc78085a7060609fc0c180e8818703ac09280c3025e1c341958053009a01b41af86c10da9030e07580e301861b5a097c5e907120882092c0eb01861bac07ac393044103c62228f4081d71a8c35d869d009a013c03680e306be1a7c1be834d1bb5038e036836704a5034636e83db0de1030e029804f00da0d9c1a1804d1926030605a86d106a21af205acdad069a1b92055c6dd069a1b32053ccf909fd0286226888480df01bc344409d83ae183a03fc6550249017e02f87b1015605a4050880700fe21342258233000a1d2a03fc09d1b09017e3a580a7105e0c2c05581690142201c02f807f109902ae053882f1eca21340508807043a1a1c11980ab0f6211843a58d0701f612ba055c0a1100e3d94426805f0e95029e053884d013a02ac6c287b08157028440380a7109a0274117823f1eca20445288169086e1612053c0a1100e207c1c782168143027405087b1068e086442640a18d0e028410f882e814302746628421109902763a580a102d2027441785210616213421f8d471021028623485230142201c10e8687014e119c0ae8246814f1ec404e882f014e0c7c40840a7813a12aa050c529013a20bc109884d0142) (ReplayFast.packedGroup 6 0x21cc233824111560144027878302d210742198445044e0be4226890900ce17ac00685d1121504ee09d8025122104ee02f8e090f063c4c3ee413389c208ea00ec169086e0072033cd6d1c3a2332012ce091c06065c6af8103048a07bc0118d21004a0f642788133048a07bc690802503d2138437b8399032e014c03384ce8267056c7638eeb04fa133a097cbf71b9a320a096c38d024f0e4405741258fba026c4554123883a106c20c856502f23c62058c38d016104560c88dd2821f0b0c00f40e1816635f2052c5d3014a0c4c070406380c6388c0d581079a1e048a082c1271e4e04aa04ec38d097613541a8809d0efd03fe65b829319550336269853480e303ec3ed401980e215d400c8644817f02fc59980cd1915004e7a3801281fb0a7413a404189fa13fc24784910816010410a40f38a8601fa00dc437003502b66138adf026e2f0a02ac1c30a5a021c02a4039844e003a01bc039006d004e21b82c9089a0b3417c80a114720bd417983a9075a061405682a3002503be305861919a1039671181c281a7096c00740cf88860aec16182e2817f2ccc19188fa815702ac57a40b98a46003a058c18b044e040467a810d042a171c248860f07fd02a60808e17011f33d43028d630219020671a8e05024501de18c826a80d3092c0e4406580be08a431c4047872221aa01ac0330a2a2022019c233046a038a013c08f00c9009611f8cba801f01f4046800f03ea03f46cd400f804a003c3308027004a2ba40078b6300d22c9c06780ef01ca04e42a78ba10a823b94054402780fa31740348b271ea60c8c16b8c60804b023403e8025189e00cc62b8d9b017e01f40348ed5123a388c03b8a9901e6007c0d3800f16c601a459380ef006a011c15e8c650102009a019c07d18ba003c5b18069148a388c0a58a9905720b047a98032804b023403e800f16c602c45e880251b3502c652280bf1c463bcc76a8d97153224745d0808901620acc0a540b1811a01f45228c5703ea02c414582df01a502c603e800f16c601a459380ef1ea601ea054c111153101f6082800f16c601a459380cf01de02a405880b91cde0444574807d153102e605880a9001e043a058c00f16c62e84058812d17a102c65d080a9001e2d8c09c891d15d102a60078b63015202c405481111532003c5b18069164e033c077810500fa03fa054c1050152315c0078661001e2d8c0348b2717a202e40d380cf01de011c072854f0a9604d42bc855b188e051c0dc81bf0016302c0be890305f60752082c0a9001e2d8c0828bd10cc204b409a8ba1188e041c0078b6317a204b45d0810f9b661982083c16f0016315c0078b6300d22c9c0778035008e069c0408f0518c904160348b2701fa31841938f51189903f60078b63022602c65d0813b049a311a054c2bf01522e840078b63148a02c2054c0a9018f0afc063801e81533bfc05440b182720412034c069021e2e840078b630276311c1268068804b3bfc01240a9801e1982034c00f16c62f447938025825a2e82007cc6300d20934623802515d2003c09e8ba0804f095c611400f804a2ba40348a4502b63814768810f0226044419e820318ba2c9c6308c4f181603dc19182a1153202a4364825701fa002c0be800f02ce0f34626402580d2009c07680251da9009e0348337067a31746278257054202c408e811f164e1b2407b8026816301a419b8c5d067a313c150824d06563bcc5d080bf1b2e29140ad849f1d8e31840588ec91a1e2c9a079cc4d1ea608aa013c00b153202cc0348ed5004e057c10180fd181502c61c281f51b1a0a441ce406997a201a41008c47026e3712034cbd11a1e04ac091820101ae01a4623813715d101a61bc8ddd1c12182412f403381e60cb46268c65054600cc0238107184602c413b8e730b2216342cd858707a60f541fa8c0b022a01a2058c04718ca313419680f3020e308c1518033024a166c2db835907f2149c058825717a104960838c23054600cc2c383d307aa0fb41f78c0b1c1a045675f80a915d1041e15180330166061429785271c1a14e42cd827707da161a082c14b15d103fe7798ae881fb012412b824d0016077c0d48c4680f701ec71340e181160e1a048c105071e0c3c1de84c9020e045440986b90d6a03fc07e843b0ede08a46f68157037a0834306860b0c0a09c4137856d0afa358c1b58411034a36546de8091030a14fc299852501c2054a08ac45d0209041e7b18105820a0ef40f8410590421df408288f7020e0fac47981cd1cc21f62083c77d0452055c26583bd020d0416082877c820f0dfc2cc860b09f5041611488a50592041430187d8820b055418b81911ad2118412182d1020605c4011403b871e00ea07ac197020e354a071c7bd01c60e443db40e38f861ef407a87c50f5a04143dc80e30c1e14ac7b287c1081a1ed207ac1250f82045407a8328822b1ef408a8d76824b1ef408287b91ae6185c6b6828481eb04143dc87c301ea18640f587b6823708fc28e41058f8604143e087b70f7a0e441a984bb1a7a1ed2082c7bd023604143dd411b82361e4c3e24105820a18146b187b71e8e1ed2082c38d0f8612ec082411b81ea045630b8d6d0f6e1f0c25d8391020b37bc39740f58f8614143da40e399ce1cba068c8910722249a061c60900c50306251849f051a0d0205dcc750d522f6205acf070801)))) (q (q (ReplayFast.packedGroup 6 0x17c66a8131002d04960808437071a223c67e81248273088c27e40f79e1e2e0c5d7891d02722c3203dc0f700f5055e0e9849682ab1a841e486ac803711241f8801a8253349c3238ac9168504960478128806f04943a8401188d200da004c0090021048e0918010803b11a400e405580aa004205cc469017105466b88010829f1c4c008414d88d2181a09fc4e9002104f62128010827705ac00841379a4a0042036c06d002104ce23485ec825f11a4300411b920e0042074c8330021039e2f2801081cb3d94008405180a20042070c8bf0021033e2348cfa815311dc008409388c20042044c443002101de183801080c70c14008405b890a004202bc4830021013e17c82f480770b4c03b400380061852008c057009e009400888670076004402d838d01d1016e01d810100b601043028d6319e20dbc08688b880b7378c008805b004a219a02dc057009d016666f8de480af004402c805710cd01660088e09103a1de478987d480af00ec0088213044e1de2027c01111ed00ee01d804f00220c4c40e83d910ce0f5c0088395049e23da01dc011007602ba027c011015d00ee01d801101d100ee008881d007623dc127805910cd00ee008881d098e08fc465836111420f6443381e101ce1f54233877919ce054c03180fb088a013a008c09300b602341c8808910960f143fb803b1246078411284c500ae08b43d4818b07fe182c3028cf1042a03ec6eb8e530022243c0bb83e30fe5015e049805b011a0e4404481e1098a015c3d44089811a016c1c880a90112212c3d48ded0c0a358c02c8d5f1e92248a044c05b011a0e442628089046a033c3f98d770c2e35b46f78e090e69033e0448235011a073439a843f00b2357c44387e08113016c0678605199637946bb8d6101123942067c08d072213146aa8def080e334c6af810b0f1502a602d8897012702341c884c502d2134407785ab0a69016e0b48dad004a02a4049808d019e203c416805b0279033e0468391098a00ec11281e109fa1814678878b0316030e06f8cd481273d3404940a981263d34012887b10b2101421f875c812702341b08dad0722024c06180cf015223f41c98c58819f089441240c3804a02341c880c31ada016c70b4093804a21c404980c38bf23c32049c08d072213146b68def0eb902260e687cc8077040401d822503c2102c20482150b123c52034c2010cd9018e47481c10ef1016e6f186e0806f148c01b8370809b3cbc1a2404989be147c23380631b6600fe5e78ae7026e3112010c1190715002612c800903b2092c12b808d009200fc0ba86bf1b1a00840268088807f012412b80090726016c1828021007d016e1c9805a8093092c12b808d088607640ed80490126007c2b180cf05760e4c17380210232030a004c1d90496095c27885211b16046c09980690012023424f836102b604bc07080e4825f01a41cc40e5872619140e986c481c3029400740cf860a033c0ba40a5811a1dc4113806e8117134426c800c8113003c49c85670d8a04ba034c5211df501260ed810e807f076412582570092076c01f806880b3013408581f900b1016e1ce82828097060407040499b66018a003cb61188a04d45e740038006080c0034003800624740248bbb0006012c60980071b6636342e98dd3172e029460c8339183a0e9c69a86e902021a3a014c4690a45000e02580491826388c11e80031daa00a4044808b04ae10540e28e4b0516072c173400380922eec11e8c0f01ca01247118a95034e000c02d8da7180a0c740cf8c0881cb04c45cb40df8c0a183c678852b1b96085201bc4891da200da063c0b30b7902ae3a982250e8101f66428b13027e2e2a019c0c706c200cc0a4801e8067037c0aa825b04ae093448e8033029e0ad4243807d066e080c2d781ad0ce21f3203ec4e7029a081a019c25b01be247412b824d0066044408f81570d0206b41998337196e0e04339403384b601f406f891d056a0aec0aa8257049a077c055803302a2099a019c0331ab20f640898e4f073a32da019c033127102ae243846b01561daa06fc15504b6095c243824d0696050c6d184e71c1202e40a4801f0576023449c80e5027605340fd81df02b2037c79984ce82b3393c13483ab0a36173c11986ed1ada0b6439d413b84ae121c0e184151b2e04ea072c257022203940abc2031c461a02029c05319ad05560a4810e82a7089c35241518ca20bb20a3c8230c3608c20a2c75f03ee017a021c0431bad04f63c38e1c82770aec31e41259aaa1d5a070c19d01c100861cc80210739039e0d38f6b0ba636cc48e80e6807b00f4092870f0ef610dc202876c824b00f439b83d9024a1d7a01ec03d08d2017c11480b8807b10e411f830b0276017c11486350c0a358c678802501c6062c00b80fb021a1f8c0d987cf001a00f43eb413b827608a402f413b824a0744185843900be18d430685ad0142009442d4125813e017a033cd5510d1004e01c80e2801b1e0c0068911027621cc002800d1222115c455400d8f06004c2908169086e003407d813b10e6062c00b805e802704ec09e8872801b003447f830b092614840b48783071a04ec43986e30dbe089c0f1860d0c0a183c2d185ad1ac614ac00988aa801b0c2c00687dd027621cc092806702d2148409ec0390f05019e09d8873045e06343c182270362019c2b8400d8276) (ReplayFast.packedGroup 6 0x2a7c03c8295033e306c231849b195a06141fb8853034e00f204bc01d011a05d419b85f31c463d44172409580b232aa020c3910041001e00380408123001c05c4029800e00a201ac0070069023e0038090810f001c3ed4027800e009a042c0070bed01d600380748103001c2a6407f800e24e203ec0071de901de003887480e7001c4144071800e2172034c0070ff1018e003889880bb001c4924059800e0e7202bc00710fd0156003883080a7001c3f2404f800e2022026c0070e99012600387aa808f001c39c4043800e1dba01fc0070f0900de003888c8063001c47c402f800e2082012c0070ef90086003886a8037001c3ec400d8126002411e8021023601dc0318055010e052c21681508003006c012824f003e339c3028ccb1aee0ca430685ad1b0e08a421f823d005e112c000800c805f159407083e91236141c2828854804b001c00f801b098e0234012885d016207840a9807111650096003801b19ce18146788229098e023401280b103c2062c0a98cd501f61f6c09680df124a36b40574025800e007c0468047000e007c046801b19ce183421f860f0a56182c2d58d870452131c01280a71a7a0bdc0498089006222641f4813f1236134c44680e106510096003801f113236b4435401b847a001c046801f005a131c00d82251272009401b8433086e13dc34880e10ebe00bc26886190ea237242d58dad027d00de1128036804b007c01f401b800e023400f802d00361d84012803f8c0a332c282875e804b38743a8401b800e093c0f0801b0816010c30280248037001c0f0808d049e007c0168e570c1a181402485ad0086026401f81870df604dc3d282f900361eaa024c007011a183430285a31ac633c4021810d030e103c208878f009e04ea021c007011a358c678810d042a01c43c7403f839e0284004402d800e1d3c127876e804b0ab43be40238dce084200ec39f000f001c07240198112016a003c023001e08fc04680190a22001c02480430046007464681291c0a0e4c03f401d8086008c012801d00ba19d425d812d0c0a358c0168d41109e36b46fb80fb012d00660038043004600fa003c053000e02f46d2400780a601240128db31b4a3bfc03980191be612946ee80dd01b6001c26f804c800f010c0118399000d00660218023003239ac6218bc9010204d45ae40538086008c71181070c4d01261b080430046014c11f804880a7014c45e83610086008c19b85130c4e369409440538046003a021c02301a500b609684bb015e21441a98d3c804700942e68023004a00b47a68268805b0094032802509763504015c6370b7d008e012804b00a601941a8802301da00b401580d9013a010c1344053804a1732011c0250b9a0094032823f00460094025814301a20182011c02500960d840ab809d004609a2025c0ab0452089c3ff404580d206d2020c79707221df2006c4371ae63bb4006403382020e340478040802b12640f281e7028e386c16382cb002900c60048056805f35dc19482331a2a383c46040218112039a00ccf4d011a0064010837506f600bc289825b01e500be07282f900320c6c010837b095212d4251836109e6035467986b101ed006617b83931bae00640888e3904b6099a00cc39305ee0d8400c8175011900666eb8e050031008e1c9802280330084289839306c20bdc04680190047388c082402187ae0bdc2548f0b0726023404a81111c72147c12a8516803f357c00f825b004a008411b8e0307b20e7408a8154803f380c20e8021046e13d400f825f010a122200fc021046e07a411c810301ea0f6401287bf003e0e6c03e402181ae0084702801f822208dc07a81491c06044c0f78023005e10bc72182d5003d008606b8237004207bc7018e05085e065c017802305aa00c4062801e806308dc0f780d71c06065c01180110042042c2178e091c0a00bc16a815f0cde0094060859f04d60e747388c6717b22ffc5788a9b18f6007c022807901f20a9c064804b0159008601083891c1203ec11b8011004a0f647018119022e07bc0af80331ba600fc5ff8a9b165206840f987430e9a01643964021804a0f641ce8237002202ec0464011845a00c4012809f002203ac0aa4011813e08b401880330022008412c8370802308b40f78e03032e357c06b802304c60042010c22d0062357c70281ef01ae380c0cb825f0066027c0128133005e014c011815f085e10741358e71051a007c01080a901850086065802101190046701809f006608b40f781971abe035c0118d210062009413281250242127c0088009027a0f1c15e82030169004600883411c09048627a8120824b00c416d80c19a1e0b5c095409f9abe38246d9403184b600c2019c3d9013d00c601280eb1c1208b401981ef01ea05243df807d03d2357c102801f0206381401880c10045030e1e784ce813f00941ce405d813e007425d80c3015e049404683d100b90496061809f047e02bc00e88a7069e02341cc83911c7e16cc457409f813e030e00e808d020210dc25d8d410162223c3b1409f803a02bc0928dad011a0e442d988af015e0e44448823f10161814678860d0b5a10dc11281e1013e1f1c0008765081e030a092c01d015e12fc6d6805d011900761858025003a21f442d8437080a21a200ec1251162049c00e82270f19007621b84ff003a1814678878d0316)) (q (ReplayFast.packedGroup 5 0x4013800f01c6093c034400f80be004c6f2800f0c2d004e046806300620e441e2400f80be35b41b68ce7028a018a006c085011a38746a580248017004c007800b001a134425d80ef0b56134429a80ae8027003c006808d0aae002c268801f1ba21d4421f8d47109d003e096808c801b0234096801f001a015c02a83c50002014a006c0030016007c004808d071a00340108d2306a6173c2fc83a905ee023c01b80e9019a0ca2006c08d0066007c03f400b803e017c007800b049e0194006400f8016093c43e400d811a0e3400f869310b5002e046805d00c60034019400580060024002825f000600140098019001e134425d8009001608b470781f70c32185c30e85ab1a8633a436985590c52189439e823d0e5a0a2404d87430a1a021c0be80fb1b661fac2c1827b028202dc27b8015078209e464a400f8032003c112805e8033000c0098019003e216c0028009011a097c1168d610c2e35b43af843f00cd006600f801309a2006428286190b5614d4030800e8033000c002801309a2002412f822d1c1e18642d58535109d004e00f802a801b08a40244005800600340018009000a022408d808300b5001600f80190026111c211808d003e00640a1802d013600e4002885b0b42213a01cc01f007201c2016c149014600645898059005a2a24088811f00f900b600180090016067c00740198006007c00c8093007600b404d802b0292028c008824d15e900b6016873c8077050c0468737008e16843984019800600240368003003100ae03f800e805301fc0128021124200ba00ec02f00420f1400d4011846a004411980e2800700a4046802b003a016401d814904ae05340978083019e002c14d82b9196a32e40018c9b191e061413080d3049a00f45528e230222184201ec0b3033e031c2fa853f06aa163c0b0403b803a01640158029008a3bfc2f8867e803b00ac043801d0cf60e4c1ec8f27025600a416d8091017e018200ec39307b200ac014812f012200742b980a5196900761c9802b010e0534167811105720bac22284cf0292033c01d810909e600741bd806a8057023401e82f90056007c03d8393010e044404880f105ca01e44c9826d069201c4113804280f700ac00f803d00b2024401482570ce2023417c807900f63c1407f407b823e044c08e8f05154a2ed459a8cb51b5a01ea015c08d007a0be4014802b0726016400f85c906c222f41958091021e01e474d8cb91ea2326c1fb83f101fa323a015c08d007a0be4014868500b20f64015809080f31db4113885a807b00a404680950726021c01e80970d0900f61c980290292095c77981110016024458380f105ca) (q (ReplayFast.packedGroup 4 0x2e1c1c982688013000c111800b003e0004004808d0c1a182c302860f1b0e16ac665852b07520bdc007808b0a1235dc116801104660ca4074856502460fa409f8506801f002c046860f0a560eac3028cf10c1616ac00f8029001e3c3400f807f00be018c4908048801f007c03f800100ee01cc490803e8017007c000808d0016192a002c25b0009002e000808d0102093c0374001801e12ec00f80130002002c01782330ff9002e0018035011a0e441a9800b046601fc0268e1d0316182c30780df011216ac2958495027d002e3fd804f05021cea000c003002608b4007801f00160c4c0468001002200541c88353003201c4071809b1bae0e4c1eb8db316122194322811100da053a00cc08d07220004008822f03c2089470e80df0316011a00ac01b045e0082009c01f0026005400080190036008400e8dfd087e001a00cc0150016023400c81e1044a38743028cf100450066046800f06a60e4400a80010026007c0058313000a01c4071809b1bae0e4c1eb8db315de2c2412a886500fe2d7a00ac013003e002c189808d005e013c6eb80fb0d1a0132009c00f00160c4c70784d10c3216ac6eb80fb0026005468385350e7d005600f85350ff9004e0078e0f0976185c6b6801f049e339c3a8808d1c1e18642d584d106a613b2007c01f00be) (ReplayFast.packedGroup 2 0x6007c0468005025a0e4403080010082001c017800d031610fc00b860501f633c4028801519a900060008005003e02341c880610446022c0048d4b087e18140db8ccb0a1208cc4274009803e023400283910e7e093c3a84005800a007c000800902720184025807f00ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20160 : (runProg 6 (evenMask 217) (s20160,get4 s20160 0) p20160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3946 := (m.poolC true [47] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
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
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h47 h62 h64 h78 h86 h91 h92 h94 h96 h102 h103 h106 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u96 (R u92 (R u91 Z1421 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1425 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1426 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s20160 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5332 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u92 (R u91 Z1373 91) 92),Z6386,(R u92 (R u91 Z1373 91) 92),(R u92 (R u91 Z1373 91) 92)⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z7538 u64 64),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,Z3866⟩,⟨⟨(R u1 Z186 1),(R Z5566 u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1765,(R Z6698 u64 64),Z1765,Z1765⟩,⟨Z2907,(R Z7791 u47 47),Z2907,Z2907⟩,(R Z4298 u90 90)⟩,⟨⟨(R u15 Z615 15),(R Z5797 u112 112),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z2055,Z7022,Z2055,Z2055⟩,(R u62 (R Z3183 u61 61) 62),(R Z4655 u112 112)⟩,⟨⟨(R u4 Z982 4),Z6094,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2344,(R Z7284 u47 47),Z2344,Z2344⟩,Z3589,(R Z5159 u86 86)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5381 u90 90) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1499,Z6466,Z1499,Z1499⟩,⟨(R u117 Z2743 117),(R Z7632 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R Z4122 u86 86)⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z5713 u103 103) u106 106),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u4 Z1827 4),(R Z6875 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 Z2932 121),Z7835,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4524 u103 103)⟩,⟨⟨(R u78 Z696 78),(R Z5832 u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z2147,(R Z7132 u94 94),Z2147,Z2147⟩,(R u96 Z3299 96),(R Z4700 u124 124)⟩,⟨⟨Z1093,Z6170,Z1093,Z1093⟩,⟨Z2465,(R (R Z7361 u64 64) u94 94),Z2465,Z2465⟩,Z3651,(R Z5183 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5407 u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 Z1588 96),(R Z6562 u94 94),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u117 Z2780 117),(R Z7687 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R Z4174 u86 86)⟩,⟨⟨(R u68 Z366 68),(R (R Z5744 u103 103) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u68 Z1863 68),Z6923,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2950 57),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z5870 u124 124),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z2236,(R Z7187 u64 64),Z2236,Z2236⟩,Z3376,(R (R Z5079 u86 86) u90 90)⟩,⟨⟨Z1174,Z6238,Z1174,Z1174⟩,⟨Z2581,Z7430,Z2581,Z2581⟩,Z3735,Z5231⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5543 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u1 Z1663 1),Z6634,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2836 117),(R (R Z7765 u64 64) u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z4238⟩,⟨⟨Z456,(R (R Z5770 u106 106) u112 112),Z456,Z456⟩,⟨(R u102 Z1968 102),(R Z6981 u64 64),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4610 u124 124)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z6022,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R (R Z7254 u47 47) u94 94),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124)⟩,Z3489,(R Z5114 u86 86)⟩,⟨⟨(R u57 Z1242 57),Z6318,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2660,(R Z7471 u47 47),Z2660,Z2660⟩,Z3789,Z5288⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5339 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1447,Z6402,Z1447,Z1447⟩,⟨(R u53 Z2724 53),(R (R Z7594 u47 47) u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3875⟩,⟨⟨(R u65 Z213 65),(R Z5571 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1787,(R Z6730 u64 64),Z1787,Z1787⟩,⟨Z2911,Z7810,Z2911,Z2911⟩,(R Z4310 u90 90)⟩,⟨⟨(R u78 Z634 78),(R Z5804 u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z2081 u103 103) u112 112),Z7027,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z4662 u112 112) u124 124)⟩,⟨⟨(R u53 Z1027 53),Z6110,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2348,(R Z7290 u47 47),Z2348,Z2348⟩,Z3596,(R Z5166 u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5389 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u62 Z1518 62),Z6486,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u117 Z2748 117),(R Z7659 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R (R Z4127 u86 86) u90 90)⟩,⟨⟨(R u4 Z335 4),(R (R Z5718 u103 103) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u4 Z1834 4),Z6895,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z2937 121),(R Z7839 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4534 u103 103)⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5839 u112 112),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z2157,(R Z7142 u47 47),Z2157,Z2157⟩,Z3331,(R Z4726 u124 124)⟩,⟨⟨Z1134,Z6186,Z1134,Z1134⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z7369 u64 64),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3692,(R Z5189 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5412 u90 90) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z1597 91),Z6578,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u53 Z2807 53),(R Z7743 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z4180 u86 86) u124 124)⟩,⟨⟨(R u68 Z379 68),(R Z5755 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u53 Z1885 53),(R Z6936 u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2954 57),(R Z4570 u106 106)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5966,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z2241,Z7196,Z2241,Z2241⟩,Z3412,(R (R Z5084 u86 86) u90 90)⟩,⟨⟨Z1179,Z6262,Z1179,Z1179⟩,⟨Z2601,(R Z7447 u94 94),Z2601,Z2601⟩,Z3741,(R (R Z5261 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5548 u106 106) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u65 Z1700 65),(R Z6650 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2859,Z7776,Z2859,Z2859⟩,Z4250⟩,⟨⟨(R Z517 u27 27),(R Z5775 u106 106),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u102 Z1974 102),(R (R Z7000 u64 64) u94 94),(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R Z3073 u64 64),(R Z4623 u112 112)⟩,⟨⟨Z917,Z6038,Z917,Z917⟩,⟨Z2295,Z7261,Z2295,Z2295⟩,Z3500,(R (R Z5143 u86 86) u103 103)⟩,⟨⟨(R u121 (R u91 Z1274 91) 121),Z6334,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2666,Z7477,Z2666,Z2666⟩,Z3826,(R Z5293 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5370 u90 90) u103 103) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1470 u61 61),Z6422,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u53 Z2735 53),(R Z7604 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3879⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z5578 u124 124),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R Z1813 u103 103),Z6798,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u57 Z2918 57),(R Z7820 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4398⟩,⟨⟨(R u78 Z680 78),(R Z5815 u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u57 Z2095 57),(R Z7033 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3245,Z4676⟩,⟨⟨(R u117 Z1064 117),(R Z6130 u94 94),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u62 Z2360 62),Z7302,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3632,(R (R Z5172 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5396 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1568,(R Z6534 u94 94),Z1568,Z1568⟩,⟨(R u117 Z2752 117),Z7674,(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R (R Z4146 u86 86) u103 103)⟩,⟨⟨(R u4 Z345 4),(R (R Z5729 u103 103) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u68 Z1848 68),(R Z6907 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2942 121),Z7844,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4542 u103 103) u124 124)⟩,⟨⟨(R u15 Z708 15),(R Z5846 u112 112),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z2212 u47 47),(R Z7166 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3352,(R (R Z5063 u86 86) u106 106)⟩,⟨⟨Z1153,Z6210,Z1153,Z1153⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7392 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3719,(R (R Z5205 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5534 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1640 96),(R Z6597 u64 64),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u53 Z2817 53),(R Z7754 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4198⟩,⟨⟨(R u1 Z392 1),(R (R Z5761 u106 106) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6942,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,(R u57 Z3000 57),(R (R Z4580 u106 106) u124 124)⟩,⟨⟨Z864,Z5982,Z864,Z864⟩,⟨Z2248,(R Z7201 u64 64),Z2248,Z2248⟩,Z3418,(R (R Z5105 u86 86) u106 106)⟩,⟨⟨Z1186,Z6278,Z1186,Z1186⟩,⟨Z2611,(R (R Z7452 u64 64) u94 94),Z2611,Z2611⟩,Z3762,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5555,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1726,Z6666,Z1726,Z1726⟩,⟨(R Z2883 u64 64),Z7782,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4272 u90 90) u103 103)⟩,⟨⟨(R u4 Z551 4),(R (R Z5780 u106 106) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1984,(R Z7006 u47 47),Z1984,Z1984⟩,(R u121 (R u117 Z3142 117) 121),Z4636⟩,⟨⟨(R u91 Z954 91),Z6054,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z2320 u61 61),(R Z7269 u47 47),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3538,(R (R Z5148 u86 86) u106 106)⟩,⟨⟨(R u121 Z1280 121),Z6350,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2671,(R Z7482 u64 64),Z2671,Z2671⟩,Z3835,Z5298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5375 u90 90) u106 106) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1495 u94 94),Z6442,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u117 Z2739 117),(R Z7620 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3883⟩,⟨⟨Z281,(R Z5585 u124 124),Z281,Z281⟩,⟨(R Z1817 u103 103),(R (R Z6847 u64 64) u94 94),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2927 57),(R Z7829 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4418⟩,⟨⟨(R u78 Z687 78),(R (R Z5820 u112 112) u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u121 Z2126 121),Z7075,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3259,(R Z4684 u124 124)⟩,⟨⟨(R Z1070 u86 86),Z6150,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z7342 u64 64),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,Z3641,(R Z5178 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5402 u90 90) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z1581 96),(R Z6549 u94 94),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u53 Z2757 53),(R Z7681 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4158 u86 86)⟩,⟨⟨(R u4 Z352 4),(R (R Z5734 u103 103) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u68 Z1857 68),Z6913,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2946,(R (R Z7852 u47 47) u64 64),Z2946,Z2946⟩,(R Z4551 u103 103)⟩,⟨⟨(R u15 Z716 15),(R Z5861 u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z2224,(R Z7178 u94 94),Z2224,Z2224⟩,Z3359,(R Z5072 u86 86)⟩,⟨⟨Z1163,(R Z6224 u47 47),Z1163,Z1163⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7418,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3726,Z5226⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5538 u103 103),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u96 (R u92 Z1650 92) 96),(R Z6618 u47 47),(R u96 (R u92 Z1650 92) 96),(R u96 (R u92 Z1650 92) 96)⟩,⟨(R u53 Z2821 53),(R Z7759 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4214 u106 106)⟩,⟨⟨(R u65 Z428 65),(R (R Z5765 u106 106) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u102 Z1962 102),Z6967,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u57 Z3011 57),Z4600⟩,⟨⟨Z885,Z6002,Z885,Z885⟩,⟨Z2266,(R Z7237 u64 64),Z2266,Z2266⟩,Z3465,(R Z5109 u86 86)⟩,⟨⟨(R u96 Z1217 96),Z6298,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2635,(R Z7458 u47 47),Z2635,Z2635⟩,Z3778,(R Z5276 u106 106)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5561,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1738 u38 38),Z6682,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2903,Z7787,Z2903,Z2903⟩,(R Z4282 u90 90)⟩,⟨⟨(R u4 Z564 4),(R (R Z5787 u106 106) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z2038,(R Z7015 u64 64),Z2038,Z2038⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64),Z4648⟩,⟨⟨(R Z966 u84 84),Z6078,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2325,(R Z7277 u64 64),Z2325,Z2325⟩,Z3548,(R (R Z5153 u86 86) u106 106)⟩,⟨⟨Z1313,Z6370,Z1313,Z1313⟩,⟨Z2681,(R (R Z7487 u47 47) u64 64),Z2681,Z2681⟩,Z3859,(R Z5311 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5333 u90 90) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 (R u91 Z1375 91) 92),(R Z6390 u47 47),(R u92 (R u91 Z1375 91) 92),(R u92 (R u91 Z1375 91) 92)⟩,⟨(R (R Z2717 u84 84) u124 124),Z7574,(R (R Z2717 u84 84) u124 124),(R (R Z2717 u84 84) u124 124)⟩,Z3868⟩,⟨⟨(R u65 Z202 65),(R Z5567 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1771,(R Z6702 u47 47),Z1771,Z1771⟩,⟨Z2908,(R Z7793 u64 64),Z2908,Z2908⟩,(R Z4300 u90 90)⟩,⟨⟨(R u78 Z631 78),(R Z5798 u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z2056 u38 38),Z7023,(R Z2056 u38 38),(R Z2056 u38 38)⟩,Z3211,(R Z4656 u112 112)⟩,⟨⟨(R u4 Z986 4),(R Z6098 u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2345,(R Z7286 u64 64),Z2345,Z2345⟩,Z3591,(R (R Z5162 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5383 u90 90) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1505,Z6470,Z1505,Z1505⟩,⟨(R u117 Z2744 117),(R (R Z7651 u64 64) u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4124 u86 86)⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R (R Z5714 u103 103) u106 106) u124 124),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u4 Z1828 4),(R Z6878 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z2933 121),(R Z7836 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4528 u103 103) u112 112)⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5834,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z2149,(R Z7133 u94 94),Z2149,Z2149⟩,(R (R (R Z3311 u112 112) u124 124) u126 126),(R Z4710 u124 124)⟩,⟨⟨Z1098,Z6174,Z1098,Z1098⟩,⟨Z2467,Z7364,Z2467,Z2467⟩,Z3684,(R (R Z5184 u86 86) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z5408 u90 90),Z88,Z88⟩,⟨(R u91 Z1590 91),(R (R Z6566 u64 64) u94 94),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z7735 u94 94),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,(R Z4175 u86 86)⟩,⟨⟨(R u68 Z367 68),(R (R Z5747 u103 103) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u68 Z1864 68),Z6927,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u62 (R u57 Z2951 57) 62),(R (R Z4563 u106 106) u112 112)⟩,⟨⟨Z758,Z5954,Z758,Z758⟩,⟨Z2237,(R Z7192 u94 94),Z2237,Z2237⟩,Z3378,(R (R Z5080 u86 86) u90 90)⟩,⟨⟨Z1176,Z6242,Z1176,Z1176⟩,⟨Z2582,(R Z7431 u47 47),Z2582,Z2582⟩,Z3737,(R Z5232 u124 124)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5544 u106 106) u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u65 Z1689 65),Z6638,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2843 117),(R (R (R Z7767 u47 47) u64 64) u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4240⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5771 u106 106) u112 112) u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u102 Z1971 102),(R Z6992 u94 94),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u121 Z3039 121),(R Z4611 u124 124)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6026 u64 64),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z7256 u64 64) u94 94),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3493,(R (R (R Z5138 u86 86) u103 103) u106 106)⟩,⟨⟨(R u57 Z1244 57),Z6322,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2661,(R Z7473 u64 64),Z2661,Z2661⟩,Z3801,(R Z5289 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5365 u90 90) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1450,(R Z6410 u94 94),Z1450,Z1450⟩,⟨(R u53 Z2725 53),(R (R Z7596 u64 64) u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3876⟩,⟨⟨(R u65 Z214 65),(R Z5574 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1789,(R Z6738 u94 94),Z1789,Z1789⟩,⟨(R u57 Z2914 57),(R Z7811 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4380 u103 103)⟩,⟨⟨(R u78 Z635 78),(R Z5808 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z2083,(R Z7028 u47 47),Z2083,Z2083⟩,(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z4670 u112 112)⟩,⟨⟨(R u53 Z1032 53),Z6114,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2349,(R (R Z7291 u47 47) u64 64),Z2349,Z2349⟩,Z3603,(R Z5168 u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5390 u90 90) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6489 u64 64),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u117 Z2749 117),(R Z7666 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R (R Z4128 u86 86) u90 90)⟩,⟨⟨(R u4 Z339 4),(R (R Z5722 u103 103) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u4 Z1836 4),(R Z6900 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2938 121),(R (R Z7841 u47 47) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4536 u103 103)⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5842 u112 112),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z2189,(R Z7144 u64 64),Z2189,Z2189⟩,Z3337,(R Z4728 u124 124)⟩,⟨⟨Z1135,(R Z6194 u94 94),Z1135,Z1135⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z7389 u47 47),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3696,(R (R Z5191 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5414 u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 (R u92 Z1637 92) 96),Z6581,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨(R u53 Z2808 53),(R Z7744 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4186 u86 86)⟩,⟨⟨Z384,(R Z5757 u106 106),Z384,Z384⟩,⟨(R u53 Z1887 53),Z6937,(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u57 Z2955 57),(R Z4574 u106 106)⟩,⟨⟨(R u1 Z814 1),Z5970,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2242,Z7197,Z2242,Z2242⟩,Z3413,(R (R (R Z5085 u86 86) u90 90) u124 124)⟩,⟨⟨Z1180,Z6266,Z1180,Z1180⟩,⟨Z2602,(R Z7448 u94 94),Z2602,Z2602⟩,Z3756,(R Z5263 u103 103)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5550 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1706,Z6654,Z1706,Z1706⟩,⟨Z2878,Z7778,Z2878,Z2878⟩,Z4252⟩,⟨⟨(R u91 Z535 91),(R (R Z5776 u106 106) u124 124),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u102 Z1975 102),Z7003,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R (R Z3074 u28 28) u64 64),(R Z4624 u112 112)⟩,⟨⟨(R Z938 u27 27),Z6042,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z7262 u47 47),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,Z3505,(R (R Z5144 u86 86) u103 103)⟩,⟨⟨(R u121 (R u91 Z1276 91) 121),(R Z6338 u47 47),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2667,(R Z7478 u64 64),Z2667,Z2667⟩,Z3827,(R Z5294 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5372 u90 90) u103 103),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1471 u61 61),Z6426,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7615 u47 47),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3880⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z5580,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R Z1814 u103 103),(R Z6805 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u57 Z2921 57),(R Z7824 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4406⟩,⟨⟨(R u78 Z682 78),(R Z5817 u112 112),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u121 Z2121 121),(R (R Z7035 u47 47) u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3247,Z4678⟩,⟨⟨(R u117 Z1065 117),Z6138,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u102 (R u78 Z2383 78) 102),(R Z7304 u47 47),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,Z3633,(R (R Z5174 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5398 u90 90) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u15 Z1569 15),(R Z6538 u94 94),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2753,(R Z7677 u64 64),Z2753,Z2753⟩,(R (R Z4148 u86 86) u103 103)⟩,⟨⟨(R u4 Z346 4),(R Z5731 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u68 Z1851 68),Z6908,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2943 121),(R Z7845 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4544 u103 103) u124 124)⟩,⟨⟨(R u15 Z710 15),(R (R Z5851 u112 112) u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z2219,(R Z7169 u64 64),Z2219,Z2219⟩,Z3353,(R Z5067 u86 86)⟩,⟨⟨Z1155,Z6214,Z1155,Z1155⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7394 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3721,(R Z5207 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5535 u103 103) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1641 96),Z6602,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u53 Z2818 53),(R Z7755 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4200⟩,⟨⟨(R u65 Z415 65),(R Z5762 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u117 Z1914 117),(R Z6943 u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z3001 57),(R Z4586 u106 106)⟩,⟨⟨Z869,(R Z5990 u94 94),Z869,Z869⟩,⟨Z2254,(R Z7212 u47 47),Z2254,Z2254⟩,Z3420,(R Z5106 u86 86)⟩,⟨⟨(R Z1203 u32 32),Z6286,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2613,Z7455,Z2613,Z2613⟩,Z3763,(R (R Z5270 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5556 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1734 u38 38),(R Z6670 u64 64),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2892,Z7783,Z2892,Z2892⟩,(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R u4 Z555 4),(R Z5782 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1998 u47 47),Z7007,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 (R u117 Z3148 117) 121),(R Z4638 u124 124)⟩,⟨⟨Z956,(R Z6062 u94 94),Z956,Z956⟩,⟨(R (R Z2321 u47 47) u61 61),Z7272,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3539,(R (R Z5149 u86 86) u106 106)⟩,⟨⟨Z1305,Z6354,Z1305,Z1305⟩,⟨Z2674,(R Z7483 u47 47),Z2674,Z2674⟩,Z3837,Z5303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5376 u90 90) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1496 u94 94),(R Z6446 u64 64),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u117 Z2740 117),(R Z7622 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3884⟩,⟨⟨(R u15 Z301 15),(R (R Z5708 u103 103) u106 106),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1818,(R Z6853 u47 47),Z1818,Z1818⟩,⟨(R u57 Z2928 57),(R (R Z7831 u47 47) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4514 u103 103) u106 106)⟩,⟨⟨(R u78 Z689 78),(R Z5822 u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u121 Z2128 121),Z7076,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3260,Z4694⟩,⟨⟨Z1087,Z6154,Z1087,Z1087⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z7353 u94 94),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3642,(R Z5179 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5403 u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 Z1583 96),(R Z6550 u94 94),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7682 u47 47),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,(R (R Z4164 u86 86) u112 112)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5735 u103 103) u112 112) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u68 Z1859 68),(R Z6914 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u62 (R u57 Z2947 57) 62),(R Z4552 u103 103)⟩,⟨⟨(R u15 Z717 15),(R Z5863 u124 124),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z2228,Z7179,Z2228,Z2228⟩,Z3372,(R (R Z5074 u86 86) u90 90)⟩,⟨⟨Z1165,Z6226,Z1165,Z1165⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7420 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3727,Z5227⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z5539 u103 103) u124 124),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u96 (R u92 Z1651 92) 96),Z6622,(R u96 (R u92 Z1651 92) 96),(R u96 (R u92 Z1651 92) 96)⟩,⟨(R u53 Z2822 53),(R (R Z7760 u47 47) u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4222⟩,⟨⟨(R u65 Z430 65),(R Z5767 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u102 Z1963 102),(R Z6970 u64 64),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u57 Z3013 57),Z4604⟩,⟨⟨Z889,Z6006,Z889,Z889⟩,⟨Z2267,(R Z7248 u94 94),Z2267,Z2267⟩,Z3470,(R Z5110 u86 86)⟩,⟨⟨(R u96 Z1228 96),Z6302,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2639,(R Z7460 u64 64),Z2639,Z2639⟩,Z3780,(R Z5278 u112 112)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5562,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u102 Z1739 102),(R Z6686 u64 64),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2904,(R Z7788 u47 47),Z2904,Z2904⟩,(R (R Z4286 u90 90) u112 112)⟩,⟨⟨Z599,(R Z5789 u112 112),Z599,Z599⟩,⟨Z2047,Z7016,Z2047,Z2047⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z4650 u112 112)⟩,⟨⟨(R u4 Z973 4),Z6082,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2334,Z7279,Z2334,Z2334⟩,Z3550,(R (R (R Z5154 u86 86) u106 106) u124 124)⟩,⟨⟨(R u92 (R u91 Z1369 91) 92),Z6374,(R u92 (R u91 Z1369 91) 92),(R u92 (R u91 Z1369 91) 92)⟩,⟨Z2693,(R Z7511 u64 64),Z2693,Z2693⟩,Z3860,(R (R Z5329 u90 90) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5336 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u92 (R u91 Z1377 91) 92),Z6394,(R u92 (R u91 Z1377 91) 92),(R u92 (R u91 Z1377 91) 92)⟩,⟨(R (R Z2718 u84 84) u124 124),(R Z7575 u47 47),(R (R Z2718 u84 84) u124 124),(R (R Z2718 u84 84) u124 124)⟩,Z3873⟩,⟨⟨(R u65 Z206 65),(R Z5568 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1773,(R (R Z6706 u47 47) u64 64),Z1773,Z1773⟩,⟨Z2909,(R (R Z7795 u47 47) u64 64),Z2909,Z2909⟩,(R (R Z4302 u90 90) u124 124)⟩,⟨⟨(R u78 Z632 78),(R (R Z5799 u112 112) u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u102 Z2068 102),(R Z7024 u47 47),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z4659 u112 112)⟩,⟨⟨(R u4 Z989 4),Z6102,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2346,(R Z7287 u47 47),Z2346,Z2346⟩,Z3594,(R Z5164 u86 86)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5386 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u62 Z1507 62),Z6474,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u117 Z2745 117),Z7656,(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R (R Z4125 u86 86) u90 90)⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z5716 u103 103) u106 106),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u4 Z1831 4),(R (R Z6882 u47 47) u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2934 121),(R Z7837 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4530 u103 103)⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5836 u124 124),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z2151,(R (R Z7134 u47 47) u94 94),Z2151,Z2151⟩,Z3321,(R Z4712 u124 124)⟩,⟨⟨Z1101,Z6178,Z1101,Z1101⟩,⟨Z2469,Z7365,Z2469,Z2469⟩,Z3690,(R Z5186 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5409 u90 90) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z1592 91),(R (R Z6568 u64 64) u94 94),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z7738 u47 47) u94 94),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,(R Z4176 u86 86)⟩,⟨⟨(R u68 Z373 68),(R Z5753 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1865,(R Z6929 u47 47),Z1865,Z1865⟩,(R u62 (R u57 Z2952 57) 62),(R (R Z4564 u106 106) u112 112)⟩,⟨⟨(R u15 Z765 15),Z5958,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2239,Z7193,Z2239,Z2239⟩,Z3380,(R (R (R Z5081 u86 86) u90 90) u112 112)⟩,⟨⟨Z1177,Z6246,Z1177,Z1177⟩,⟨Z2585,(R Z7433 u64 64),Z2585,Z2585⟩,Z3738,Z5234⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5546 u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u65 Z1694 65),(R Z6642 u47 47),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2845 117),(R (R Z7768 u64 64) u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4242 u124 124)⟩,⟨⟨(R Z462 u14 14),(R (R Z5773 u106 106) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u102 Z1972 102),(R Z6997 u94 94),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4612 u124 124)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z6030,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z7259,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,Z3495,(R (R Z5140 u86 86) u103 103)⟩,⟨⟨(R u57 Z1253 57),Z6326,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2662,Z7475,Z2662,Z2662⟩,Z3806,Z5291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5366 u90 90) u103 103) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1459,Z6414,Z1459,Z1459⟩,⟨(R u53 Z2728 53),Z7601,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3877⟩,⟨⟨(R u65 Z219 65),Z5576,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1793,(R Z6761 u47 47),Z1793,Z1793⟩,⟨(R u57 Z2916 57),(R Z7814 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4384 u106 106)⟩,⟨⟨(R Z651 u79 79),(R Z5811 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u57 Z2086 57),(R Z7030 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3237 u47 47) u61 61),(R Z4672 u112 112)⟩,⟨⟨(R u53 Z1038 53),Z6118,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u62 Z2351 62),(R Z7297 u94 94),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3613,(R (R Z5169 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5393 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1553,(R Z6490 u64 64),Z1553,Z1553⟩,⟨(R u117 Z2750 117),(R Z7672 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R Z4134 u86 86)⟩,⟨⟨(R u4 Z340 4),(R (R Z5725 u103 103) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u4 Z1837 4),Z6901,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 Z2939 121),(R Z7842 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4538 u103 103)⟩,⟨⟨(R u15 Z706 15),(R Z5843 u112 112),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z2198,(R Z7151 u64 64),Z2198,Z2198⟩,Z3341,(R (R Z5057 u86 86) u90 90)⟩,⟨⟨Z1137,Z6202,Z1137,Z1137⟩,⟨(R (R Z2478 u47 47) u64 64),Z7390,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3710,(R Z5194 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5416 u90 90) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 (R u92 Z1638 92) 96),Z6582,(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨(R u53 Z2809 53),(R (R Z7747 u64 64) u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4188 u86 86)⟩,⟨⟨Z387,(R (R Z5758 u106 106) u124 124),Z387,Z387⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6940,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u57 Z2956 57),(R Z4576 u106 106)⟩,⟨⟨(R u65 Z840 65),Z5974,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2243,Z7198,Z2243,Z2243⟩,Z3415,(R (R Z5087 u86 86) u90 90)⟩,⟨⟨Z1181,Z6270,Z1181,Z1181⟩,⟨Z2606,(R Z7449 u94 94),Z2606,Z2606⟩,Z3758,(R Z5264 u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5552 u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1712,Z6658,Z1712,Z1712⟩,⟨(R Z2880 u64 64),(R Z7779 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4258 u90 90)⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5778 u106 106),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u102 Z1976 102),Z7004,(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R (R Z3075 u28 28) u64 64),Z4626⟩,⟨⟨(R Z941 u27 27),Z6046,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z2318 u47 47) u61 61),(R Z7264 u64 64),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,Z3531,(R (R (R Z5145 u86 86) u103 103) u124 124)⟩,⟨⟨(R u121 (R u91 Z1277 91) 121),Z6342,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2668,(R Z7480 u47 47),Z2668,Z2668⟩,Z3829,(R (R Z5295 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5373 u90 90) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1472 u61 61),Z6430,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u117 Z2737 117),(R Z7617 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3881⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R Z5581 u124 124),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1815,(R Z6815 u47 47),Z1815,Z1815⟩,⟨(R u57 Z2922 57),(R Z7826 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4408⟩,⟨⟨(R u78 Z683 78),(R Z5818 u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u121 Z2123 121),(R Z7036 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3257,Z4680⟩,⟨⟨(R u117 Z1067 117),Z6142,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2439,(R Z7306 u64 64),Z2439,Z2439⟩,Z3635,(R (R (R Z5175 u86 86) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5399 u90 90) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u15 Z1573 15),(R Z6542 u94 94),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u53 Z2754 53),Z7678,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R (R Z4150 u86 86) u106 106)⟩,⟨⟨(R u4 Z347 4),(R (R Z5732 u103 103) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u68 Z1853 68),Z6911,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2944 121),(R (R Z7847 u47 47) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4549 u103 103)⟩,⟨⟨(R u15 Z711 15),Z5856,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z2220,(R (R Z7171 u47 47) u64 64),Z2220,Z2220⟩,Z3355,(R Z5069 u86 86)⟩,⟨⟨Z1158,Z6218,Z1158,Z1158⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7396 u47 47) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3722,(R Z5224 u103 103)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z5536 u103 103),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u96 Z1642 96),Z6606,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u53 Z2819 53),(R (R Z7756 u47 47) u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4210 u103 103)⟩,⟨⟨(R u65 Z418 65),(R Z5763 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u117 Z1917 117),(R Z6945 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z3002 57),(R Z4588 u106 106)⟩,⟨⟨Z877,Z5994,Z877,Z877⟩,⟨Z2255,(R Z7224 u47 47),Z2255,Z2255⟩,Z3424,(R Z5107 u86 86)⟩,⟨⟨(R Z1207 u32 32),(R Z6290 u64 64),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2623,Z7456,Z2623,Z2623⟩,Z3775,(R Z5273 u106 106)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u84 84),Z5558,(R (R (R u68 Z174 68) u76 76) u84 84),(R (R (R u68 Z174 68) u76 76) u84 84)⟩,⟨(R Z1735 u38 38),Z6674,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2898,(R Z7784 u47 47),Z2898,Z2898⟩,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨(R u4 Z557 4),(R (R Z5783 u106 106) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z2001 u47 47),(R Z7008 u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 (R u117 Z3149 117) 121),(R Z4640 u124 124)⟩,⟨⟨(R u91 Z958 91),Z6070,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2322,Z7274,Z2322,Z2322⟩,Z3540,(R (R (R Z5150 u86 86) u106 106) u112 112)⟩,⟨⟨(R Z1310 u28 28),(R Z6362 u94 94),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2675,Z7484,Z2675,Z2675⟩,Z3854,(R Z5307 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5378 u90 90) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1497 u94 94),(R Z6454 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u117 Z2741 117),(R Z7624 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3885⟩,⟨⟨Z304,(R (R Z5709 u103 103) u106 106),Z304,Z304⟩,⟨(R u4 Z1822 4),(R Z6855 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7832 u64 64),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,(R (R Z4516 u103 103) u106 106)⟩,⟨⟨(R u78 Z691 78),Z5824,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z2140,(R Z7117 u64 64),Z2140,Z2140⟩,Z3261,Z4696⟩,⟨⟨Z1088,Z6162,Z1088,Z1088⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R Z7357 u94 94),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,Z3644,(R (R Z5180 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5404 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z6554 u94 94),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u53 Z2760 53),(R Z7684 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4167 u86 86)⟩,⟨⟨(R u68 Z361 68),(R (R Z5737 u103 103) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u68 Z1860 68),(R Z6916 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2948 57),(R Z4556 u106 106)⟩,⟨⟨(R u15 Z719 15),Z5865,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z2233,Z7183,Z2233,Z2233⟩,Z3373,(R (R (R Z5077 u86 86) u90 90) u103 103)⟩,⟨⟨Z1167,(R Z6230 u64 64),Z1167,Z1167⟩,⟨Z2560,Z7428,Z2560,Z2560⟩,Z3729,(R Z5228 u112 112)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5541 u103 103),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u96 Z1652 96),(R Z6626 u64 64),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u117 Z2833 117),(R (R Z7762 u64 64) u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R Z4228 u112 112)⟩,⟨⟨(R u65 Z431 65),(R (R Z5768 u106 106) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u102 Z1965 102),Z6978,(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u121 Z3036 121),Z4608⟩,⟨⟨Z890,Z6010,Z890,Z890⟩,⟨Z2268,(R Z7251 u94 94),Z2268,Z2268⟩,Z3471,(R Z5111 u86 86)⟩,⟨⟨(R (R Z1231 u84 84) u86 86),(R Z6310 u94 94),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2649,Z7462,Z2649,Z2649⟩,Z3784,(R Z5282 u124 124)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z5563 u124 124),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u102 Z1744 102),(R Z6690 u47 47),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2905,Z7789,Z2905,Z2905⟩,(R (R Z4288 u90 90) u112 112)⟩,⟨⟨(R u15 Z612 15),Z5792,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z2052 u38 38),(R Z7019 u47 47),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z4651 u112 112)⟩,⟨⟨(R u4 Z976 4),Z6086,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2336,(R Z7280 u47 47),Z2336,Z2336⟩,Z3566,(R (R Z5156 u86 86) u106 106)⟩,⟨⟨(R u92 (R u91 Z1370 91) 92),Z6378,(R u92 (R u91 Z1370 91) 92),(R u92 (R u91 Z1370 91) 92)⟩,⟨(R (R Z2714 u84 84) u124 124),(R (R Z7530 u64 64) u94 94),(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩,Z3861,(R (R Z5330 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5337 u90 90) u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1393 91),(R Z6398 u64 64),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u53 Z2721 53),(R Z7577 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3874⟩,⟨⟨(R u65 Z212 65),(R (R Z5569 u112 112) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1782,(R Z6710 u64 64),Z1782,Z1782⟩,⟨Z2910,(R Z7796 u64 64),Z2910,Z2910⟩,(R (R Z4304 u90 90) u124 124)⟩,⟨⟨(R u78 Z633 78),(R Z5801 u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u102 Z2072 102),(R Z7026 u64 64),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R (R Z3233 u61 61) u64 64),(R Z4660 u112 112)⟩,⟨⟨Z1023,Z6106,Z1023,Z1023⟩,⟨Z2347,(R Z7289 u64 64),Z2347,Z2347⟩,Z3595,(R (R Z5165 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5387 u90 90) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u62 Z1509 62),Z6478,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u117 Z2747 117),(R Z7657 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R Z4126 u86 86) u90 90)⟩,⟨⟨Z334,(R Z5717 u103 103),Z334,Z334⟩,⟨(R u4 Z1833 4),Z6886,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z2936 121),Z7838,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4532 u103 103)⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5838 u112 112),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z2154,(R (R Z7136 u64 64) u94 94),Z2154,Z2154⟩,Z3325,Z4718⟩,⟨⟨Z1129,Z6182,Z1129,Z1129⟩,⟨Z2472,(R Z7367 u47 47),Z2472,Z2472⟩,Z3691,(R (R Z5187 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5411 u90 90),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1594,Z6570,Z1594,Z1594⟩,⟨Z2806,(R (R Z7740 u64 64) u94 94),Z2806,Z2806⟩,(R (R Z4178 u86 86) u124 124)⟩,⟨⟨(R u68 Z378 68),(R (R Z5754 u106 106) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u53 Z1883 53),(R Z6931 u64 64),(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u62 (R u57 Z2953 57) 62),(R Z4568 u106 106)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5962,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z2240,Z7195,Z2240,Z2240⟩,Z3382,(R (R Z5082 u86 86) u90 90)⟩,⟨⟨Z1178,(R Z6254 u94 94),Z1178,Z1178⟩,⟨Z2600,(R Z7444 u94 94),Z2600,Z2600⟩,Z3739,(R Z5260 u103 103)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5547 u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u65 Z1698 65),Z6646,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2847 117),(R Z7773 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4244 u124 124)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z5774 u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u102 Z1973 102),(R (R Z6998 u47 47) u94 94),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4622 u112 112)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z6034,(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),Z7260,(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124)⟩,Z3498,(R (R Z5142 u86 86) u103 103)⟩,⟨⟨(R u57 Z1254 57),Z6330,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2665,(R Z7476 u47 47),Z2665,Z2665⟩,Z3823,(R Z5292 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5369 u90 90) u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1469 u61 61),Z6418,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u53 Z2729 53),(R Z7602 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3878⟩,⟨⟨(R Z249 u14 14),Z5577,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1805,(R Z6790 u47 47),Z1805,Z1805⟩,⟨(R u57 Z2917 57),(R (R Z7816 u47 47) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4395 u112 112)⟩,⟨⟨(R u78 Z679 78),Z5813,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u57 Z2089 57),(R Z7031 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3243,Z4674⟩,⟨⟨(R u117 Z1062 117),Z6122,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u62 Z2354 62),Z7298,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3620,(R Z5171 u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5394 u90 90) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u15 Z1567 15),(R Z6492 u64 64),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u117 Z2751 117),Z7673,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4136 u86 86)⟩,⟨⟨(R u4 Z341 4),(R Z5727 u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u4 Z1838 4),Z6902,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2941 121),(R Z7843 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4540 u103 103)⟩,⟨⟨(R u15 Z707 15),(R (R Z5844 u112 112) u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z2210 u47 47),Z7165,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3351,(R Z5059 u86 86)⟩,⟨⟨Z1146,Z6206,Z1146,Z1146⟩,⟨Z2507,(R Z7391 u64 64),Z2507,Z2507⟩,Z3718,(R (R Z5201 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5532 u103 103) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 (R u92 Z1639 92) 96),Z6594,(R u96 (R u92 Z1639 92) 96),(R u96 (R u92 Z1639 92) 96)⟩,⟨(R u53 Z2810 53),(R (R Z7753 u64 64) u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4190 u90 90)⟩,⟨⟨(R u1 Z389 1),(R Z5760 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6941,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),(R (R Z4578 u106 106) u124 124)⟩,⟨⟨(R u65 Z845 65),Z5978,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2245,(R Z7199 u47 47),Z2245,Z2245⟩,Z3417,(R (R Z5104 u86 86) u103 103)⟩,⟨⟨Z1182,Z6274,Z1182,Z1182⟩,⟨Z2609,(R (R Z7450 u47 47) u94 94),Z2609,Z2609⟩,Z3759,(R (R Z5265 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5554,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1720,(R Z6662 u47 47),Z1720,Z1720⟩,⟨(R Z2881 u64 64),(R Z7781 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4270 u90 90) u103 103)⟩,⟨⟨(R u4 Z548 4),(R Z5779 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1978,Z7005,Z1978,Z1978⟩,(R (R Z3078 u28 28) u64 64),Z4634⟩,⟨⟨(R Z942 u27 27),Z6050,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z2319 u47 47) u61 61),Z7266,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,Z3534,(R (R Z5147 u86 86) u103 103)⟩,⟨⟨(R u121 Z1279 121),(R Z6346 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2670,Z7481,Z2670,Z2670⟩,Z3830,(R Z5297 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5374 u90 90) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1473 u61 61),Z6434,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u117 Z2738 117),Z7618,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3882⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z5583,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R Z1816 u103 103),(R Z6828 u64 64),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u57 Z2926 57),(R Z7827 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4412 u124 124)⟩,⟨⟨(R u78 Z685 78),(R Z5819 u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u121 Z2125 121),Z7047,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3258,(R Z4682 u124 124)⟩,⟨⟨(R u117 Z1069 117),Z6146,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z7329 u47 47),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3637,(R (R Z5177 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5400 u90 90) u112 112) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z6546 u94 94),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7679 u47 47),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,(R (R Z4152 u86 86) u106 106)⟩,⟨⟨(R u4 Z351 4),(R (R Z5733 u103 103) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u68 Z1854 68),Z6912,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2945 121),(R (R Z7850 u47 47) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4550 u103 103)⟩,⟨⟨(R u15 Z713 15),Z5859,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z2222,Z7173,Z2222,Z2222⟩,Z3357,(R (R Z5070 u86 86) u124 124)⟩,⟨⟨Z1161,(R Z6222 u47 47),Z1161,Z1161⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7417,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3725,(R Z5225 u106 106)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z5537 u103 103),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u96 (R u92 Z1649 92) 96),Z6610,(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨(R u53 Z2820 53),(R (R Z7758 u64 64) u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4212 u103 103)⟩,⟨⟨(R u65 Z424 65),(R Z5764 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u102 Z1961 102),(R Z6958 u64 64),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u57 Z3010 57),(R Z4596 u112 112)⟩,⟨⟨Z882,Z5998,Z882,Z882⟩,⟨Z2264,(R Z7235 u47 47),Z2264,Z2264⟩,Z3430,(R (R Z5108 u86 86) u112 112)⟩,⟨⟨(R Z1208 u32 32),Z6294,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2634,Z7457,Z2634,Z2634⟩,Z3776,(R (R Z5274 u106 106) u124 124)⟩⟩,⟨⟨⟨Z175,(R Z5559 u112 112),Z175,Z175⟩,⟨Z1736,(R Z6678 u47 47),Z1736,Z1736⟩,⟨Z2902,(R Z7786 u64 64),Z2902,Z2902⟩,(R Z4278 u90 90)⟩,⟨⟨(R u4 Z561 4),(R Z5785 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z2030,Z7010,Z2030,Z2030⟩,(R u62 Z3178 62),Z4646⟩,⟨⟨(R u91 Z961 91),Z6074,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2323,(R Z7275 u47 47),Z2323,Z2323⟩,Z3546,(R (R Z5151 u86 86) u106 106)⟩,⟨⟨(R Z1311 u28 28),Z6366,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2677,(R Z7485 u64 64),Z2677,Z2677⟩,Z3858,Z5309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5379 u90 90) u106 106) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1498 u94 94),Z6462,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u117 Z2742 117),(R Z7626 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z3946 u112 112)⟩,⟨⟨(R Z328 u79 79),(R (R (R Z5710 u103 103) u106 106) u112 112),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u4 Z1825 4),(R Z6873 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2930 121),(R Z7834 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4520 u103 103)⟩,⟨⟨(R u78 Z693 78),Z5828,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z2145,(R Z7129 u94 94),Z2145,Z2145⟩,Z3263,(R Z4698 u124 124)⟩,⟨⟨Z1090,(R Z6166 u64 64),Z1090,Z1090⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R Z7359 u47 47) u94 94),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,Z3649,(R Z5182 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5405 u90 90) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z6558 u47 47) u94 94),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R (R Z7686 u47 47) u64 64),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,(R Z4172 u86 86)⟩,⟨⟨(R u68 Z365 68),(R Z5743 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u68 Z1862 68),Z6917,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2949 57),(R Z4560 u106 106)⟩,⟨⟨(R u15 Z722 15),(R Z5867 u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z2234,(R Z7185 u47 47),Z2234,Z2234⟩,Z3375,(R (R (R Z5078 u86 86) u90 90) u106 106)⟩,⟨⟨Z1172,Z6234,Z1172,Z1172⟩,⟨Z2576,Z7429,Z2576,Z2576⟩,Z3733,Z5230⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5542 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6630,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u117 Z2834 117),(R (R Z7763 u47 47) u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z4236⟩,⟨⟨Z436,(R (R Z5769 u106 106) u112 112),Z436,Z436⟩,⟨(R u102 Z1967 102),(R Z6979 u47 47),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u121 Z3037 121),(R Z4609 u124 124)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z6018 u47 47),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z7253 u94 94),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3472,(R (R Z5112 u86 86) u124 124)⟩,⟨⟨Z1235,Z6314,Z1235,Z1235⟩,⟨Z2658,Z7470,Z2658,Z2658⟩,Z3787,(R Z5285 u112 112)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z5565,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1762 u106 106),Z6694,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2906,(R Z7790 u64 64),Z2906,Z2906⟩,(R Z4296 u90 90)⟩,⟨⟨(R u15 Z614 15),(R Z5793 u124 124),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z2053 u38 38),(R Z7021 u64 64),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z4652 u112 112)⟩,⟨⟨(R u4 Z980 4),(R Z6090 u47 47),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2342,(R Z7282 u64 64),Z2342,Z2342⟩,Z3568,(R (R Z5158 u86 86) u112 112)⟩,⟨⟨(R u92 (R u91 Z1372 91) 92),Z6382,(R u92 (R u91 Z1372 91) 92),(R u92 (R u91 Z1372 91) 92)⟩,⟨(R Z2715 u84 84),(R Z7536 u47 47),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3862,(R Z5331 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20160 ok20160)
