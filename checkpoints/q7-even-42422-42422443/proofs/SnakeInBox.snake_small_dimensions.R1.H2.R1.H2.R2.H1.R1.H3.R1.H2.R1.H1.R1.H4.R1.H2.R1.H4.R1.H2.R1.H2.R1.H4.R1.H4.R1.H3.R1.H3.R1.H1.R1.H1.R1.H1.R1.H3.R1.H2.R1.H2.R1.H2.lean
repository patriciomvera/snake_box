import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s26793 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16912539772) (lf 155655) (lf 155655)) (node (lf 11611234443) (lf 14362214486) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 1153029266142167052) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974899) (lf 1153040265016705092) (lf 974899) (lf 974899))) (node (node (lf 112711552835723) (lf 139649520484396) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318457376912) (lf 9371927891819419615318) (lf 97318457376912) (lf 97318457376912)) (node (lf 5839151127) (lf 140748628738068) (lf 5839151127) (lf 5839151127)) (lf 2072827)) (node (node (lf 1253527) (lf 98962489393204) (lf 1253527) (lf 1253527)) (node (lf 105015911276699) (lf 124809065988116) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523620383) (lf 6936768489915630878746) (lf 8523620383) (lf 8523620383)) (lf 3293463)) (node (node (lf 12013838499) (lf 125351037239350) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 140752723623998) (lf 56630687948871) (lf 56630687948871)) (node (lf 892971) (lf 1153022671488221232) (lf 892971) (lf 892971)) (lf 3424613))) (node (node (node (lf 1597603) (lf 7600842271570151194654) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 17046683744) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967695) (lf 990869989521260558) (lf 131405666967695) (lf 131405666967695)) (lf 8121131109)) (node (node (lf 113811198828687) (lf 927837185984872494) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339638464533) (lf 125351842578528) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769431) (lf 1044938474622779412) (lf 66526963769431) (lf 66526963769431)) (lf 1153060609606779068)) (node (node (lf 120409073868947) (lf 138550545711156) (lf 120409073868947) (lf 120409073868947)) (node (lf 8389107765) (lf 1022425977399590938) (lf 8389107765) (lf 8389107765)) (node (lf 53332555800657) (lf 7674728324857902694426) (lf 53332555800657) (lf 53332555800657)) (lf 3359023)) (node (node (lf 125906229502117) (lf 136351925076026) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286983) (lf 140754334449752) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 7969930285327948841008) (lf 1958059) (lf 1958059)) (lf 3441009))) (node (node (node (lf 1630343) (lf 9371909846634584522782) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 8412643151291691417676) (lf 1433647) (lf 1433647)) (node (lf 114912791199888) (lf 1153018271159943182) (lf 114912791199888) (lf 114912791199888)) (lf 17114800375)) (node (node (lf 11879456909) (lf 119858445107246) (lf 11879456909) (lf 11879456909)) (node (lf 31339772698647) (lf 9372063008604333998182) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733439179) (lf 8117261029244364079126) (lf 121510733439179) (lf 121510733439179)) (lf 17249059068)) (node (node (lf 6241624077) (lf 9150611980239078457396) (lf 6241624077) (lf 6241624077)) (node (lf 69823216705583) (lf 140752723410980) (lf 69823216705583) (lf 69823216705583)) (node (lf 1044961022799544484) (lf 1153018272636338212) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3309881)) (node (node (lf 1035920284480454790) (lf 981886979791339578) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638077641) (lf 1044912086343385100) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 7674737348549831868472) (lf 7315497005) (lf 7315497005)) (lf 3375485))) (node (node (node (lf 1646745) (lf 837764092583657516) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 9371909873022863589454) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564352197) (lf 936831191234035732) (lf 14564352197) (lf 14564352197)) (lf 136905775456473)) (node (node (lf 1237015) (lf 927837188266770478) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 1022421578547707918) (lf 101716906541208) (lf 101716906541208)) (node (lf 8389402717) (lf 1153024868766679062) (lf 8389402717) (lf 8389402717)) (lf 3162383)) (node (node (lf 12819095695) (lf 15435874358) (lf 12819095695) (lf 12819095695)) (node (lf 13624713411) (lf 1130517868027969592) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 1153022670817132582) (lf 62129454243941) (lf 62129454243941)) (lf 3457357)) (node (node (lf 12416524455) (lf 13691125836) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140421) (lf 7010555458514021908492) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735087) (lf 1153030368875036732) (lf 8523735087) (lf 8523735087)) (lf 1144013270325116980)))) (node (node (node (node (lf 286739) (lf 17046757502) (lf 286739) (lf 286739)) (node (lf 12550758539) (lf 14630518874) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 8117504218126684389388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056439) (lf 1153040265150922822) (lf 2056439) (lf 2056439))) (node (node (lf 918828891447050372) (lf 927836087681400876) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959857203) (lf 1144031961552781398) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415303) (lf 936845484885409812) (lf 135804250415303) (lf 135804250415303)) (lf 2072701)) (node (node (lf 1777817) (lf 7527109350565335220276) (lf 1777817) (lf 1777817)) (node (lf 9224227824150619963546) (lf 1022420479572934678) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523571279) (lf 1153018271965249562) (lf 8523571279) (lf 8523571279)) (lf 3195173)) (node (node (lf 8338730055520019054755) (lf 139646433230902) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 1022435875822960708) (lf 127007486189767) (lf 127007486189767)) (node (lf 811083) (lf 7969840213335401267248) (lf 811083) (lf 811083)) (lf 3424615))) (node (node (node (lf 303109) (lf 119857371365406) (lf 303109) (lf 303109)) (node (lf 103915728511117) (lf 138553766936676) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071971074416656526) (lf 6493947546356924235790) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 7852564533)) (node (node (lf 1187857) (lf 1026916379263418414) (lf 1187857) (lf 1187857)) (node (lf 103916265447603) (lf 1135033558256894048) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564384969) (lf 936856480001851412) (lf 14564384969) (lf 14564384969)) (lf 141304358953199)) (node (node (lf 981886983952621714) (lf 918833286473154612) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100906021037) (lf 1022435873004388378) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892579) (lf 7969930273233320935450) (lf 1892579) (lf 1892579)) (lf 3522863)) (node (node (lf 8412526040113556504708) (lf 918836585008037946) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028805) (lf 639588114242846732) (lf 7047028805) (lf 7047028805)) (node (lf 2056363) (lf 8117540266714912718896) (lf 2056363) (lf 2056363)) (lf 3391859))) (node (node (node (lf 598033) (lf 86868935573534) (lf 598033) (lf 598033)) (node (lf 34637770711055) (lf 981896876469731404) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107619411) (lf 7674692289463813898254) (lf 6107619411) (lf 6107619411)) (lf 17114783959)) (node (node (lf 14027202705) (lf 11677859886) (lf 14027202705) (lf 14027202705)) (node (lf 93696104703966975552176150) (lf 1022425976460066828) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1126020867820241050) (lf 8117315072439892623382) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3416479)) (node (node (lf 2080595991) (lf 12482723894) (lf 2080595991) (lf 2080595991)) (node (lf 69823216672799) (lf 1022421580158320678) (lf 69823216672799) (lf 69823216672799)) (node (lf 108203214782563847118798918) (lf 1153024869706203172) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473723)) (node (node (lf 2751782949) (lf 1026922976333529146) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 6493947545257412608012) (lf 6107537483) (lf 6107537483)) (node (lf 16980484301) (lf 8560280143281303289912) (lf 16980484301) (lf 16980484301)) (lf 3473789))) (node (node (node (lf 1812062219) (lf 102266124582956) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 9298140911126400680014) (lf 1450033) (lf 1450033)) (node (lf 14765719762) (lf 828746997589819412) (lf 14765719762) (lf 14765719762)) (lf 141303956185273)) (node (node (lf 84023517546408279848181766) (lf 8412679163596036030510) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136351858360472) (lf 1130517865209397262) (lf 136351858360472) (lf 136351858360472)) (node (lf 139103053766861) (lf 1153025968278323222) (lf 139103053766861) (lf 139103053766861)) (lf 3293455)) (node (node (lf 105014031999119) (lf 17046683702) (lf 105014031999119) (lf 105014031999119)) (node (lf 8338874188302428700867) (lf 1022421581634715708) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108807751456828358694338600) (lf 7674701309857208188966) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277145)) (node (node (lf 15637749925) (lf 119860592590926) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947140) (lf 6936804511016068513804) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911023) (lf 1153035866433257532) (lf 16040911023) (lf 16040911023)) (lf 12483354682)))) (node (node (node (node (lf 1138823) (lf 119855693824090) (lf 1138823) (lf 1138823)) (node (lf 33538393350181) (lf 136354072559706) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465223) (lf 1153040261258608652) (lf 5436465223) (lf 5436465223)) (node (lf 2056419) (lf 8560280156475442823248) (lf 2056419) (lf 2056419))) (node (node (lf 81605370651179753903570950) (lf 810743594062610478) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12148170915) (lf 119854284406874) (lf 12148170915) (lf 12148170915)) (node (lf 135804116066455) (lf 936849882931986452) (lf 135804116066455) (lf 135804116066455)) (lf 14020088513050138345532)) (node (node (lf 6107160603) (lf 113261777895476) (lf 6107160603) (lf 6107160603)) (node (lf 33539064504365) (lf 1022435872735952918) (lf 33539064504365) (lf 33539064504365)) (node (lf 5839118367) (lf 7010609509406131847194) (lf 5839118367) (lf 5839118367)) (lf 3162407)) (node (node (lf 88253503491431971867082756) (lf 112162668904506) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023109831) (lf 1022431477910601798) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958125) (lf 7969849220534656024624) (lf 1958125) (lf 1958125)) (lf 3359083))) (node (node (node (lf 1613957) (lf 7896134291938117009438) (lf 1613957) (lf 1613957)) (node (lf 130303739076749) (lf 138553901154406) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 1153011674090078222) (lf 53331750412365) (lf 53331750412365)) (lf 8121147479)) (node (node (lf 3288473613) (lf 102266258800686) (lf 3288473613) (lf 3288473613)) (node (lf 846777897163571364) (lf 1144052852273938528) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 136903762043033) (lf 990906273405468692) (lf 136903762043033) (lf 136903762043033)) (lf 9445881521099734106302)) (node (node (lf 4093861909) (lf 9298122882434240004148) (lf 4093861909) (lf 4093861909)) (node (lf 138551150198956) (lf 140754333941786) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731139018789) (lf 8117540254620284813338) (lf 57731139018789) (lf 57731139018789)) (lf 3424565)) (node (node (lf 56628003266595) (lf 927843784262795322) (lf 56628003266595) (lf 56628003266595)) (node (lf 13490512069) (lf 7674485122781442850828) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 7969840217733447778360) (lf 8389533805) (lf 8389533805)) (lf 3252619))) (node (node (node (lf 1384583) (lf 95669054717996) (lf 1384583) (lf 1384583)) (node (lf 97318524510351) (lf 112157703012428) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728707) (lf 8117423154432903200782) (lf 1728707) (lf 1728707)) (lf 66527500640313)) (node (node (lf 10403111059) (lf 7600977388355065577518) (lf 10403111059) (lf 10403111059)) (node (lf 31339772813337) (lf 140752723214348) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810525) (lf 1153018271696814102) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 2080563215) (lf 1116994970222805046) (lf 2080563215) (lf 2080563215)) (node (lf 140200551768223) (lf 1022418282294476848) (lf 140200551768223) (lf 140200551768223)) (node (lf 135805324288199) (lf 6789194543922755797030) (lf 135805324288199) (lf 135805324288199)) (lf 3547567)) (node (node (lf 3288670245) (lf 1144016568390123578) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 1153006176397639692) (lf 13758980235) (lf 13758980235)) (node (lf 7584211047) (lf 7969849227131725791292) (lf 7584211047) (lf 7584211047)) (lf 3408255))) (node (node (node (lf 13624254603) (lf 117659287601196) (lf 13624254603) (lf 13624254603)) (node (lf 11215841098488869093392) (lf 113257214640206) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761367) (lf 140747823333396) (lf 1761367) (lf 1761367)) (lf 1153058410315186360)) (node (node (lf 963853893275631750) (lf 1026916379263762478) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665770) (lf 124804904730644) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510305359) (lf 1153040261929697302) (lf 6510305359) (lf 6510305359)) (lf 3227925)) (node (node (lf 1294488) (lf 981897974504865846) (lf 1294488) (lf 1294488)) (node (lf 11953940561512800755716) (lf 1130524465366270012) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1117020816129425608) (lf 1153030367398641702) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3440987)) (node (node (lf 1400875) (lf 13825343566) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 7010609501709550452748) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129454063665) (lf 1153049060572987452) (lf 62129454063665) (lf 62129454063665)) (lf 13825531982)))) (node (node (node (node (lf 1335435) (lf 136347495694343) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 15435874400) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858300615) (lf 747675606019375118) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859763) (lf 1153049062452035672) (lf 1859763) (lf 1859763))) (node (node (lf 113810124972175) (lf 8043591159733843034158) (lf 113810124972175) (lf 113810124972175)) (node (lf 837768498751226002) (lf 9298276025712291807322) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108004270018969750) (lf 855787287454646292) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 141304224522429)) (node (node (lf 120407194820755) (lf 125356405981236) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570860077) (lf 1022408385213284378) (lf 68723570860077) (lf 68723570860077)) (node (lf 12913288357932333383710) (lf 8560136011600552755226) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3309863)) (node (node (lf 125905692565667) (lf 12483035194) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489772093574) (lf 1022438075651555408) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941675) (lf 8560172052492199690288) (lf 1941675) (lf 1941675)) (lf 3539307))) (node (node (node (lf 581639) (lf 9371873817837565493278) (lf 581639) (lf 581639)) (node (lf 8707655931444491223180) (lf 17046683760) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858316945) (lf 6789194530728616263694) (lf 114912858316945) (lf 114912858316945)) (lf 8523800631)) (node (node (lf 1187983) (lf 837765194645454894) (lf 1187983) (lf 1187983)) (node (lf 103366442524836) (lf 9298276031209849946212) (lf 103366442524836) (lf 103366442524836)) (node (lf 1794139) (lf 1044956066809085972) (lf 1794139) (lf 1794139)) (lf 141304359002361)) (node (node (lf 6241624091) (lf 98963563479092) (lf 6241624091) (lf 6241624091)) (node (lf 34638576148527) (lf 1022420480512458788) (lf 34638576148527) (lf 34638576148527)) (node (lf 130307766132933) (lf 1153049058291286042) (lf 130307766132933) (lf 130307766132933)) (lf 3424567)) (node (node (lf 88859811120685952419553286) (lf 963872581281824826) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399365) (lf 828739301008375820) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 7969849224932702535736) (lf 7315693645) (lf 7315693645)) (lf 3449251))) (node (node (node (lf 1253521) (lf 98967589650476) (lf 1253521) (lf 1253521)) (node (lf 131403519221903) (lf 963883576398102606) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 1153035863346249742) (lf 14430134419) (lf 14430134419)) (lf 13872496543862660726840)) (node (node (lf 14161240211) (lf 7896134300734210031662) (lf 14161240211) (lf 14161240211)) (node (lf 11511025036863824265240) (lf 1022407284896333838) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6241869901) (lf 7010609507207108591638) (lf 6241869901) (lf 6241869901)) (lf 3293449)) (node (node (lf 10671579279) (lf 14362001462) (lf 10671579279) (lf 10671579279)) (node (lf 139650795946142) (lf 140754334122032) (lf 139650795946142) (lf 139650795946142)) (node (lf 9076870068535266394278) (lf 1153018272770555942) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162439)) (node (node (lf 7046832169) (lf 119860458373196) (lf 7046832169) (lf 7046832169)) (node (lf 14698504387) (lf 7010510422517748121612) (lf 14698504387) (lf 14698504387)) (node (lf 8523735143) (lf 7674728343549600366652) (lf 8523735143) (lf 8523735143)) (lf 95666571755566))) (node (node (node (lf 13624369291) (lf 126455380754476) (lf 13624369291) (lf 13624369291)) (node (lf 97318524526737) (lf 1135020364117442638) (lf 97318524526737) (lf 97318524526737)) (node (lf 5973401671) (lf 855775192826560532) (lf 5973401671) (lf 5973401671)) (lf 1024123)) (node (node (lf 5972893719) (lf 1144009971320225838) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 124807320944660) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523620439) (lf 7010510430214329516058) (lf 8523620439) (lf 8523620439)) (lf 3162391)) (node (node (lf 2617548835) (lf 1144031961552699446) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 1022424880303865918) (lf 125907840344261) (lf 125907840344261)) (node (lf 1117020816129196200) (lf 1153042462026727462) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3318163)) (node (node (lf 3959808043) (lf 119861129461846) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301325) (lf 1153024868095590412) (lf 121510062301325) (lf 121510062301325)) (node (lf 974965) (lf 1153040264614051902) (lf 974965) (lf 974965)) (lf 1089632))))) (node (node (node (node (node (lf 155659) (lf 17046683653) (lf 155659) (lf 155659)) (node (lf 11745452195) (lf 136353804124246) (lf 11745452195) (lf 11745452195)) (node (lf 8117504253868195217548) (lf 7674737324360576057356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 1153042464039993412) (lf 811059) (lf 811059))) (node (node (lf 112711552868493) (lf 918828888426643500) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318323159184) (lf 1035945568885276758) (lf 97318323159184) (lf 97318323159184)) (node (lf 47834326425623) (lf 828759092217905172) (lf 47834326425623) (lf 47834326425623)) (lf 2089211)) (node (node (lf 12416393367) (lf 1035926877187260468) (lf 12416393367) (lf 12416393367)) (node (lf 105015911211163) (lf 124809334456340) (lf 105015911211163) (lf 105015911211163)) (node (lf 6107619407) (lf 7010555466210603302938) (lf 6107619407) (lf 6107619407)) (lf 3326231)) (node (node (lf 11476983971) (lf 126450683084854) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 140754334236734) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909411) (lf 7010609521500759752752) (lf 909411) (lf 909411)) (lf 3457381))) (node (node (node (lf 7158066364012550996100) (lf 10603642910) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 126459138850916) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071971074416656582) (lf 140747017977870) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 8121131061)) (node (node (lf 6420178585566483398790) (lf 963865983540707374) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538661720085) (lf 1135032458745249888) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769417) (lf 140750105313300) (lf 66526963769417) (lf 66526963769417)) (lf 1139548160517701820)) (node (node (lf 120409073868939) (lf 139650057355316) (lf 120409073868939) (lf 120409073868939)) (node (lf 8389107757) (lf 936833391532834842) (lf 8389107757) (lf 8389107757)) (node (lf 827491) (lf 1153029267081691162) (lf 827491) (lf 827491)) (lf 3408175)) (node (node (lf 6641602578041397330052) (lf 138550948364346) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028807) (lf 140752723869788) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 8117504237917893689392) (lf 1859787) (lf 1859787)) (lf 3457393))) (node (node (node (lf 204807) (lf 981871586628550686) (lf 204807) (lf 204807)) (node (lf 34637904994343) (lf 9150512914241415659596) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912791167120) (lf 7674674275065304383502) (lf 114912791167120) (lf 114912791167120)) (lf 16712130791)) (node (node (lf 14026940557) (lf 11677728814) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 124805710831654) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733439131) (lf 1153006177068728342) (lf 121510733439131) (lf 121510733439131)) (lf 17249059064)) (node (node (lf 1279072875734843404) (lf 1035926877858742324) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 69823216705567) (lf 1022413883576811558) (lf 69823216705567) (lf 69823216705567)) (node (lf 1062975421309026468) (lf 7674674287159932289060) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359035)) (node (node (lf 1035923583082487942) (lf 981886980865081402) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638143177) (lf 140746883760140) (lf 15638143177) (lf 15638143177)) (node (lf 16980484325) (lf 8117504242315940200504) (lf 16980484325) (lf 16980484325)) (lf 3391869))) (node (node (node (lf 1646761) (lf 11543167020) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 981897974907617358) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832787653) (lf 990874387567788052) (lf 14832787653) (lf 14832787653)) (lf 136905775456441)) (node (node (lf 84022336846697872777953286) (lf 9371873826633658515502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136351858458792) (lf 1022424877082640398) (lf 136351858458792) (lf 136351858458792)) (node (lf 8389369933) (lf 7674701301061115166742) (lf 8389369933) (lf 8389369933)) (lf 3211535)) (node (node (lf 87421577519247) (lf 917558) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624729795) (lf 972878681226281016) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 7010609516003201613862) (lf 66527500755045) (lf 66527500755045)) (lf 3490125)) (node (node (lf 15637749927) (lf 138552156323916) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 7674638245168773726220) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 7969930291925018607676) (lf 7449731119) (lf 7449731119)) (lf 117653515976709)))) (node (node (node (node (lf 548899) (lf 112159246516300) (lf 548899) (lf 548899)) (node (lf 6862972516324592599178) (lf 125358956118106) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 8560226075896518934540) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023651) (lf 1153042464174211142) (lf 2023651) (lf 2023651))) (node (node (lf 918828891648401540) (lf 981879283209945132) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3557187619) (lf 9372081014206750490710) (lf 3557187619) (lf 3557187619)) (node (lf 119311441649815) (lf 990888681219162132) (lf 119311441649815) (lf 119311441649815)) (lf 14020088513050675347548)) (node (node (lf 14564139161) (lf 8043618184630142189620) (lf 14564139161) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 1022424877619511318) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6107553823) (lf 6936804518712649908250) (lf 6107553823) (lf 6107553823)) (lf 3227941)) (node (node (lf 1351717) (lf 1144039658134208566) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 1044959921273897028) (lf 118211393151171) (lf 118211393151171)) (node (lf 811051) (lf 8117414165925346115632) (lf 811051) (lf 811051)) (lf 3457383))) (node (node (node (lf 565253) (lf 10603986974) (lf 565253) (lf 565253)) (node (lf 130304812916909) (lf 139653278580836) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071971074416623758) (lf 7010456380421731205134) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2023543)) (node (node (lf 1140973581) (lf 95665028251694) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740197) (lf 1144040757645852768) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711885015) (lf 936857579513495572) (lf 16711885015) (lf 16711885015)) (lf 141304358953151)) (node (node (lf 981886983952621706) (lf 927840485727911988) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 139100905971885) (lf 1130524463084568602) (lf 139100905971885) (lf 139100905971885)) (node (lf 1859779) (lf 8117504225823265783834) (lf 1859779) (lf 1859779)) (lf 3211569)) (node (node (lf 8412526040113757855876) (lf 918836586081779770) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973352521) (lf 6124958620587021942796) (lf 5973352521) (lf 5973352521)) (node (lf 1663147) (lf 1153040263674527792) (lf 1663147) (lf 1663147)) (lf 3424627))) (node (node (node (lf 79791760605869320014184452) (lf 1144001175227203614) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 9298140910026889052236) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107586627) (lf 1153024868229808142) (lf 6107586627) (lf 6107586627)) (lf 16577781975)) (node (node (lf 1543675923) (lf 136351119769646) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 1022431474018287628) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126020867820175514) (lf 1153012774138593302) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3514795)) (node (node (lf 2080595983) (lf 918836583665713206) (lf 2080595983) (lf 2080595983)) (node (lf 105015911243935) (lf 1022424878693253158) (lf 105015911243935) (lf 105015911243935)) (node (lf 108203214782563847118798886) (lf 1153035864822644772) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506491)) (node (node (lf 3288670247) (lf 102262098362426) (lf 3288670247) (lf 3288670247)) (node (lf 13893214411) (lf 6789095450437302304780) (lf 13893214411) (lf 13893214411)) (node (lf 16980484269) (lf 1153042463234687032) (lf 16980484269) (lf 16980484269)) (lf 3539325))) (node (node (node (lf 9597722763) (lf 837764095133827116) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688749) (lf 9371927887421373104206) (lf 62125695688749) (lf 62125695688749)) (node (lf 14497235140) (lf 936833390257324052) (lf 14497235140) (lf 14497235140)) (lf 141303956054201)) (node (node (lf 118208171548823) (lf 981880382721572910) (lf 118208171548823) (lf 118208171548823)) (node (lf 1116994424494424216) (lf 1022438071222370318) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16980353229) (lf 1153030366324899862) (lf 16980353229) (lf 16980353229)) (lf 3326223)) (node (node (lf 855771350710796430) (lf 927853678659469366) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 1022424880169648188) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 7969849215037097885734) (lf 136904835916005) (lf 136904835916005)) (lf 3293529)) (node (node (lf 12416589993) (lf 13825212494) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114947084) (lf 7674674273965792755724) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718415) (lf 1153040264479834172) (lf 17114718415) (lf 17114718415)) (lf 102263641866298)))) (node (node (node (node (lf 1204359) (lf 119855828041818) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 138553095848026) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 8560280119092047478796) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056403) (lf 1153042464845299792) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723237347941498886) (lf 98967723868206) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 1135026961187078234) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270019068102) (lf 990893079265738772) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 114852565098911132447113276)) (node (node (lf 6107389979) (lf 117659824472116) (lf 6107389979) (lf 6107389979)) (node (lf 4094124085) (lf 1022438071759241238) (lf 4094124085) (lf 4094124085)) (node (lf 8523538463) (lf 7674692296060883664922) (lf 8523538463) (lf 8523538463)) (lf 3211559)) (node (node (lf 88255274378863047984037892) (lf 113262180548666) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7896134315035445444742) (lf 1022435875957178438) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941731) (lf 8117423173124600873008) (lf 1941731) (lf 1941731)) (lf 3391851))) (node (node (node (lf 122887) (lf 8043708244528061857822) (lf 122887) (lf 122887)) (node (lf 130304812884109) (lf 139653412798566) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434573) (lf 6936723447322287325198) (lf 62127843434573) (lf 62127843434573)) (lf 8121147447)) (node (node (lf 5435957261) (lf 7600896323561772761134) (lf 5435957261) (lf 5435957261)) (node (lf 103366442524850) (lf 9298194966416557129828) (lf 103366442524850) (lf 103366442524850)) (node (lf 16711885001) (lf 140751447654420) (lf 16711885001) (lf 16711885001)) (lf 1153061709118619838)) (node (node (lf 6241345557) (lf 981883681256456244) (lf 6241345557) (lf 6241345557)) (node (lf 1135011022429913260) (lf 1022408385884373028) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076773038304280644) (lf 1153040262198132762) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473717)) (node (node (lf 56628540203047) (lf 927843785336537146) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 8117206980551277395980) (lf 14027399367) (lf 14027399367)) (node (lf 7584194637) (lf 8560136028093227171896) (lf 7584194637) (lf 7584194637)) (lf 3375481))) (node (node (node (lf 1646727) (lf 7527055302971760164908) (lf 1646727) (lf 1646727)) (node (lf 97318524477583) (lf 1135019264605683788) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728659) (lf 1153025967741452302) (lf 1728659) (lf 1728659)) (lf 13872496543863466164312)) (node (node (lf 12013723795) (lf 8043699246124900122670) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 140754333827084) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057755) (lf 7674674279463350894614) (lf 68725987057755) (lf 68725987057755)) (lf 3211529)) (node (node (lf 4228112407) (lf 1144016568389681206) (lf 4228112407) (lf 4228112407)) (node (lf 105015844126878) (lf 1022421580829409328) (lf 105015844126878) (lf 105015844126878)) (node (lf 128108608413863) (lf 6936768496512700645414) (lf 128108608413863) (lf 128108608413863)) (lf 3195205)) (node (node (lf 3825541157) (lf 9372062984415078187066) (lf 3825541157) (lf 3825541157)) (node (lf 13893198019) (lf 6936714439023520940044) (lf 13893198019) (lf 13893198019)) (node (lf 8523751535) (lf 8117423179721670639676) (lf 8523751535) (lf 8523751535)) (lf 3441023))) (node (node (node (lf 10403045515) (lf 119858310889516) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914795094032) (lf 1135020364117311566) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5973401683) (lf 792723697592205332) (lf 5973401683) (lf 5973401683)) (lf 1153058410315055288)) (node (node (lf 963857191877664902) (lf 1035923578652721198) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 94905178124558541550665754) (lf 124805575901204) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523620443) (lf 1153042460952985622) (lf 8523620443) (lf 8523620443)) (lf 3277077)) (node (node (lf 1294480) (lf 113256140750902) (lf 1294480) (lf 1294480)) (node (lf 13758931139) (lf 1044959920737026108) (lf 13758931139) (lf 13758931139)) (node (lf 1117020816129425576) (lf 8117504232420335550502) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3473755)) (node (node (lf 3154485291) (lf 136353267253326) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301381) (lf 7674692288364302270476) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488510992464) (lf 8117504245614475083838) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 14630821978)))) (node (node (node (node (lf 1597579) (lf 1117019159478976519) (lf 1597579) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 917600) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858300559) (lf 792711602964168718) (lf 114912858300559) (lf 114912858300559)) (node (lf 1728691) (lf 1153049062720471132) (lf 1728691) (lf 1728691))) (node (node (lf 113811198713999) (lf 8412526041208705155118) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482805) (lf 9372063002007264231514) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 882808885621522452) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139104127525053)) (node (node (lf 102815008776331) (lf 126455917625396) (lf 102815008776331) (lf 102815008776331)) (node (lf 8389107771) (lf 1022418280818081818) (lf 8389107771) (lf 8389107771)) (node (lf 6510321753) (lf 1153024869035114522) (lf 6510321753) (lf 6510321753)) (lf 3326247)) (node (node (lf 125906229436579) (lf 125356808634426) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 1044959922079203408) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 1153029268558086192) (lf 1958115) (lf 1958115)) (lf 3285391))) (node (node (node (lf 1171591) (lf 8043744273325080887326) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488486540) (lf 138555109113976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912791199944) (lf 6936768483318561112078) (lf 114912791199944) (lf 114912791199944)) (lf 7986798679)) (node (node (lf 11879456911) (lf 112161863598126) (lf 11879456911) (lf 11879456911)) (node (lf 31339772796967) (lf 9372063007504822370404) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869851) (lf 140752253059092) (lf 6241869851) (lf 6241869851)) (lf 141304291885304)) (node (node (lf 4093812749) (lf 1135006070466150452) (lf 4093812749) (lf 4093812749)) (node (lf 34638576148511) (lf 1022421580024102948) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108474179749) (lf 6789194542823244169252) (lf 128108474179749) (lf 128108474179749)) (lf 3473719)) (node (node (lf 127005338427555) (lf 963872582355566650) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 846753699786293260) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 8117423177522647384120) (lf 7315693613) (lf 7315693613)) (lf 3473785))) (node (node (node (lf 1384593) (lf 7600869300864496861228) (lf 1384593) (lf 1384593)) (node (lf 131404458746023) (lf 963883577471844430) (lf 131404458746023) (lf 131404458746023)) (node (lf 14698569923) (lf 1153040261392826382) (lf 14698569923) (lf 14698569923)) (lf 141303956300009)) (node (node (lf 945853788618670227) (lf 8043708253324154880046) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11511308765289616048152) (lf 1022408384407977998) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389369947) (lf 7305757412386998288406) (lf 8389369947) (lf 8389369947)) (lf 3326217)) (node (node (lf 12819095707) (lf 14630469686) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 1022420481854636088) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 7674674288259443916838) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211591)) (node (node (lf 7046897705) (lf 13690994764) (lf 7046897705) (lf 7046897705)) (node (lf 14698504331) (lf 7674593209172499939340) (lf 14698504331) (lf 14698504331)) (node (lf 7449927759) (lf 1153029269363392572) (lf 7449927759) (lf 7449927759)) (lf 963865986829303854))) (node (node (node (lf 7453250302387237781643) (lf 11543642156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 797232803100295312) (lf 981902372954128470) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 7986683991) (lf 936839987327189012) (lf 7986683991) (lf 7986683991)) (lf 1040507)) (node (node (lf 3825410069) (lf 9298194936729743179822) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559987) (lf 124807723646996) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510272543) (lf 7674593216869081333786) (lf 6510272543) (lf 6510272543)) (lf 3211543)) (node (node (lf 87650737709102135901454371) (lf 119853210615862) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15369609413) (lf 1130517868430622782) (lf 15369609413) (lf 15369609413)) (node (lf 1117020815994978472) (lf 6936804530807277813808) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3514795)) (node (node (lf 11745468587) (lf 14362083414) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 8117423153333391573004) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 1153042463637340222) (lf 958547) (lf 958547)) (lf 1106016))))) (node (node (node (node (node (lf 286731) (lf 17046741118) (lf 286731) (lf 286731)) (node (lf 12550791339) (lf 138552827412566) (lf 12550791339) (lf 12550791339)) (node (lf 8707800064226900869260) (lf 1153030365653811212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 1153049061109858372) (lf 679987) (lf 679987))) (node (node (lf 774698310208405636) (lf 918828889500385324) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 117655261151318) (lf 1466419) (lf 1466419)) (node (lf 5839052823) (lf 846773490995822612) (lf 5839052823) (lf 5839052823)) (lf 2056411)) (node (node (lf 14563877015) (lf 1135006070465806388) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 17181728788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8523571287) (lf 7674638252865355120666) (lf 8523571287) (lf 8523571287)) (lf 3490077)) (node (node (lf 12013854883) (lf 7516979254) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 1022425980218163268) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909387) (lf 7305757426680649449520) (lf 909387) (lf 909387)) (lf 3359079))) (node (node (node (lf 106501) (lf 102265185058846) (lf 106501) (lf 106501)) (node (lf 103915728511141) (lf 15301738596) (lf 103915728511141) (lf 103915728511141)) (node (lf 936862535504150670) (lf 1153003977508569102) (lf 936862535504150670) (lf 936862535504150670)) (lf 8389566565)) (node (node (lf 7600770206283894702214) (lf 981880382318624814) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93091568025198314593337380) (lf 1144039658134208608) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691792317210438467608) (lf 990896377800671252) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2089087)) (node (node (lf 837756402512576650) (lf 7600977391653600460852) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399665325) (lf 1022431474957811738) (lf 103916399665325) (lf 103916399665325)) (node (lf 843875) (lf 7674737332057157451802) (lf 843875) (lf 843875)) (lf 3440943)) (node (node (lf 8412490009117514285188) (lf 139650460008506) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416069) (lf 140754334482524) (lf 5436416069) (lf 5436416069)) (node (lf 1859755) (lf 8560226095687728234544) (lf 1859755) (lf 1859755)) (lf 3482023))) (node (node (node (lf 335879) (lf 981871587702292510) (lf 335879) (lf 335879)) (node (lf 26941189316623) (lf 9371873843126332932172) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912656949392) (lf 1153022669206519822) (lf 114912656949392) (lf 114912656949392)) (lf 16712130775)) (node (node (lf 1450129) (lf 125356003328046) (lf 1450129) (lf 1450129)) (node (lf 93696104730989123407855654) (lf 1022395190134030348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733373595) (lf 7305658333195195957270) (lf 121510733373595) (lf 121510733373595)) (lf 17249042680)) (node (node (lf 1302559) (lf 9150620987438333214772) (lf 1302559) (lf 1302559)) (node (lf 34638307647519) (lf 1022418281623388198) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892455) (lf 8560118002699601379364) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 1035923583015338118) (lf 9298140900131284402234) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 8117243009348296425484) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 1153035866164822072) (lf 15906676941) (lf 15906676941)) (lf 3416479))) (node (node (node (lf 7379454317793767374980) (lf 918828887084285996) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 981897975981359182) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832836805) (lf 140747554865172) (lf 14832836805) (lf 14832836805)) (lf 136905775325369)) (node (node (lf 84023517438318590189256710) (lf 8043744282121173909550) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136351858458776) (lf 1022425976594284558) (lf 136351858458776) (lf 136351858458776)) (node (lf 14832853197) (lf 7969849206241004863510) (lf 14832853197) (lf 14832853197)) (lf 3244303)) (node (node (lf 105014032031895) (lf 16643981366) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161600707) (lf 972878682836893752) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 7674692302657953431590) (lf 66528037642343) (lf 66528037642343)) (lf 3178841)) (node (node (lf 11879653541) (lf 139651667968076) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140365) (lf 8117360102938608271372) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114718439) (lf 8117504244514963456060) (lf 17114718439) (lf 17114718439)) (lf 9060483126)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963883579015348302) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 126458467762266) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1153035863212032012) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 8117540284307098763344) (lf 2023635) (lf 2023635))) (node (node (lf 1171471) (lf 94565516967980) (lf 1171471) (lf 1171471)) (node (lf 3959873587) (lf 1026940568519573594) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 140749299908628) (lf 135804250415255) (lf 135804250415255)) (lf 14020088513050675347516)) (node (node (lf 1269787) (lf 837768493180338228) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1022425977131155478) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523571231) (lf 8117396139432208695322) (lf 8523571231) (lf 8523571231)) (lf 3260709)) (node (node (lf 55528894275619) (lf 1144040757645852726) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007486173379) (lf 140752723673156) (lf 127007486173379) (lf 127007486173379)) (node (lf 614443) (lf 1153024870511509552) (lf 614443) (lf 614443)) (lf 3539303))) (node (node (node (lf 1155205) (lf 10604118046) (lf 1155205) (lf 1155205)) (node (lf 103915460010125) (lf 15435956326) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071970524325265550) (lf 7674539167076483022862) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8523817079)) (node (node (lf 3288473615) (lf 1135002771930923054) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995749) (lf 138546787516512) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384921) (lf 140750776483860) (lf 14564384921) (lf 14564384921)) (lf 141304358887615)) (node (node (lf 981886983751221386) (lf 9298086853637220974644) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916332548268) (lf 140747823931418) (lf 103916332548268) (lf 103916332548268)) (node (lf 1859747) (lf 8560226083593100328986) (lf 1859747) (lf 1859747)) (lf 3309873)) (node (node (lf 1368103) (lf 7896134307331279798330) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 6493893502061884063756) (lf 7047094345) (lf 7047094345)) (node (lf 9224444023323630321834) (lf 1153042462697816112) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473779))) (node (node (node (lf 1187975) (lf 1134993975838375966) (lf 1187975) (lf 1187975)) (node (lf 91277957943849737030778894) (lf 9371927886321861476428) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761491) (lf 7674701296663068655630) (lf 1761491) (lf 1761491)) (lf 1144050661371723990)) (node (node (lf 1812111379) (lf 138550143057966) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 1022435872064864268) (lf 1515577) (lf 1515577)) (node (lf 9224362949183415074970) (lf 7674638250666331865110) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3547567)) (node (node (lf 4228112411) (lf 981886979388424246) (lf 4228112411) (lf 4228112411)) (node (lf 140200551866543) (lf 1130517866820010022) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563297027211302) (lf 1153040262869221412) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522875)) (node (node (lf 3825541159) (lf 1135009369001033786) (lf 3825541159) (lf 3825541159)) (node (lf 13758980291) (lf 7674539165976971395084) (lf 13758980291) (lf 13758980291)) (node (lf 15906480301) (lf 7305766440476973973564) (lf 15906480301) (lf 15906480301)) (lf 3359103))) (node (node (node (lf 10403029131) (lf 112161729380396) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688721) (lf 1026933971449806926) (lf 62125695688721) (lf 62125695688721)) (node (lf 14765670596) (lf 990876586591076372) (lf 14765670596) (lf 14765670596)) (lf 136904835801273)) (node (node (lf 118208171532435) (lf 981880383795314734) (lf 118208171532435) (lf 118208171532435)) (node (lf 1531963) (lf 140752723230734) (lf 1531963) (lf 1531963)) (node (lf 138553297944780) (lf 8117504223624242528278) (lf 138553297944780) (lf 138553297944780)) (lf 3178773)) (node (node (lf 10604445840) (lf 112157702848566) (lf 10604445840) (lf 10604445840)) (node (lf 11953832472922519257092) (lf 1022425979681292348) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835915977) (lf 8117423167627042734118) (lf 136904835915977) (lf 136904835915977)) (lf 3342681)) (node (node (lf 15637815465) (lf 125358150811726) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114897932) (lf 8117396131735627300876) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718383) (lf 8560280145480326545468) (lf 17114718383) (lf 17114718383)) (lf 1116994970222804999)))) (node (node (node (node (lf 1335431) (lf 8926396512) (lf 1335431) (lf 1335431)) (node (lf 33538393350157) (lf 139652607492186) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465167) (lf 1153042460281896972) (lf 5436465167) (lf 5436465167)) (node (lf 2056371) (lf 1153049061915164752) (lf 2056371) (lf 2056371))) (node (node (lf 81605370723245044590043142) (lf 7527082325669036064814) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12550824099) (lf 1144034160576036954) (lf 12550824099) (lf 12550824099)) (node (lf 972895731106496662) (lf 1044936275599491092) (lf 972895731106496662) (lf 972895731106496662)) (lf 141304224653533)) (node (node (lf 50031738740763) (lf 119858847760436) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570860085) (lf 140752723296278) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523472927) (lf 7969840201240773361690) (lf 8523472927) (lf 8523472927)) (lf 3227943)) (node (node (lf 88255274414894044227608580) (lf 117660227125306) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486430125394151096454) (lf 140752723689542) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056429) (lf 1153025970023153712) (lf 2056429) (lf 2056429)) (lf 3457387))) (node (node (node (lf 188423) (lf 927828391100006430) (lf 188423) (lf 188423)) (node (lf 6936768500368374268044) (lf 16643981424) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192783) (lf 8117315068041846112270) (lf 62128917192783) (lf 62128917192783)) (lf 8523800679)) (node (node (lf 5436219409) (lf 7896044228741662457902) (lf 5436219409) (lf 5436219409)) (node (lf 101167217918116) (lf 9371981942711529554020) (lf 101167217918116) (lf 101167217918116)) (node (lf 16711884953) (lf 990910671452045332) (lf 16711884953) (lf 16711884953)) (lf 1153061709118554302)) (node (node (lf 4093861901) (lf 981883682330198068) (lf 4093861901) (lf 4093861901)) (node (lf 138551150149804) (lf 1022413883442593828) (lf 138551150149804) (lf 138551150149804)) (node (lf 107598678076773038304280612) (lf 8560280126788628873242) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359031)) (node (node (lf 88858040197222780681601030) (lf 9371873833230728282170) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 1152999579327774732) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 1153024871048380472) (lf 7584194605) (lf 7584194605)) (lf 3408249))) (node (node (node (lf 1187973) (lf 7895990184446622285868) (lf 1187973) (lf 1187973)) (node (lf 105015240155279) (lf 9298185946023162839116) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698602707) (lf 1153030365788028942) (lf 14698602707) (lf 14698602707)) (lf 13872496543863466164280)) (node (node (lf 14161207443) (lf 918829987938271278) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 124804099375118) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321755) (lf 8117396137233185439766) (lf 6510321755) (lf 6510321755)) (lf 3227913)) (node (node (lf 4228112399) (lf 13690830902) (lf 4228112399) (lf 4228112399)) (node (lf 139650796044462) (lf 1022424879364341808) (lf 139650796044462) (lf 139650796044462)) (node (lf 135805189808295) (lf 8117360117232259432486) (lf 135805189808295) (lf 135805189808295)) (lf 3227973)) (node (node (lf 7046766629) (lf 113263388508236) (lf 7046766629) (lf 7046766629)) (node (lf 14698537163) (lf 7674584201973245181964) (lf 14698537163) (lf 14698537163)) (node (lf 7584211023) (lf 8560145037491505184828) (lf 7584211023) (lf 7584211023)) (lf 3473791))) (node (node (node (lf 13624270987) (lf 11543511084) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914660876304) (lf 1144027563506270286) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106587207) (lf 846766893925957652) (lf 48934106587207) (lf 48934106587207)) (lf 1121531562716496056)) (node (node (lf 1677910037) (lf 95665028595758) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550600218) (lf 124806918242324) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510305311) (lf 1153049058022850582) (lf 6510305311) (lf 6510305311)) (lf 3293461)) (node (node (lf 10604445840) (lf 981902372551442486) (lf 10604445840) (lf 10604445840)) (node (lf 125907840311491) (lf 140752723607612) (lf 125907840311491) (lf 125907840311491)) (node (lf 1049465172316979368) (lf 1153035864956862502) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490139)) (node (node (lf 3959791659) (lf 138552290541646) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323589) (lf 7969840193544191967244) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510992432) (lf 1153035866567475262) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 14630838362)))) (node (node (node (node (lf 1335443) (lf 1144050653250650119) (lf 1335443) (lf 1335443)) (node (lf 103915728511147) (lf 16643981408) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405666967751) (lf 855761998686879758) (lf 131405666967751) (lf 131405666967751)) (lf 1126035161941164210)) (node (node (lf 96217938911371) (lf 810743597954924590) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538930286629) (lf 9372081016405773746266) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 936852081955274772) (lf 1777753) (lf 1777753)) (lf 1153060609606910172)) (node (node (lf 120407194820747) (lf 12080513076) (lf 120407194820747) (lf 120407194820747)) (node (lf 4094074925) (lf 1022420479841370138) (lf 4094074925) (lf 4094074925)) (node (lf 6510321745) (lf 8117423161029972967450) (lf 6510321745) (lf 6510321745)) (lf 3375405)) (node (node (lf 99517413531813) (lf 126456320278586) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528773) (lf 140752723771472) (lf 4899528773) (lf 4899528773)) (node (lf 2056431) (lf 7674737344151785357360) (lf 2056431) (lf 2056431)) (lf 3375473))) (node (node (node (lf 1237127) (lf 963857188119035934) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 139654620758136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 941365585509941392) (lf 7674638246268285353998) (lf 941365585509941392) (lf 941365585509941392)) (lf 7986798647)) (node (node (lf 14026940559) (lf 113261375242286) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930791) (lf 1144040757645934694) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107586587) (lf 140753058463764) (lf 6107586587) (lf 6107586587)) (lf 141304291885304)) (node (node (lf 6241296397) (lf 8486529193584326639668) (lf 6241296397) (lf 6241296397)) (node (lf 69823216705591) (lf 1022424878559035428) (lf 69823216705591) (lf 69823216705591)) (node (lf 1062977070778040516) (lf 6936768495413189017636) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3522871)) (node (node (lf 783718705347707014) (lf 9150548933142830039098) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012101) (lf 882782497342128140) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 1153025970560024632) (lf 8389501005) (lf 8389501005)) (lf 3187075))) (node (node (node (lf 1646737) (lf 7896017206044386557996) (lf 1646737) (lf 1646737)) (node (lf 7010555477762724118670) (lf 9150548944137946316878) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698569875) (lf 1153042460416114702) (lf 14698569875) (lf 14698569875)) (lf 141303956299993)) (node (node (lf 3556974613) (lf 927837187193028654) (lf 3556974613) (lf 3556974613)) (node (lf 136901614280873) (lf 1022413881966198798) (lf 136901614280873) (lf 136901614280873)) (node (lf 68725987057741) (lf 7674692293861860409366) (lf 68725987057741) (lf 68725987057741)) (lf 3195149)) (node (node (lf 10671546511) (lf 786486) (lf 10671546511) (lf 10671546511)) (node (lf 5570617411) (lf 1022421581366280248) (lf 5570617411) (lf 5570617411)) (node (lf 9076870067985174806694) (lf 8117396146029278461990) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260743)) (node (node (lf 11342766245) (lf 125358016593996) (lf 11342766245) (lf 11342766245)) (node (lf 8043708269824413548682) (lf 8117315066942334484492) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927727) (lf 7674737350748855124028) (lf 7449927727) (lf 7449927727)) (lf 95666572099630))) (node (node (node (lf 5167751181) (lf 136350985551916) (lf 5167751181) (lf 5167751181)) (node (lf 97318457409704) (lf 981902374027870294) (lf 97318457409704) (lf 97318457409704)) (node (lf 5973401623) (lf 990883183660941332) (lf 5973401623) (lf 5973401623)) (lf 1007707)) (node (node (lf 5972893717) (lf 12080037940) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559963) (lf 124807857881108) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523620431) (lf 8117315074638915878938) (lf 8523620431) (lf 8523620431)) (lf 3227927)) (node (node (lf 11208532131) (lf 1135026961187029046) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 1022438074443595838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909421) (lf 8117396151526836600880) (lf 909421) (lf 909421)) (lf 3375461)) (node (node (lf 11611234467) (lf 125358687682646) (lf 11611234467) (lf 11611234467)) (node (lf 121509793800333) (lf 1153025967607234572) (lf 121509793800333) (lf 121509793800333)) (node (lf 958515) (lf 1153049060707205182) (lf 958515) (lf 958515)) (lf 16643981319))))) (node (node (node (node (node (lf 548875) (lf 17046683655) (lf 548875) (lf 548875)) (node (lf 12550758563) (lf 139652339056726) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 7969930265536739541004) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111830139851395718072385586) (lf 1153035867104346182) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 918813498284261508) (lf 9298077842039919706156) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691421747) (lf 1135024762163822678) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 855780690384781332) (lf 119311441748167) (lf 119311441748167)) (lf 2056379)) (node (node (lf 1515673) (lf 102266661453876) (lf 1515673) (lf 1515673)) (node (lf 9224227824150620029082) (lf 1022401787874983958) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6107619359) (lf 8117360110635189665818) (lf 6107619359) (lf 6107619359)) (lf 3522851)) (node (node (lf 12013887651) (lf 138546787385398) (lf 12013887651) (lf 12013887651)) (node (lf 118211393167559) (lf 1022431477776384068) (lf 118211393167559) (lf 118211393167559)) (node (lf 909355) (lf 7674692308155511570480) (lf 909355) (lf 909355)) (lf 3408231))) (node (node (node (lf 172037) (lf 9150422816960100646942) (lf 172037) (lf 172037)) (node (lf 97318390243469) (lf 136354743648356) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781587041621250719886) (lf 6125012664882062114830) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8389566517)) (node (node (lf 7600842263877932630150) (lf 95663954509870) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025198314593337364) (lf 126451354222688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691900403601495359512) (lf 140750239547412) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 14093884496544902529086)) (node (node (lf 981871590588432522) (lf 8043699249423435006004) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 139100906021045) (lf 1130517866014703642) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876195) (lf 1153030366593335322) (lf 1876195) (lf 1876195)) (lf 3457327)) (node (node (lf 8412526037914533249156) (lf 7600977394952135344186) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 140753059471464) (lf 5973286981) (lf 5973286981)) (node (lf 2056395) (lf 1153035865627951152) (lf 2056395) (lf 2056395)) (lf 3359091))) (node (node (node (lf 598023) (lf 9371927861033094037534) (lf 598023) (lf 598023)) (node (lf 34637904994319) (lf 981896875395989580) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728595) (lf 7010609502809062080526) (lf 1728595) (lf 1728595)) (lf 17114783975)) (node (node (lf 1712273) (lf 126455514972206) (lf 1712273) (lf 1712273)) (node (lf 93696104730989123407855638) (lf 1022424876948422668) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126020867820241098) (lf 7674593214670058078230) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3260675)) (node (node (lf 17044242358287) (lf 1116991671688364084) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216672815) (lf 1022420480646676518) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273252903) (lf 7674692301558441803812) (lf 57731273252903) (lf 57731273252903)) (lf 3440955)) (node (node (lf 1384489) (lf 9371927876426256826426) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 1153003977374351372) (lf 5302231115) (lf 5302231115)) (node (lf 15906676909) (lf 1153040264211398712) (lf 15906676909) (lf 15906676909)) (lf 3441021))) (node (node (node (lf 1006739467) (lf 1035922479140749356) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 9150566958536455831630) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960776290500) (lf 792718200033984532) (lf 120960776290500) (lf 120960776290500)) (lf 141303956185305)) (node (node (lf 84023517546404981246148614) (lf 963865984212058158) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1116994424494424216) (lf 1022431474152505358) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16980353243) (lf 8117423158830949711894) (lf 16980353243) (lf 16980353243)) (lf 3260687)) (node (node (lf 105014032031887) (lf 16912449590) (lf 105014032031887) (lf 105014032031887)) (node (lf 14161633475) (lf 140752723574840) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642341) (lf 1153024869840420902) (lf 66528037642341) (lf 66528037642341)) (lf 3211609)) (node (node (lf 12416524453) (lf 117661569302606) (lf 12416524453) (lf 12416524453)) (node (lf 51132458639373) (lf 1153018271025725452) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911055) (lf 8560226102284798001212) (lf 16040911055) (lf 16040911055)) (lf 136347495350279)))) (node (node (node (node (lf 1204357) (lf 1117005965339246599) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 14630649946) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 8117540246923703418892) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 1153040265822011472) (lf 2023603) (lf 2023603))) (node (node (lf 81604190059559036492267526) (lf 1135001672419639340) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550840499) (lf 1035947767908532314) (lf 12550840499) (lf 12550840499)) (node (lf 118211661586583) (lf 846777889042399252) (lf 118211661586583) (lf 118211661586583)) (lf 14020088513050675216444)) (node (node (lf 3959676955) (lf 112162266251316) (lf 3959676955) (lf 3959676955)) (node (lf 1548349) (lf 1130517865746268182) (lf 1548349) (lf 1548349)) (node (lf 8523538511) (lf 1153022670011826202) (lf 8523538511) (lf 8523538511)) (lf 3309861)) (node (node (lf 55528894341157) (lf 139646433361974) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 140754334285892) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133264657432618) (lf 7674701315354766327856) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3260777))) (node (node (node (lf 1351813) (lf 139648580960286) (lf 1351813) (lf 1351813)) (node (lf 130304812884133) (lf 136354877866086) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 8117261024846317568014) (lf 1712209) (lf 1712209)) (lf 8121147495)) (node (node (lf 5435957263) (lf 1144009971319881774) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447589) (lf 139646433362016) (lf 103916265447589) (lf 103916265447589)) (node (lf 136903762043081) (lf 972891874627551252) (lf 136903762043081) (lf 136903762043081)) (lf 1153061709118619886)) (node (node (lf 1812111373) (lf 963869282746941492) (lf 1812111373) (lf 1812111373)) (node (lf 138551150198964) (lf 140752723329050) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876069) (lf 1153035864151556122) (lf 1876069) (lf 1876069)) (lf 3391797)) (node (node (lf 56628003282983) (lf 8043708259921224646714) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047159881) (lf 7010402336126691033100) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 7674692312553558081592) (lf 7584194661) (lf 7584194661)) (lf 3539315))) (node (node (node (lf 1253511) (lf 9372062969021915398174) (lf 1253511) (lf 1253511)) (node (lf 105015240155307) (lf 1026932871938179148) (lf 105015240155307) (lf 105015240155307)) (node (lf 1794259) (lf 7969849201842958352398) (lf 1794259) (lf 1794259)) (lf 2039929)) (node (node (lf 1812127763) (lf 139649654702126) (lf 1812127763) (lf 1812127763)) (node (lf 31339772813353) (lf 1044959917515800588) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126020317460381850) (lf 8117360108436166410262) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3383707)) (node (node (lf 34636696838159) (lf 102261024309302) (lf 34636696838159) (lf 34636696838159)) (node (lf 140200551866527) (lf 140752723427366) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407277777095) (lf 1153042461892509732) (lf 131407277777095) (lf 131407277777095)) (lf 3350935)) (node (node (lf 7046766631) (lf 1144016568389992506) (lf 7046766631) (lf 7046766631)) (node (lf 14698520779) (lf 8559982881516640485388) (lf 14698520779) (lf 14698520779)) (node (lf 1135037413527748780) (lf 7674701321951836094524) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3383707))) (node (node (node (lf 11476770955) (lf 113261241024556) (lf 11476770955) (lf 11476770955)) (node (lf 62125695672361) (lf 1035941170838765646) (lf 62125695672361) (lf 62125695672361)) (node (lf 14765719748) (lf 1044919782924828692) (lf 14765719748) (lf 14765719748)) (lf 1153058410315186392)) (node (node (lf 711652314142883974) (lf 9371927869829187059758) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638710399003) (lf 140754333843470) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510305367) (lf 1153035863883120662) (lf 6510305367) (lf 6510305367)) (lf 3195157)) (node (node (lf 10604445840) (lf 963883575726948406) (lf 10604445840) (lf 10604445840)) (node (lf 11953940559313576148996) (lf 936852083230507068) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835899593) (lf 1153025969352065062) (lf 136904835899593) (lf 136904835899593)) (lf 3359067)) (node (node (lf 15637881001) (lf 126457662455886) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 1153022669072302092) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040714415) (lf 1153042463503122492) (lf 16040714415) (lf 16040714415)) (lf 13825515598)))) (node (node (node (node (lf 1204363) (lf 9060614240) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 15301640288) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302181903) (lf 1153049057351761932) (lf 5302181903) (lf 5302181903)) (node (lf 1859795) (lf 1153042465382170712) (lf 1859795) (lf 1859795))) (node (node (lf 96217938927759) (lf 7896017207143898185774) (lf 96217938927759) (lf 96217938927759)) (node (lf 12550824083) (lf 1026940569324912730) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270019068054) (lf 140749836845076) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 141304224653501)) (node (node (lf 102815008776339) (lf 12080382004) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094124077) (lf 1022407285701640218) (lf 4094124077) (lf 4094124077)) (node (lf 12913153246644708950046) (lf 8117414153830718210074) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3260711)) (node (node (lf 99517413499043) (lf 119859250413626) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466154191170060422) (lf 140754334302278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 7674728336952530599984) (lf 1941707) (lf 1941707)) (lf 3506539))) (node (node (node (lf 319495) (lf 927828392173748254) (lf 319495) (lf 319495)) (node (lf 8707709976289488486564) (lf 16912449648) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192781) (lf 1153012773601722382) (lf 62128917192781) (lf 62128917192781)) (lf 8523800663)) (node (node (lf 9731956877) (lf 8043618181331607306286) (lf 9731956877) (lf 9731956877)) (node (lf 103366241173668) (lf 1144039658134306916) (lf 103366241173668) (lf 103366241173668)) (node (lf 1117012018962432152) (lf 140751984590868) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1148555360443678910)) (node (node (lf 6241345549) (lf 9298140896832749518900) (lf 6241345549) (lf 6241345549)) (node (lf 1564735) (lf 1022418281489170468) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 1153042461221421082) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408183)) (node (node (lf 88859811084653856798556166) (lf 8043744288718243676218) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 792710503452540940) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 7674701319752812838968) (lf 8389501029) (lf 8389501029)) (lf 3424633))) (node (node (node (lf 1253509) (lf 783720900679024684) (lf 1253509) (lf 1253509)) (node (lf 131404458762415) (lf 8043744299713359953998) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134467) (lf 8117504219226196017166) (lf 14430134467) (lf 14430134467)) (lf 13872496543863466033208)) (node (node (lf 12013756563) (lf 8412634127599762243630) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119913) (lf 1022401787338113038) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605901) (lf 1153022669743390742) (lf 68725718605901) (lf 68725718605901)) (lf 3260681)) (node (node (lf 10671579287) (lf 13825065014) (lf 10671579287) (lf 10671579287)) (node (lf 139650796044446) (lf 140752723509296) (lf 139650796044446) (lf 139650796044446)) (node (lf 9076870068535266394310) (lf 8560081975002093977638) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342661)) (node (node (lf 3825606697) (lf 117661435084876) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 1153011673955860492) (lf 13893197963) (lf 13893197963)) (node (lf 7584210991) (lf 1153025970828460092) (lf 7584210991) (lf 7584210991)) (lf 3539327))) (node (node (node (lf 11476885643) (lf 125355869110316) (lf 11476885643) (lf 11476885643)) (node (lf 97318524526761) (lf 1026933972255146062) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106587159) (lf 936838887815544852) (lf 48934106587159) (lf 48934106587159)) (lf 1153058409375531192)) (node (node (lf 3825410071) (lf 1135002771931267118) (lf 3825410071) (lf 3825410071)) (node (lf 94905178115550791936065562) (lf 124807186710548) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510272591) (lf 6936714446720102334490) (lf 6510272591) (lf 6510272591)) (lf 3326229)) (node (node (lf 1245328) (lf 117654187327542) (lf 1245328) (lf 1245328)) (node (lf 15369543875) (lf 140754334220348) (lf 15369543875) (lf 15369543875)) (node (lf 9150634525732254580904) (lf 1153040263003439142) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3277151)) (node (node (lf 3154468899) (lf 139651802185806) (lf 3154468899) (lf 3154468899)) (node (lf 114912724033677) (lf 8560136003903971360780) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510795824) (lf 8117540274411494113342) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 786437)))) (node (node (node (node (lf 1597587) (lf 95668115193886) (lf 1597587) (lf 1597587)) (node (lf 103915460059301) (lf 16912449632) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858267791) (lf 936826793187508238) (lf 114912858267791) (lf 114912858267791)) (lf 8389599349)) (node (node (lf 113810124955787) (lf 11677384750) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538930286613) (lf 1035953265466703968) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287348809) (lf 972880879511109652) (lf 53332287348809) (lf 53332287348809)) (lf 1153060609606910140)) (node (node (lf 120409073901723) (lf 136351522422836) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570810925) (lf 1022424877887946778) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510288977) (lf 1153025968546758682) (lf 6510288977) (lf 6510288977)) (lf 3457325)) (node (node (lf 125905692598437) (lf 12483166266) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416071) (lf 140752723837016) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 1153030368069730352) (lf 1958091) (lf 1958091)) (lf 3408241))) (node (node (node (lf 1368199) (lf 963857189192777758) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 139654889193596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 941365585509941392) (lf 8117360104038119899150) (lf 941365585509941392) (lf 941365585509941392)) (lf 7986667575)) (node (node (lf 1187981) (lf 117659421818926) (lf 1187981) (lf 1187981)) (node (lf 34638441930775) (lf 9298276032309361573990) (lf 34638441930775) (lf 34638441930775)) (node (lf 104576584816600607743361050) (lf 7674539171474529533974) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 141304291885304)) (node (node (lf 6241624085) (lf 1026919678603984948) (lf 6241624085) (lf 6241624085)) (node (lf 34638576082975) (lf 1044959919126413348) (lf 34638576082975) (lf 34638576082975)) (node (lf 1062977070778040484) (lf 8560081973902582349860) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3178809)) (node (node (lf 8486285992611741450374) (lf 9371909862027747311674) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564335817) (lf 936825693675880460) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 7674728341350577111096) (lf 8389500973) (lf 8389500973)) (lf 3219847))) (node (node (node (lf 1384601) (lf 8043591158634331406380) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651750) (lf 9298122896727891165262) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832836819) (lf 1153049057485979662) (lf 14832836819) (lf 14832836819)) (lf 141303956299961)) (node (node (lf 10182836929063844724740) (lf 8486430111093989425198) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136901614280857) (lf 1022418280012775438) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510321741) (lf 7969840199041750106134) (lf 6510321741) (lf 6510321741)) (lf 3244301)) (node (node (lf 12819095703) (lf 15301640246) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 1022424879901212728) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 8560118003799113007142) (lf 1908841) (lf 1908841)) (lf 3342663)) (node (node (lf 11879653543) (lf 126457528238156) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 6936768482219049484300) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 7969885255928744820796) (lf 8523735119) (lf 8523735119)) (lf 1116991671687872519))) (node (node (node (lf 81000834017446539126980612) (lf 138550008840236) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318457409680) (lf 9298140915524447191126) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106488855) (lf 1044926379994693652) (lf 48934106488855) (lf 48934106488855)) (lf 1007675)) (node (node (lf 5973155865) (lf 981883680853508148) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648923) (lf 124808529051668) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510207007) (lf 6789194537325686030362) (lf 6510207007) (lf 6510207007)) (lf 3277079)) (node (node (lf 11476967587) (lf 1144034160575987766) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1130524465500487742) (lf 1630279) (lf 1630279)) (node (lf 893027) (lf 8560118009296671146032) (lf 893027) (lf 893027)) (lf 3391845)) (node (node (lf 12550774955) (lf 126458199326806) (lf 12550774955) (lf 12550774955)) (node (lf 130306960629901) (lf 7674728317161321299980) (lf 130306960629901) (lf 130306960629901)) (node (lf 974947) (lf 1153035866970128452) (lf 974947) (lf 974947)) (lf 16912523388))))))
set_option maxRecDepth 524288 in
private def p26793 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x115c22c80229ebb16942d1807b1d6d01d605e841b00e9106620c836307293d6e305866e80eb01d40524f59807600fc1304f578cfa19fc4e24f499e923d5602084949ea714b42d281a704713d4662982451add3d3e7a784fd09f2297a7a7ca730a1e2a1a7a6c6450ce53d2e32284ab0ce523ee2f085d911f53d263228495092e0d941ca4f47889a11aa04fc3d7013e01ea7a2c10902ed3d0e3078f418cde19c408582e09e7f118c30e4f3d879610a279dc44f0c393ce60088013024d3cde259866e9dbb19e476e47438a4a177431e81b30a95180633c86008d9f1b3c3a14f358e4a092a799c6250b6e1a3633c868c8e3f1e9438f4f319a92328c1508db49e5f00bc57b8b3905422d6a02bc0571d2701540bb468f8cf21a3a715c1f91c55087610e85ac8c031a3474986009dbb3b743a14487890e1872796c2990c391e0e33f81f906720bc2399c2a50f061e943994f2b8e4e1d22794c4ab09253c9e3d287829e4b20941a489488dab1ec436a804a9e4718942db8523056a0acc0c5830f0a6a1a34790c7810f721f1a78fcf031e0219ca78ec7650df31ef437c4f01820e3c023d4c7c50f52181a18fc31f10d20c5442c431f86320c7c4834f1b8586090c44f46ef8f7e1bba374c72d0ef21ba278cc0cb01c93c563418f1514b3296427784f109e6298252cca5914ea140c5444a598a0a142452c4f158d0a1a0c78a8a951e2f298c2878a7a9e2b1a143418f111e272a0427b8a6a9e2313e427e8a569e1f2884786ca090a0a27ea732c6831cc93c2e08280ee9e132a4c2828a86920b0a2414689049e0f1f4c39cc7b90e711eae3dc87ab0c0d1cbe15287c50e5d1b863de86e09dff3bfc4d14f058f161d2236ec7bf0db93c0e0848f01818a019277fc33d12cd3bf606380648e6f1d1439b4efb820e3be606381768daf012c36b87689def00ec1334ef58dca1c2e3d8870a9de702f4032412b8956125a094c12b002e04a2778c45506ca0e4a777c6850bd60f5435b860d098d3abe14b82951d7d3a6634186470bca1ac2728c68509ce1a7270ec44f1c391e462c785f31d5e1e423e6c67f02261364728474d8ea21d3239dc73b0f171e943c546a78cfe0cf474c46018f9a1d0c33d86a70c020bc2776ce490f813bae134825e9dd30324222806305053b9e75b85ac9d3b149474e438187021522723c4df0b8201f47234ee5877a0192771c3cf089e13942664ee18dae012a76fc1e90af11d063bc87408e3b1a1c1a686b48d9f1b3c38e47958f2a163a760c6490d5d1f0e343861b052a0a5c76084ce8d931b243e14edd8d9e1f043464edb814210a276cc61b08d11dbe3e7876e9daf1144229802284ff1a1c1a786b684fb09fc02d827c89331a1c08f8e22892b126430684949dab178433d8639068e1a9a769c3d707a6008a768c67b0d161ca4767c67b0c6a1764353454d8a4a1532766c5290bce0e44325855c9d970f2c7564ec983c6077429f4ec78a5214b40df47938d9e1e442c747238b1e092c3c987c50e451dd62c787c10f9e1e42365c6cb0ee93b161ed8ec09d8701e40908ec187b2008a75fc3d1079a008a1b3c61d00f20d9c06c80229d7b0ca42e582369d7715842a54eb98f121f4a75bc52b0a5a008a3b0c7a50ec13ad62fa8eb38f861f143cf4eb19c3e1e72390c5b51d3e17d43908eaf8f9e1e72756c5cd1ced3aae2e98ea98cf61a9a753c5270b8614fa752c0a1040a0d2c1314ea3840a098a394ce930f991b3636687288e4b1c943c4c7b90f113a860fc824a9d3f07cc135824a85cb0b942c74e9d8702153274dc58f0ee61e943ca4e99851a0bc274bc1f9051a0be274ac42f0be53a4e3e787c08e4f1e943934e91837a17a40e04e8f807e06f42f48e528daf1e6c36b4e8d86be0e52745c02f03ba05f40d34e89818a05da042c02d04520212743c45509913a161478304887f0ecc20e843e9d07183c30d84929d03154c1db8e6a9cff05f40d24e7d80820d8c1e583929cf7149c295837c9cf3077c0ee82369cef1a1c0ff85ac9ceb179c1e585ac9cd307ec7344e6b807e39aa739c03f03c20192738c3530bda0d5a737c1d705b139b60fd85cd079e16b2735c1c100420e5a734c5e904c1399e11482829ccb1a1c1ab4e638a521a0c323861c9cc30adc1704e5f855e0b8272ece57010e173411b4e5b817e05b272cc66905d201842bc4e57805a0212384c7bf0e11394e0ee8e529cab041c0ba4bdb817e031c5ed4e53807e05f40e047598f7a1d62728c2f70c0a12fa727c6810b861a7a71ace350d261f0436787430f4e0bc42c586069c6b15fc2c0860705e21eac3dc87468f2f1a1471a47638ec6163c36587969c9b17bc2164e4b823204740114e2588aa1a1471284cf07b20e52724c7cf0e85110633d828d0c720be471686a6887710ec02e84409c8f10c41e383ea82e705cc2674e4583f6390e05082628437170410d4e41834208e271fc28f056d14f6293853c9c7b1bf43d886e49c771a442c082f09c730dd40114e378d0a115471ac3d5098d38ce3428e249c630684717c52706f6150a714c2f30bfa38a2716c7d10e8b1f143a2421b80fa086a715c28905e138a617a85810d19389e1de85789c4b0f54711c455099d0b963e2879285c70b9402f82e29c430a3417b4e1f8f9e1f320b9c45b08ba008a0b8c17100b205ca70ec4e7098d15ce02c805f050515c62b880630ae5) (q (ReplayFast.packedGroup 6 0x40b2819c459092d40c6307861b092d40be06d8022a05b01641744e2187623882815c76d0fa506460bc8190a053089c0d2502786260c74434502593c210c44f8502383fe0c2271dce3b04c5408605f808aa03f0404079501d8dde1bea80dc5e70b594066193828f0d3e166418550178c3e1a3a80ac0590501404e2f088f4a023172c194869e936726cc21889aaa01f1684186500d8bce192c1c88556a0170f0c2bd5009831e18a429a5007862a1e92802c62f0f55400e0fd823aa00307ec1314fff83f616b2442c5bd11093d7e1478f5f1d093ff617f861c9ff73d7c1854fd78d661ad43078fd69ff3192c30e4ff78b7a29427fac6410d651d3e313874e9fe7068429f48858b7e221275cceb90e851cee31e81b30e861cec1624ff18a4a18f43d54fef851e0c1a7f6c20906113fae2af85589fd30c84313868e9fcf1b643e04fe58daa1b927f1c5ab04753f8614682f29fbf04140794fdd817e10127edc1e103853f6602d805f02dd3f5e2d083049dcf048c09083031dcd39de02e837c86cf1ab435583671ced3f5602e81749fa711342344fd1820e0ba27e7c37308cd3f3602c84449f97043c1794fc9851e0aca7e3c6490d6d3f1632484969f8708bc2d64fc1820203ba7dfc1a10b8e150a7dec5ef0b593eee0ff83049f730a3c30e4fb78fa21b243454fb58b6e18943454fb383fe3a127d8c2071f5f082476b4fad80de395a7d5c197046d3e7e3218f9e9f5315ac7804fa79c3a165c7284fa58c8e17943574fa380320a627cfc56b0aae156c2c885e91d933b247cf81bc8e531ca43464fa18302068a7cfc17d0a7d3e761af83929f371a3477682f29f33179432383b50786155a7cbc5e50c8e15742ab81e30af53e5622684669f27078c0de474f86421a4a025c36d0e9e012a7c8c5c30d393e3e3bd87b286f317141bc853c9f1b08141334f8b859a0ac27c4c5c30a793e1e33883c30ce53e1636487b49f07040c0774f8183de15d27bfc6210ac619527bec1ef0af13dee2d083089ef3098c132820303813dde39686d29eeb08141824f7383420ac27b8c44f09ca0dec2334f6f8b921a727b6c07301493dae2cb869c9ed317b47b3c6410d5d3d962728f53889e131a79dc5ed1d813c8e26e8f198b7a1a2a780c5c506f614f274fc1f906361a4c74bceed05e9399e2f58ec09cbf1724275869c9cbb031c0b74e5983da15d271dc0b900c938d622a84c69c5707e417c4e298c8238962f586ae884b167c2124e2186be0e5a3e7c2e50f0d1f3633c8f228f8b19e471a47bf8cf238ea3dec5271ea51ee61e487cc8e4309ac39041738d0a05ca3dbc02d1cb91ec633c8e28870318ec1c047af83d639623d6c0411c49110619e84408f4f1a1479d47a58cfe38aa3d1c0351e311e6e0f58f008f33175c74f479586723a5a3c7c1e71cbd15260608e6685eb19fc17a45338a4614ca0c9c5250a9100a60148192832300a40c8436d80560db21b7c02b06dd01fe012807e81cf00d407340e5806a0392074c03501d1038e01a80e281bf009c06f408f8066023a049c033012502460198090812b00cc04a41b7806e06da0dac03703690dc60158370832b00a40ca41b9806e06e23c2c67f1c410e0e01c8382870b00e41c2454b8a4a152a3bfc7c50efd1b663e786d88ef71f3c3c247358f9e1cd2006c79b00191c5e3cd87168e1b1e6c386475d8f361e3a373c79b0dcd1d563cd875c8ea31ec43aa47158f621c5237ec7b10df91bc63d886f082f71d440bd473d8ea21cf2382c77b0e091e063d287948ef31e943d1476d8f721eda398c7b90e611d5e3dc87808e9f1d3c3ab475f8e9e1db23a9c74f0ebd1cb63bc872c8e331de438c470f8ef21c3a388c7bf0ea51c1e3de87108c0f1ebc30346db8f5a181a36cc7a70c0d163e3cc858e82f71c1c0bd404b8db6012a369c6d900951b46369804a8d8f1b44025400d8d8e003275dc5d10a4a3aea178c67f05e10be633f82f885e719fc17942f78cfe0bda345c6790d151a4e33c86928d2319e434844bf8cfa12fa29ac5230a6914de29185368833010420c4f0b807a3c2a778c0411de11c762f6871c9d831a0c7604e8f83ba3a3a748c03f1d21021606080849d93149c7644e8d80823a3275ec1ff1d793a962f78ea49c471a147114e878d0a3a1a742c6871d0939fe0ee8e7e9d03078c74041bd807e06f20dfc03f037d070601f81c0838b00fc0e2439780820e5a1cac04107290e4e0208392873301041cc46b38d061aca358c6830d611ad634186b48d5f1a0c35746b78d061ada0e1c03f0385069601781a489971a1426544c98d0a1322186c6870619133e34284ce898f1a1426344cd8d0a133270ec6851c391a8634086a0811300b40444087805a021a0c4c52d03110da62958368814f00ec053455d8a521572078c03d01e103ce01e80f2814700ec05140a580760292045c02d011503be01e80ee8a7f149c29f45418a4e15022adc5290ab5156629485588aaf14a42ab41a3805e068a0d5c02f0355069e01781a6835300bc0d4437d80620df2182c68706090c1e343830686131a1c184430b8d0e0c2a2a1c5270a851a8e34086a28d3f1a0434f469d8d021a7203ac03b00e93d5e33c8f569dc71a147714ec7807e3b1a73dc0311cf52f5e10a821117ad3d8e51b88cd04d621fa7b0c3970a560d9430e4f5d8c3a036c7ae4f5f8b4a0824103861d08b3) (ReplayFast.packedGroup 6 0x311401c8c550dee154c62f8e8b18621ff40218c5a901f061414c47fd806e30dc5768aef0072315437b855501a61f7a3f6ce8b22261f9e2e3853c8def00dc61b803918aa2bbc57686f7038200740c291191cd603c2021c65100851f7e082905a8def00dc61b8e53186200e462a806300be1bdc62d848b072e007c07846f7806e30dc0f08c4503c6317c000849d0ca219dc021c7df0542308a000c037186e00e462a80e115de2bb400080430916446462d8285030a0a3c37b81c1038a078c0f08f3b18be311432887e70fda207440d8639067a0b2c7838ece8def00e462a8043006e30dc2458c5b0002154c1c88fa518be1bdc0f08c450ca2203c40e84fd10311bde01c8c55006e30dc2a98c5f0086122c62d8001222a1ff2021c101223e00dc61b803918aa2bbc576911c8003447c14d8037186e00e462a800100862bbc576864f1846037c37b875f22423a0488e8103020a19da890c03918aa010c02384710916129c62d511f807231541da83b100c211ac226845301e14476078801f01a615541cb5115806e30dc080803918aa2bbc5769119030a070488a82e8a2370f542145119891e124430e47fd988a19443fe4e6b80c2017c735511783c2070288ac5530aaa19ba889c17d034544460608e56a21f09246a9455b83be07b42ad510d852a081c182510b8aba3e4c2ab4cf78a8607a429e48d1886e10d44684c7599ee2f4c0978c749c63188471851098182032420251078cbe18727eec0c71fb9441605f8406a20700f401d816aa1ff047c3e190fea20343f418550ff823e43f418647c38c361f0a87ec5ab040e08240b950fb818a3d1287cc6391d5143de294864b21e143d623583fd08d143ce193869ea1e3113430e43818a4a0e02877c5eb04fd43b631884d3094243ae3458f859f0a194a874c391201a439424d855d1e16078c00e81bca1cf1dec3e047c3899e0f6c3e150e58722192c24950e38abe17ca870c499023e16ac18650df8ace194a86ec4eb0d45436e27386a29ceb14a473a50d98e9a1f5c75450d7823e4122862c5b9218923a64748652a1ab0a4c15b50d39d52161c17850d18caa433e3b687a0a05740ac75446d9850e1b62866c3bd06f9432e2b58674a19316cc2f950c78abe09a42fa50b58ba618b42b390b51d513ebe30d909f1f5e0c2a862c7d50fa63e2e793876d0a6a19540c58f8a90a7214c46150c38c1e0c2a860c1a10b8e08da429c5b110a61384345861f119542fe3bf879ea07f40fc3e950bd8ace14d44748654a177113425b4e318ace14ca474c77f0f6922d670f8ea890a7214c79184f30b62137434886270c4a2254458889306460c3c14788c51182214429381a10b8e1e9c15886630a7d226e11f823b032e0804011489589c20c6c348485390a616c445a84e10d161894313889b112a3dc4279889891af158429948b58b6223642d884e106461a2c31288bb118a239442848978c1a19d2429c4ab0b62214c45a48558c4e0c54346485390aa0cdc25585b1112e235c85e885309ba1a441878e85064607fc428485390a62366270869090a70cdc1878e85064607fc42948d789e6225c25585b109c21a44345830f0c4a236427290bb1131225e2d8862709c21a2a42ac4ab11b238c425585b10ba61344232845f0d221a2c18785f90c4a189c75487d50ef20c8c85f88d7086e17cc2af84f911d2225c42a81a10a8142fe18790bb217b13e444b50bb851e0acc3368f011189235e34388d7112a149c147861d0cca0aca718c4ab0b6222d6270869109f20c6c45a48e58b9a38c246cc4f909fa13cc46c88e521730f547a950b786f611b27f9c5c71fe53d7e3438f5ea16b3ac42f950b38e8606cc858c78d0e7a0b2a857c43b088a02f421650ad8cc21872855c1030cca035607880d381aa034c30e50a980d602dc72b80870c06028c853c3cb0bde41ea852c3830dd71d4c37550a38196037a205c5910b3e1012201c40b0b2e100a850c29105c1427e14a8207061542762e3853e85cf040c0f082e68e37151c0db83850ea61c6a1fac53907ea0df284dc5990b56101a772c10701723b9282cc3c108890dc636e871100fe0dc4106852f035510ae1e19058884b109421550998bca1ada84bc05f096d42561e083bf00c6018433782e8a1270324222509180b212da847c0c30885405602f90148013038c00481b4a11b041c0bb508b83d60a02844c15b0d653d961e78f64a10f05842144f3d8bd63cf2842c60d08d1420e0849079210301740bb507f8bda0d4435a507d8b22167c203507b8b9a3ffa678c48519e141e608484b6a0ef41dc27784f711b541de47284f111b141d6031805b088541ce0688f0aa0e30314140906f80be05da836c0bf1e8941162d8904487f7172c35143ef87de0fec2d6506b83de0f0c336857aa0d3190c30e506788c21872832c0d700da0bfc09646db8f161b6a831c0d70c3941860c081a6a0bf07740de505d8a7615ea82dc48b01e141663368578a0af016c2ba505589560e62829c6e70eed41460368086a09f0e4c1ca864b092d413603b81268127019c049460380d602dc05245ff8bfe180c825cea91c5b38b4178504987aa133a823c1e5034d411675a868aa0373b4c80d5043818a3952772c0311dc9410622a8496a07f1db432a503d9dae11aa81dc57d1d5140e636c87b2a06f01a4048503580c2018c174502d80b6))) (q (q (ReplayFast.packedGroup 6 0x16c444247a381ea1e8a3cac67f0f2915260f58548a2bb01ac8ae400180660002898c0b7226142663239098a1bb172486e4f9d87623e7220cc3b308313a3e0be8e8e9d1b0ec47464e7f805e39fa8f7c5ef0142099a86cc33d21b21a9a8f6c1f5067a0bc28f5c64722153ede7db90f8a38b0a4c8e251e98e9a1f2c34751e786561a7a8f2c57d0b02412a8f1c3cf1c694786061808aa3430ef48d0404388f2147c8f080430949478623c84110705477e00e80f0a3bb00d407c86d4a3b714f40d251d98aa60e528ebc41502a202528eac5970851474e2d085ab0859474606183f920a1473e2c885a1046d47360638f44a39701e403b85aca393031c22251c78a9e10741ca503d818640f28e2c2910045470e01081a4a0bf05f482f4efd82023bf239bc28d05961cdc1784fb98d0e3ee2358c5ed06a21ac28e0c29105263b4a8dfc3c707d146f675985f6a34b18343395091a2c6033c8d2426580ba424212ec2650b4209728ddc5c30d4546e674291b78b321a8a8daceb706be187414a80228a6f1f24793853691af16bc46b4f6d81723db28d9c31305e546c605f806d1cad46be04091ad840201ea220c1f908813d3e7a78ab0a307056c2654e2f874a0d6c20891828a2f17147174221844216b225dc51d0976145a8d5c02b074a3b828d4c3b500c9459e0349166a0c7041c170503d87ee021a37ac65d01a50b6e37a874105b508fe1e191a2846b08d42cc823e81b303648314013802e004c007801d2079469e14d80dea34b38f407151a382121c428d0c53b0aed467e0ac90a8a33b154c0e0519b82160ba28ccc3c3096d068e0d187e7034d465e1fe8086a0a702fc0434519815e105428e84bb0122414c28c51958c9245628c9c1ef00c94646084918f817205d28c6c7410e01462e03380ab012146261da8392a30f0344078518580d602dc0435183890a0e0a8c0c44f099145fe2f586b4a2fb0efc25b47b780da1eda8bdc00f002601928bcc181053145de155861ca177016402e90baa2eb016402d82a905c145ce1b0837ca2e319143218396a2df07bc2bb516d8bce1562037c06f00e216b28b5c53b06f945a6124808ea22707748895167882602428b2c147048a023a8b1c147206d45860ae90a8a2bf019c1f1807ea2bb02dc72b515b889a126a388c02d017e019220dc41b084216b21b6c39d06b60e0c1b687110eb545662f586b6a2af0cac1fd425184a209642d6515580420e340df515380be01842a98578a0bb0ef482e46d38da61d0416c50798d321afa7eac1091faa41e28a8c1ef03ce14fa8a7c44d095611aa8a6c237047a0304043514b8b4a149c2968f25010e016c06081a7046d452629a877f0f0d451e50b8561143145060398eb69e4b16948a04823904626944b4833b105d208e792833d0686208a8a2c99922870cf44ae4af595e62cdc5ad82a315e9450611e9047047544f630b836b08d544ee30c82b2928303d406580e2927f1594511493d8a4e14a449e89410aca24fa5cdd13b17160e945cd51398546064257bc5a50c32149c296913d046d063689c85cb031a2bdc8a085a50c320acc823823d01823d12823c5270a5a411a8a0c5270b96063430c9139056616942968237034e44fe02d906ea0b701848404e7b89d60df257bc5cb031a1a8c89c905b15ee169430c85270a5a39ec11e81e5227b0acc0d34e7b831a172c351913920b62bdc06083fd1cf601840bb4af78b4a1864293852d047608dc1fe8e7b0566018c0d3494786a21ada4a2c94712892bce89e8af7053a2bca89ec29f05422ce289dc3ad07522e1a89cc5cb031a16940838177018a02fc11d40118022013404351379dc244d637980dea26707ac174513180d6029a73cce79038144be15b82e2a25b1bfc072512b8f021d2417b50b58b5e42d2894c101224f057c0b651258ac228d2891c0e51e3a1292890c561145d251e2b08946a23f02ac7704aa18a4e14a455048198a4e14b440c4aa195422a7c2b38aa69543158c2b28aa0a23b193c37b4af185a6257240ecb1b162e0a8457842eb82160baa37bc5270a5215c20c6c81d0c9e0cac29385290b96063402b86f71e8a05dc030805f0aee2bbc34c8f17974e2e7c3288b669cd7026421449b78a5214b40e0481d8656172c4db86991cd63c5c40e51158b1a12fa855c5270a5a07a40d3505b8c2e11aa78bc32b0b96015437b4f079cbe39ea40ec05710393a4e1f983b906f939ae4db86990a4e14a42b88a2f144e28d42b08ba6936f172c195861700ae26dc2344c5f8772030c1fb844498631f443a282f2984b199c2344aef8c2e11a24dbc6f71e8906360c681071d252076305818d1e8a19ca21ec0c30879206e08e81191d6d20660f381a685170fe4061844483ef1a9452c8f168363149c2948f80831b1bdc846417b83ee06c40c6828b02f51ff60f782e08ed3149c294875d80c2017c2ba46f780b6031405f87bc8daf032422145698ba618b475445558a0a13cc4dc42e7936e13e44e04001806a000461240478dae1292022c5910b32098a021c7550ed100065778aed007200dc62a8c370dee154c2aa80010cde19c424590aa80032bb45778037186e00e462a86f70aaa034c00087df18b50006021852f000200dc61b82e7188a2bb4577803918aa1bdc2aa80d30aa6317c2a28047008a19442b4875d0ed2448408080f08087000401b8c3705ce) (ReplayFast.packedGroup 6 0x479439446a78f82161c72486a68e4306cc390503b83f2160a7dbc5ef1ffd22d62948ff88d2713447db458385e23bb4349457fa07615fc2c188b50d1542fe2b390be9a0717943238d02a5b7164496d52dd8b621a2a96dd07d08120ee4221504d8b4a168434392850c92036482652d985223b141c78e4a9ff311547fc51eb862e47aa96bc1f521b14b560d987470e720b12969c5650c661e243b6854b057a1952968c05b012e3de2967c45520e638ca966c7c90f8e1e2c3b69255057a152a965c56525931e5478287429f6f174c7db45e383f2178a88ac113222a0be2718ceed05e123a62b388e91c614b1e1938e850b3243ca839c64b07224394839849aa58b161c17c52c383c6070a960c1b30a95438608f87c321c140ee33c87a90f561f443e3903aa53f192494f4f5f864e3d7a8e5d1cb02594afe2948571174d4af603690528cf7172433d504b868217840fc904aa577472c0924343821e0d0c6188ea8a57316d42d98882a56f02842f792b59db616ac13147938bbe27aa2f1c5e3078e1e4a959c5a1047540ee81d868aa3ff47f48ff84c6a563141441e4e979d2e1a3a957c1f905ed2a7e2b38a9e9d331b1474c47a5862a1e927f3c2891fce2152495c5af0f0124a64958928a55b38d42cf8ec0a557167c711492b927210cc49552a98112482403884cca54f192430e52a59c7a0242951c18b05494a86156861ca53f1b14359529d88aa1a1424b816524e749cc711529b805e0ada94cc3910c96179c88552978c1e1ada391c5250bba06cc39152958d861a82949c0a104b94a462898a7aa51f02fc84651e99b7a1a646dd467b89d21a8a2ffc67b0bfd22d645a87c08c0f1d1c8f445ff8bfe181c3d5874d23d31f4c86945ff8b1617fa41ac08d0499142e41a850b0a2a1434531450b952a142c53a47a5a3d21e9241ac84b1086142441a407f80ce02ac03f528d892e125422b8394a5170cbc6da52898c921aca736c6830bda39b2943cc4b02a23382937d26f061948b61a7811f24594a16324827ea5070d448ac5277864e49da921d1cb24854a06816908ca4ff4864885527d86523eea8dfc10902e91b6631986d88aaf17942ab4fff8b9606347ff47638ec646fa006c00d01c949ee3248946a4f3170c2a15277869a481293ac6490925251e2f68946a00b149480252739d8a49c62d1861ca4df07fc19a4ec585223b12936d1c50c3949ae1868309051e0cd2934c3ad0da9499e2f78428a4cb08141a58308a4c70a3c3dc52618c86155a92fc60f0ce9497601f80410ab9496e2d582388e2f06d438b86fea45f174491752598f8e1a3a92bc1b30f31152e2e885650c5e152a2c2c58507d549562b2862f0ca948ee292923aa4a70f542654f2d803e0084796525187aa3b6a927c5bb0a65003600686fea49b115430e524b897e163417a52498bde0f542d6524780da04b2922c15b02d9490e06c812ca4830dac2178400a47f16bc2b385f2a47b10cc2f950bf9c6242fc2f945898b121eaa903c559240e157291dc63b0f551c9612587250a953bae2fa8eeb0a9548e63938779049617d47f5c1ad1fd548de2af8ff2a3f30a448fc52358bca191c2ac51f983fa47e2681c1ad0ab1321e00d801f024929562d985af14a9086603e85c1043109ee02f805904f52f866438d03025e2f82919c1ff051e0c941854fb3864a3eca918c1b31f1d48be2b285f4957f159c55f522d861a16842d586b70c1a133a5f2cc8b1a0e04bc5f2522b8c8a125a85ec5af217948a61e484bea44f01bc0435225a29a01b411e52238182022a910c36b1c6146de8db830aa43f175c2fa521d8ad6486e32185589c73171429e8e390a7d34361a592049927324c686812f17d94866020838f00453bae0d68eeaa42f167c2674e9b9d3612fa905ce7f04be099c0f2920aa42b1dec3ce521383da0a0a55ac565156948461db8cf6a41f03241414cf799ee15e429e4f8f8c5e17442b2854b1f1e1952906c5b50431389e29f8e270a85482e05d8282a1fb43f43e1830c9c73066c71c4edb8bde3b6a3dcc20506960c322c7c3c90b1e1e043a687730f7148260368088a40f0edc2bd4fab83fa3eaa902c2051d09026604c8424a203047c88052038b6e189429a5201879e132a762c61b05263b1426744c98992132c22e91ff87b6008a8fec45b07b2131a756c3cf1d5947ee89782b0a3f3065c0c4509f824e427a81fc567207e15a279ac1b31e6a47ca895c67f225547de1db8392824f006400e8126a1a343442fa51f5803207f48a651498b5e15848a491f28e531ca4754500790aa3bb480351f38ac21d0a8f6c28906263f2a8b2c2d30c66195280dc52920353fee3438ffa9dcf1a1c7734fb78b623eda834c52920d12bde2c98af68e370e8c38d4f6180823d8286cc63921b142460a390908a3301a428c455580d24592173c55505cd452e2c9914a885707bc21550b38c7a42ca2ffc5830bfd1ef62c987bc8e43175c39051eb851a47b28b3c5e523d543e62e990f89dfb00f477e515f815e459a89cc0af22bd07260e4913882f7148c0bd4ee583de3b928f8c0f921453dfe3178f7ea34307a48d051d9876e47621fac3c107e9471e1db91c6a3730c9c8dc517d821245f28d7c3d1235d41760f4905ca2d70ef48b5519d83c646720c8c1c9032138c62d78e309e4b164c79243818bb60e02049c0ab012540a60f29028910b)) (q (ReplayFast.packedGroup 6 0x12742af818b21ca3a9c5198f7f14554b5632792d89f973e3c3a3876d00522884319915723d2248c3118657093a1284234844d140d3e3e8f58029051a0bb43278fcb0f0620bc46792d509ce13ac50a811305e60cdc96c82e323d2248c31189e5142a07ec0c68a210d02193c51c86c3086e343c6e2843b0ff647bc1eb81ad025a3e3c27780d91466192c50352d98d861f5a96ac5cb0c9e1b0c34e51eb80521a2432786c323d54b161bd846ea5170b8c94552bf87921e0294ec527257d49263429248a3af02bc8eb4519829614622aac0ad0aa922d634288b4a52b149c7dc4fff8d023ffa52ac5b114a93b9601d8ee486cf1a1c1b351b5808246d2804c05b08891cce2dd9009031e1cca397c72f0f692ade2b18ab6a47f07d44284f058f063c1496051ed851a4b543c151eb86260c5c4918a3f0fae22028f4c2d31245155e3238556a3cf07a415c4e718d5e39c435951b3830607128b2c5870be51d8e0508e4c878f0f1c3b150cf8ace23b48679122a25f3bb43c14fcb851a0cec7e551238baa10d42f950df8ba217ca862c36b0abe3e223c1c28d0f0540e6291903911d942d65158567147140fe0fc82f08ad3175421a923e836f192c96f4029836e0cf401485690fff286c2798a0e8e3327a427989ea8afb38742cb86a2836f15f40db86a50c9e139c94a457f8b561c3a2bec7ff09a20cf40148569207e18cc754857d051a42d438c84f3218a0f542bf8a36a1b33c843454719867a18cc0148ea90bbe1c644fa50c58e32284a3ffc029216a13cc19e85690ffe42e450750b58e32287a81fc61f146d1ffe19e863300523aa42ef856913e100a632780290d4a06dc94a87ff0fa21d1427391eb10e613cc43a47ff836e00a42e5864f0d4a1f4e361869e80531c64014465983fa06f2014c7ff140a00a43e8874523d621fc3e9876d036e18cc81f862114523fcc47d855f059a19642508a1ea07f1ffc50287d10e8a47ac43f80290fa61db40db8633143e128432b82cd11f628a44768a368fff1ffc50984f3143d1ffe22680290fa21d148f5887f0fa61db439c81b7067a18cc327828d0ffe188451481a11fe623ec2af82cd0cb20b1c897849d01c242d23ffc64f0d4a1afc01487d10e8a47ac43f88010ffe1f4c3b681b7067a18cc176903f059a23ec51490d90ca6127486281711bfa4b642b850c58fa61db4329849d10021ffc1ab929d1eca183c86289e2a1b3159c51b503f8eda18cc32a855f1fe628a481f8a3680531f443a291eb0fa61db439c833d0c660a3449082d30c46459416382c5039e00a2863c35f06f942d630784969f6f113c8244887886a17da2ffc5b3110d15fe2bf84470d161f042678e1f1c923aa408692c488ef03e489142a79fe6431c86040298fa61db432b87d10e8a1cc418991ed20960a942ff82a7005211dc38087a29863044c8d94a7786fa11b238cc31b0e3129062cf8408924b188c8b248fb83420ae2476c62121bd211621a84371481204621b89248ff71a047db47f9877611b229ac6210b7214d23ebc5cb23cd1c3e2f7870e836f06dc3fd84f30ff106de0b8884507aa1a14187833d051a18cc3fd8719036e0bb4197844f20920434179874d0fae15a47548ecf09f2281440880a11c9a0e4451648458ff613f41878719036e27d2409c5ef200100a60bc8028902323ec94c829121ed1fee0db830f0e32287a3fcc30f0e3206dc50947f58226284a3f9c4970c963a323c9ce8d08d51c66319861f0d4d06de19e86a50c9e0a340db86210c461c6436187f506561e4c3f988768feb193c35286c30e3206dc311833d051a1e4c42c85cb1ca11fbe2b283808e3306dc3118621061e18cc146904b0d021a9432781f521b2174c2ec85df0fde28b427c850109e61b0c3fa8343126a29f4476881310221c6442247f594ee29943f9c4e71f211fbe18781f521b2174c50d476b82263f82387c0a104c1181e27391808687139c85c41b7861e0cf414686330c0e1db439c873120961a9432782ed0bfe111c387829b05a6459415382a506860b8c32b82c7058a073c06580f502f2128424e846909a247a41968357041a05140db80e48e1f0cf4146870f0ed61e4e1878793065621ec61888728f270c3c48e8c3112291dae273870f067a1a9432787930d86397c7288f910b9621dc43d876b10d91e4e3878917065621d2387c30f03ea43642ec85df0e1e1e4c48b84f312291e4e187828d0c66412c340879309f2140427988c1141a27a441487f50fe61c644fc4793861e18cc19e828d0bfe412c3408a090ff2230c4f58a190ff6112428689fb10561c6687b839101424704726470f8c66139c0fa830f067a0a342ff8447098e0f5486c85df041a1a04176832d0e1e13e43f7470f83ea1e4c86c41b78e0200a638c870f036e3dfc0144c31822630c42b4476b886e42d21a1c30f0c660cf414685ff0c0e1db439c873120960b4c8b282a7054a195c16382c5039e032c07a83af08ee05e4252876b0eca1c6437c81b701ca17641a1522982263fe626c92288fe3165c26347ef90de1fbc3f889e703ea436426385d90b460f6c1ec8ff913dd4b7e1c8849a9ed73dac26546a7851a0cf48f2868d0d4e4b7a971c1fb04c11b6e29286db0e854b860cd85429ff347147fc44418bc2110296cc4550d0a192c45a92d909254aae9558ec0a41b07e418b807d04d60bc4367920ca5bf) (ReplayFast.packedGroup 6 0x20da1a4c5010a2a29c2090c99f09fe20fc0908512824700f4020849a824320b451c85010a2a29c47b28e331c6e134440b8123102a048475b834912720c8422a8a510b7a18d48398aa68c6b24e431389630bb218d4868434988aa0a3c7dc88b50c8a258c5168a350692187c7688f651fed144e41f84ff14722804289882c907f13fc51c899f023e286c27c84fd140238cc4f844ff89fe05c41a7899e8a2348742e3856b1d9113fe9018511232a286c41684ff13e11446902883f105a1444542483f89fe13dc41f5205a40e481441b84fb14b5489634c86c4a40f29c4902c5eb1dde1ad42a084e70d89480e4cf8f7f823e48b4307861b1efd46a602091a8a3ef374c5fd813b1949058e22a83d502c64b3a618c289186142c6858854c8497177412545e18bc217e28f6c327240947ae2f5842ca3d30f2c933519387660e5a31dc5fd0d19176e31d85daa26f1b1483f510b8d0a168c1ed926ca1db1a1493884cea1d71a1422a864924e53b7631e91ec8abb14a432583910bce06dc30e855d01a6203a495c52312551dd629185b70eea3cca716c7c10d21180676e82f68bf318042fc85fd1c5917e675485f90c01434e2d8868c9e5718e486943638aba15641b191f684970ce43c181b31e56092a874c295040e0c32873c2b70566079c7e84e9d86ee11b22edc5db1d3943961ec8368a1a30d2439450bd80da008a181c325060542d6342924c9fd700bc15a4e6b887239aa789ca591e250c0e147929b06051e66776903e8d17175c2d8868b0f921c9c13587991fd641127e5c6c51f493ef62b3856314593e2e4ce81f9118d3dfe90b86b68b070c6c2708582938b148c2f1879d13890c0e1819232938b17544e245e38cfe178a181c3031f653db607584969e4305647b64043808625a20b1c5e7072206dc0b1842c9d2b3a5476d4ee786823b9a78cc971005226ba773c347129127162b3923c92fb2714014897c880317342004ee384d2098a761c38d22151a9e31c86a69d7b179c8744e47a0be0674903430386063b9c91281971d852ae61c5849a8c5f18bc2d8856521d51fc62d8854b21ce1a2a3e7c5650ac22ae23e6c5eb08451df6211877b876a0e5a3b9c07302491dc632286748eaf031414147338782464a398c3d50ec51cbe32086b91c491c7e96884448e2b042403283b5077e1092382c0a10bde031c06292b4870f0e1c21246bda0fa1956232840a8b730c3c86e412b889a04aa2c2c019003a04b22a0c6410d6d002637e8715001114d6033808e87f702ec14043eb86520fea152c0fd019a44da10dc4890849010e10d8a3f028626940218a1507d647a4491828709ce193c1528a2b0d863e421f5c4e7089e0c9c3f886a28087086c51f8143134a193c0218a2b0b860fac49186c321e5112e3e7874287db0224904820906150fae0218a2b043628fc319828705a6188c1f590dd1e02145c187855f03161cbc32a43eb9442193c14d82e305a6086c51f8143134a27943278a390d8610dc8088dc51102478403e8bee85ab06cc5194043843628fc0a189a5008647a44918287054b1884297864f216a0a9444086c320210a9618e8732841f01f444040438286269410d8a3f0c9e010c08686c32031010e319821b147e050c4d28327051e43744f285b90a5e42d41528a390792136431085230cfa1a1c25f844b0892281c87b8a330ba2010c85e865521a2062c3dd82690f023af41078880808717442dc86210c660b3416a82b1031614d43be87571e4e1dec3d087bb032617cc32983a100850a9631087731f161dc210dc61f0d12050c4d286870c9e28e435e85b104360fac44081ff0b9a0fb434582a50f9227dc3c58e7514661594960929d214e233a1f6c4e114410a9651c85b10c3e1a2c3e387310f921de451c83eb110216c4152912314410fae19183ea840b08147de43eb947216c430f868d0f8e1db410d863307d6194c24e83ed14561f1c3b6821b07d62494491861f0c6619541668143134a0a3c3e643ed94423dc450a837b07d628e42d8861f21da3d1c50343eb8abe3c0485a421b947216c430f89e509c63c643e487610e3e1de451084370e0a2204191807d07d60fb42c2858d06d6157c85a821b03161502382c70513c916162c285f28e0b187c2718f190f8e1db439887c91e4e050c4d28633054a249432a8923059a0a3c19282b11ee6062c29a8a2a854b187c2af90b5054a171c8f489230a7e0a1c19092a28d1f0aec802458ba4063c847da4143805228842c5864f02861afc0148a3f06360bb48f4928a8b1700a40a18a3f147216c418d861f09c21a3c3e487790c9e1afc176858b021a044c50a844f1dc641244f2843b13ee10dc6f49123054a0cc22c5c029028628fc51c85b10636187c270868f0f8239243e3876d0f921de4146867f0c661e14179858b03ea4b4c3d588811466111c15286532246127425089f721ca281a152c55f1fe642d20a1c02914420a94440831703ea391c27384eb142a2794089807d0f0a1d2c38281429c8f00a41528881062e28847bf87490e961d843828fcb13ca01f472389f7028642e450a414389be044c0a14fcb8c9e3e3e3618e5e9eff00a4152888103ea0c5c3c2810d0226181c50a42a580522884146863323d63e3c3a3874b0e621db43658fcb09ce13ac50a89e509de48a450384470bf613c44fb92d523d2248c32b8655054a)))) (q (q (q (ReplayFast.packedGroup 6 0x28cc8ea827a814b0fb42938529014a15c455a40a58c16149c2948ef30ce10276294852d00e7077c0e0402f814a00fc2cd85a506963bdc052400f859600ba006c00d02f618641f6800f013a01cc491417b801e00342d2859b1eb218641f6809d02e2029630c87b8805f1b04017409d9fd61f82039c3ed0c320ad42d2859b1eb2185c30c85290a5a14ac729826104be0d5c04e816902ce40ba017c3ed0c1619c455a400f85360b5408a800d001e01cc017810d0c16185c30c882f022243b450a4073801e043414d82d5022a169430c830d065d003e14d85a50b36003416a811507da14a4007802f04be394c57c402f86960cba007c29b001a0b5408a85270a5a00bc007805f034e274a017c29b07da166c2d2852904c60984729884e801f16942cd800d1eb20b5408a83ed005e2af4007402f8a5203bc052802f1ca63adc039817a814b2be440e82fd0ee5003e301829b0b36169429385290a5a003c00b80a500b607040d387bd04be207417e8332957b003404d816e93a70a6c16a811507da2be4427c81d10070bf4197400d801a233a16ac115031a0b54193880306aa2aac13e8b529007010c08a82d5064e063418783ed0c16149c2948a33145622044d28a390c7a07d414682f10e921e2c75d81ad1006120c403d0fb0ce9200e2cd85a504be09840b083568e9f1da490181768907480c90942d58a5a063429381a905aa063c59d42d585aa0d762c9869d0a5a063429381a90c2e010c0c78a3923aa309459f42d58a5a063429381a9022a00342c9869905aa0bf4467818f06962c5c41781111ca2285216ac115031a0cb2165c5290a5a078c0e04115a5ca0b2c08a8b68831f248c0c78a2a822b045430c85a506160fb45ad82d506ba3cbc94d435d87da44ec491411587da1864159892307da14a408a8b471ca62bd208ac3ed16b60b4c14d85270a5a0b04584811506ba017c0d38af2822b0a6c1f68b5b0c16149c294852d0a5603445798b1d2156069c5b980630a8e2db41ca839721b203b47198675109e2a6c08a89d286bb057c07742d5807a00fc55e42cb85960b440c68923063a2202168c923064228fa165c3ed227509ee2e885f482f72c6458382c116350036294852d04820714006835525162d22006c2410b4a1864165830d06b205ec294852d038a0b5458c80c502c22b6c034800d04f605da165c5290a5a09040e28809100a0b5451e8359169105ee120852925162b02006c529146618f42ee8803100e149c515852d0482071458c8b4906b2051456183ed168a0634919874f147e248c3e487c70f961894143817b05a21e2c39c82cb1fe21534067848306ba0032560c529146618f42ee80430a4e28ac2968241038a2d241ac8ac105fa2b0c1f6860b16860634919874f147e248c3e487c70c4a0a1c3c5873905963fc43a1854d0906157c50384ab0ce92d0e29482410a5a07145558b428e9f149c51585a30c2e06349198a3f124616dc3a784d109b613362668a149583169430c852d0a560c2c08d8117101220140114abd96120b045a34ab5956a2e9a555cac114710fb655583ed0c2e149c295924d1e0e39ec846805b021611a255bc10705c2016c8464aab947e0fb455b83bb08ca4b44933860b0c32184429486c1174e2e8c55a84ab1ec22e542708aaa956f499c3608ba71eb62ad655a85270a5228d455b8abca5cb14a45194e938a4e14ac74952df820e3a225cacb95174d14de2db86250a6e3ed296ac3a9075e2e22085c10b0cd60ba2968c5290a5a445a967c39517092e565a7854717291ee651e87b887db14b429383ed03ce06940c68819055e14a4729802f24ce169430c86c1174e2dd45a79273061628cc2a38b9500824a6e51e8170959f07ac90743ed947247549338b3f253618649678b7325a2063486e92d5062e085c4d283ed159d4b560c68880a5a31b0494d52cfa5464ad634c86c0a547185c2364b41974e2e342988b40a537499c2938ba7171a2d042988a2a947b045c08d8eb68087010c51e528b85aa233a939c9a5063628fa16ac2d512d149c6081917b1f0549be0b08e54a4db269419c8968a4cf149c2948f81249b0174846522d8a4e14a40f7922ca47b43d41be522d877a15da5aec1a5055e08ea57ccb3b16ba0a8457c522987ee0df286cc5290a56122c1cb4533a1b214ca0c7c18f110148765a08b5704262b42903cb4116ce0a845824ec783c63b1a902c60b0c2e1864308815f02b63d72901c5270a52415e02e9056956b14a455a51eb83be0a0a8eac5270a5228ac2b08a329583233c1358880957713bc50a4ab5956a159c2b08ac0956b149c2948ab5157545062f88b56a1a3149c296822503ca0692839c61720930eec2344ef38ce60f0c72c4ed181a2450271dc59b0b4a38ec7634ec9878615d253cc3bf088524e61df8ef2909b23041358872909349bc183483f8b22475229fc5c70ad614fa41bc4ab0cdd20b662c84171c0d18be30f862e902f192422a8122902b0f548f547df8bd60f2c2164763981a34bc0978cb28c6b1794323925c8b9f3b6c8c98762899347f472584c88a270c8486944ff876a1f7c245801f07250d261a484f90a0a2a421a4ca8509e629f2090c4ff133e04841a485131471145690e85ce8a27280427c8a1a869328e422a8349023e41243038aad09fa29e21a4c34907aa3874426850115590d261a4884909fa) (ReplayFast.packedGroup 6 0x10a430b84c70c16203452b8a5f09b62c0c5cc8b1302a21e8c41886ff02b628f437386b716fa26b48eb834100190b5602a85a30c2e149c2c9852b05aa41cc1be8469239a101a174c00d0c16185c2948e8d093629640fbcf1103ed0b5604680550b36168c2948e9308523a340bd82d180aa11942948e8d0c2e182c249825f04e6279a165c6250b6e14ca13dcb9d0a3e2e7a139c27308f211f4586427397261214588425f8202461a12ac5270a5601b41fe8e77232d00b601e80d10059072629385291cb106e630b85270a560ef491e41b582ae05ba0bdc415082e2e420bcc2c30fb105d626d84d509b2294a0b4c3f923c1055626f84e11495045653d84e114fd042e045818d09d9015602a8afa814714a4295919280e705748c7405580e62d5402a8b7901462b1c05f859b0b4a14a4296817700be04040e08b0b1696097c78d405581462b1c05f807316aa01545af80fb0a5214b40b8814502b6057c0b08b1f16162b8c066835d01ca1bfc0bb86e700be07042aa8b4a814704bc58f80a30207056c0b840a380aa01cc0978b1f01262d2c5aa8b5f0b3616945bc825f04860af444f40938b361694294852d136e3f640ad815904c60712039c05516be14a4296817900e62d2a016c52d0a5600b485e408584720cb202acefb211a4b7c5aa92d1169602145bc82430b36169412f860b0b46017402a804d017e02e45638ae3025e2c7c0498157147a2c2c16a86b708520b0c0bd81151715024e5718b870b36168c2148155082a2082042c08500aa013405f80b9240a05c2042c10725a22d2c96f8b550396024c3848085006e028c013924502da2c7c0af816116162b8c07a8fe50aa903ce05f80bb820e4912052d1dd0dc902165c385270a5a02d405780b316aa2b8c5638085205209ec5b58b3d041a0722051c39b0149024e9688b4b01262c2c07a83ed006e009c051805d01521b4406380a58a4e14a40dc8b868147024c58580f501961bec05181451ca9028e1ae80e481271b8c08180a516f2042c0ba8b55012603cc56380bb15c605a412a80a3002e03ba079c17516aa07ac08186190a4e14b481485491cc102ee37180a516f2042c0ba8b5501760e6c0819133169600dc01380ab0a6a051407984af171203f424140bb812607ac0af9270812714a4295805d017603240608ae3170e2b1c049840d08264b3a0bac59b0b4a09a40da82610172040c0528b790b4a166c13481b504c205a40ba41b5814a2de40da80a9016202b45638ae300d6057c05141b5814a2de408191270206016c1748b4b014a2de408180270b3609cc5c581b5066603f45c4815f0cd603cc760835884e719a45c6410b814a2de40818b4b0482042c5aa824515c605a407780170172028a0dcc3ab17362e24336916e821709040528b79037207ac5a580270c16166c29486af0f5e0b2c085828117162e2405480fd066506e6120831106b102965a581b9048202941218ae316aa02ec84541b996961cac0dc8b5503963bec5c380b5171a09cc29385290be20b445c541b9866e182c2cd81b90d6e00320dcc1b91719120e1f686d0837307ac19b8103169600dc38980270a521ebc1658b8b05c2042c0e78b8901fa1b440548483170e2b3c14084cd1f662e142a381b9067a2672266c5a50a5214ac1d9917b072a47bc0774483816602bc5638ae302ba396a1f6c1cf05aa2e2a1aec4710a5214ac23e848517121dec5c24333806e073c36842d58a4e14a45c682d18cd215c20bcc179018a0b441608b0b02020c440b642d185aa44745c5865105a10c460af815d16f2029457142d585aa0b34305880712c90b560628179048207b414042d1a1f62e22165c5270a520e6c0da8e59171506d61cd92d5074643645c24179859a06d40bc82bd16f20b0458580c5225106d630c90d10566411a0bccafb01f6073459e8179054206d4383873f05b109ee0359110810b01ac042409d84ce0274131418f867a22c20bdc0a50a5214ac1ca8b85082e228419e88b2814b14a42968241049207145a5400f8ac64492006c00d04f6003a006c00d066e0b2c05288cf04f625a42cd85a50c32097c417833b134a05ec18240a5859602940068337119e063c2cd85a50a52394c823825e831f09ec05282d112d200342d285270b2614a42968311057a0b5459c8b471cf2063a16ac0a505aa09ec197431184f6029416882d507da0cbc5ad42d58596233c402802e859725a400683370b4a186419c8345105e26944048805059502964b4800d066e0fb42d286191fd6029419c8345105e269440482cb947a0c32052c8cf04f6003419b859b0b4a14a41658e5304be1b0405242cb87da186415a427b92d2003419b83ed0c16166c2d2818d04f60b544d283390086233c33882cb0906097a16ac52d031a149c006833704f64b1c0d4896907da182c021818f0ce2157c188427b85aa0ccc13d8327134909ee16a827b0667003419b85a50c320c144d242d585aa00344b48339031a0cdc1f6859b0b4a18642938529146628ac46788810c7a16ec0fa8a39241647542e882b1061e1a6419987850e921e2c3bc8eea8667168c30b810d02261332188cb37167e0af41658b3285ab0634293852d03522204491818f06222ce413dc69906b90456294898d0a4e262c2b0898e801b25a400682d5022a05ee2938a2b147e16dc134830f1e661f243bc8a390a52)) (q (ReplayFast.packedGroup 6 0x2c6602b90fc8993015c264471580ae1c5258bc05724fd2c4e02b8e4a9623015c8ff4b0d80ae4382585c0571ebd2c2602b9218960f015c71c4b0380ae43fa580c0571d892bfe02b910095fb015c77e4afb80ae470257cc05723892bd602b91b49037015c40d489b80ae226a579c0571f612bbe02b8fae8f87015c3e14aeb80ae406a573c0571ff52b9602b903288b3015c22c436780ae0d9a571c0571e3d2b8602b8f028f37015c3cd4adf80ae3aba56ec0571da52b6e02b8ebe95b3015c76b417380ae05ca56bc0571ce5008e02b802280cb015c0324ad58d0e1a14094421589c613645094211842a08445ea4acf9b0e36142098c3a959b2fe41098d488db3249436c87b295971a0c95341bf8bda17940df4ac981ee038a418c3ab10612076144881c8eeb19e43ba42058d0e08120aac4d502a9120e3528482958f02e493743638b3e0d8a289c6270a252b161e58e6a8fe3187c3f84ac386723b720dcc39d03712b061a78f7e8a6b02ac29a4abd8b3e4b6a55ac5d11e692a363258ebc91d3188447447a58c4e1e9236cc6230db11c6e0e7871a94ff015c1e181ed1e05295e0a880f501961214003912c9063147c4184a5386460c8442c485586363a5a2c0c6c90e8a0a2442a858105e128ce2d2830c94571134255846886bb072c7bb835c93a70cc419a82ff056927162048407077226de05e84428a171034241850b09e2211a399c0570e6519465f78c170ca23042003c6e70eaa0244003838286df0d6c1ce836e931b11343228f2893171a1c14790f6928b017402d8578928702842f7834b1f1924f62d786310942433a459c76d0e7218cc1698925058a157c68140e9a31a03a2456c247048a35b2454cc3f186a090c62848378c8a20da2aac01b003e04b20c8c1911dea1552450c5cd0402020411c489181f20392440c437086626c2427c3271c7d20c607e847d02a2129478e87a2905f0afc4a0404b80560f8c1d2804a904307cc18b82190d9e1e0a40ec627062a40ea40cc5ab0809203631392dc901316c4403c339200d20163119230897f112425f42179b1a2f9c10b8d408fc31a742e5832c8fb316bc4e2424b83f2092a174c2e91b660a8c64a45db8366176a3dec61d05523d0a2c7c67d0b1d1ee6146920c8f5f04bc684476985460a845f442e9853a0ba22f0c34103f217822fcc3190bf117d62e985f48e7f1894791472b889e435a38bc2631d2209720b1c1631c651afe35f84088e27139c23647098b621a42383c61b08d91bde306846c8db7186c23546d18b9a08e235fc3cb088515de05091d323dd12be1ca849a88ef0f2c2e743b18762431a1f6c0250066447a1aec24504e10c46748900103790ba61508ca085ab18f436d42d184520cd2165c4db1519095689e802c839300b41b592a283730d6c1c141b18e2e038a0b7c1c703b2076c0ea8b510b4a149c2c9852d166a2d7440c40319c7a2502016c02d00620c4402ac0b902ed00c6016803102de015430584650172423433a859b0a4e14ac82d8e7b0d7e05c40b086b6801f14a449e86d1001e159c4a1402d80aa06c4293852b06ba00b402a81b11d262b9c56a859b0b4614a4562812f15ae10a41688e8d08222b920d8c2550a4e14ac02e82d482f7033c23b403180aa00b40b781b105d20ef40e48add02f62b7c293852b0abe00c42cd86170b4a06e423484d11cf60fb457082631d8e2b6c12182bd115a0b2c45443ed82e2057c0ad9205095e013a174c3bd03922b740bd8adf0a56149c1be859b0b4a186429484650cce2b543848aeb0aee46840f18ad9056a098415083ed05d2056c0998ad685d32b6c56f8ae104860af4448427b83d215d20d8c0b90ed205da0bdc669245905be01680550c1605bc0bd827b077a06c213dc16f04f50b56384837c82f7015430b816f1d2611a20b7c0310c16166c2d186170b4a119416a870902de05ec38383ed007605740ac86f7098e1abc174809f1d6d1c262d18593018e4412383cad515d604f4562416f88ca0b5401885a30b26101c05f81090a5a14ac576803b00d6008c0b786f78c2e18640ae815901b51b462948945127909ee7ad8ba704f616ee5508a1c8a93031c22141b18dee06c433945338bae13362d790be895f182c30b86190c22013405f8f5c8907103427e850a87fb166c2d18428836b040406381b487db0c440b7435d87fa416c1be42d58c2e149c295904906f9042e05f91be805b00b408582d486672e9c8a08b9c85ab0154046833305aa0fb425785a31d26166c213835d0905013e027817686bb01547498465099a04bc566835d1595133602a8e9308ca2bfc580835d88260d72257c2d508ca182c30b849289072b240978afc85ab3a4c2cd85a30a520b521f6c05506663a4c592808d1642104c59085a300aa3a4c2cd842708ca2ca4305861709260d7623c89e686670c4484085a30a4e164c295837d080e031c12a431182122bba08ac4d502290b562148e8c821700b4085427384e6298c26d8a7284e7138426a8a68821702fc08582559e8a2bba085c6190c16185c8768055017e0ff4085417b8a4e14ac1dc9228805b023402a859b0b4614a416a806d207a10a4746817b0c160b5401686170a5201542cd85a3011a01b481e84291d1a126c12a80bf23620634018831104e60424199800d248a1ada199c6a500aa185c2d184c705d10c462cd85a3011a) (ReplayFast.packedGroup 6 0x1674214812b8256054627884fd0d061a1450a412b8d0a04ac27989e882571a0c78a86090256010a0a5c6850d06184c30485a70b3a20ec0a58497161e04248c7842915d2120c0a8850a8297040407780d1164e463c34286830b4e16742148ae90906052c285c50b1071073e209915f0dd606e20e6c51f1c2d072e0e681cf03b2072c6af41cf839a35440e78d7e839b07340ed81d71aad1ef60ed926885b303d415f882f231a0b623d7cfed0045170e2e192111f11000e12280028ea3105c52b46e1975a306c0978c288d630e7c2088a5687cf2ec460f812f18590d7605f80a907ce14340978bdb17fe0d74601450d995632a41ae8c7a87cf348467d835d1a490e765f58c431b8236fc1ce8c9087cb318465f813319d90e761ce83e1882e2de20c8cc7b191231dc5df8c1f18d63184109819081bb03741f28c1507c230021f2c3e307ca380a025c6b90c82012c28640dd9bfe30341f38e128097012c08386b90c821a0406e86af0b22166c2f2869f0dc205dc82b805b0cde117c3de436f98220f8c70040dd82e21194025810702ee031c05f86b90c8219bc7728e290d623e9474680dd0da61d8a06ec04b020e05dc35c80bf0c8219bc7d283bd1f0238a474680c5018e02a40258ee50d7238a406e836f13d51b4e20a841118a9012e35886b90c8219cc02584650d72190428646b18d721904844817080971ae4320804b0d651436369869c8097012c0b84217842e2f5c566404b8d72190433981091f0e1ac4714816102be3e948e68e891e8a016c05480bf03864154286804b0ec514366118cad082e1432025c0010e161d4402584151769143664b8c2318e2319464080f70a191d46000870b00962f1c5da8c05073e295a385c7af17cd012e0978d0f1a4e348c66181d701ee0d6c02546e18dc214f206ec6b91c9e170c32080dd0a7619c48a882af1e81037632086b91f2205c43588ea720e20374232867281bb05c40a2908d0cda031c06e46e1820e150c15787fc86df00040a2853b0a3e369c6068d4b1966381c62c802503a203f41d086d50dca462a06ec0010a5e383c6d58e091822316c1cf802523161b94370870b0ea20dbc700853b1a9a074410986c7032a037465b4b8b86e6008a3b0c1b30fe118ee1dc84448b7f04b48728022840b0c640fa85bf0c760bc2017c02f04090fa62d987790ec20fa486285f29713268c3ca89668e67041c06387328bf307d42fc4b879c92387c146833d1e552e1675c8ed496fb1134254846a927300ec49c4b798156295a5b9c0f701960a7c06f4b6d875605ea544c53b238645aa4e3c6791fcd082e10585ac926b006449a41c1830a0702419cf6110660e5a4dfc4e71ed5249e1448926911310dc444484b937e13bc4e3450d85824242283c83b0a1a212c5448507152929d6881816b01720192105c187041624d600b8298924f0a1c4a7490b807e078c03248ff830206a246fc0d90c3a3e8c0964211842229d244cc5d70baa174446f4843a29e0ec44c6450d8a1a4a44421450d8a1a4ac23dcc90b10be249c47f88990f7224d25b5c26b10412da647a843311b91b3e3678784911310cc4444b5f8c8a04aa4d9c8811366272a440c881135210d44d34b5d9a1234bc2f88d3894eb351c1098bf2908f0284022458f862e163a420c973067a29d241dc83b0a0213ec27a8a80907720ec42384ef108120ee27c84f31075296652c89cf13120ce447c4a5994b222e41a3894e94b30d0419e88a683ef29640fb4833803e008414c4483890613cc280883286bb0e741ae41f783ee3c4c54a458f83ea17042c74b5b851e0c9c8db4b558c4e0c5435343db87b20f6c0114b53852206925a8c45515952d2e2f78e42963b0f6458e4a9b9d1a49d249ec641128d23b602c82e088eb18c43c4876d200a064c23a8652852f0a5c08b830691d30b4c3198656903f19f474d47f989ce455a389c0611f9919660f481ef056916062d9843721bd15a619c881c897b1fe4234449989de2a6a10ac1fb0cb105d60ba8215148d0fc618a858083630fc40d888c109320d0c45e4499836223041f888c30baa10d449e84cd117e0dac22a871283630fc4461864f036213d427884ef0d86207c45e88bf089a17ac24c9285232a192445d889f11620cdc2e483cb09d618cc146856911d2490425e449991860fc424c88bf0686230427a881f113e18cc8ca834f11620a3422683370c9210dc25e8569893a057c24b44bd8cfa159c2d7862111da40e43dd87b5097a1de43a2916505f11266277834311810fc6461864f119a1b141f888bd0932399c7128fa5117e183446384ef0942230431784d10f2d126646784f30a0213e4460881f117e0f5424c88b10286227a1f8c5690f3e1b247da873f09a622ec7b288c08363230c27788bf09e613c44678e671179063e773818f113d023e2cb859f07e201bc829400993c209ac45d40058a4e1872001c1cb00121b940478003000a06c25a4c34f1fad2d1e146811305f12d16321856d1e6d2d0e30282f28da7164435740ff81fe1b4a42ac11309b6215259fce3d23152cf6135921e967719f495f4b3995b20da259bc10d1f6d2cd632086729667070c0e2806300420e520aac17502aa2a4a594c0f901fa318a02bc0571c7524e602b8938964b015c768402f80ae00ba51ec05714792c8602b9204963f015c8754b1d80ae442a58dc0572351))) (q (q (ReplayFast.packedGroup 6 0x178c1f2839d01ee14345b9829f05b505fe83a84430876423c02685cd046a314411d840902fe419c1b981a70526226a0c8d083096a07240788a6b0d5a0cdc33384b3135e155c87d86b90cba19ac1068683061e3d140b891cd00b6013405c80bf02b60d441a781c311320cbc8fc8191043e08bc95085ad08a611841e28adb06ba10cc44088d103f21dd4600435d817e24a45cc80b907ca076c1ce80f706ba30b45d8813718ad064614d91810a320ad459382850e0e0dac7ab8899032210cc44088d1207e07e43a4874d12561f2c2078f3314be29a42778a72832329547ab8899032227f429181bf0ac234b40978c0a837f277c4f78f8b1432137c1e340f1a1f6420c2a080f120da310a078d0830a82167c7a985ed0b42199c25989af03921ae425a865d0cd61a0c18784d7045a3d148e6805b009a02e483e8a550c520c94950819708a606fc56c807b01e204341f08433110223440fc879d18020a3431286008c53062c2ab8e8b034e477c1f0843310222344314879d229231921f0cbd712b62574277895883b7076c6448c3d17c636741f08ccc89af420c2a085a10b2243ec836823882ab055427084d698cb2864630c43713bd316e833917306c241841e88af894ef21241974a6d889e47f47b28a76949f34b46f381391c21211691a8393004206f2219c84514da21142198a4e98ab164c2d2823a98a3165c7f14c438b224aca496cad9125930e61da8398983f087c7e14c0387760df25bdc10514d52c9e2e6840690bf17c45e741b18362231242ecb2710f9216e42e885f0a06216a496ce9d00450c7e18f8c00921f34f46bd82a119091e764aa843712b908c611889111226140c48a423184621e7461c4231a0ee2374475850311cd088611882208f3b16c480389990e7f265427789968a33165c92d44d38a3218ec4268f630be2134c18f8dec8a332dec6018519063e0a7c4968435127514666c58d010a3230ea2ffc5ff102226cc468828903f2300418f86270c0114362868c1e8bc732746ee8de719ba31245f983a307c10fc6404889914aa17dc3ce879f0d9227f4487852318860fc4490873f122d0fc61f885e31199310e4cc899509ee264a2f1d0070bc627d261fcd471bce14c46ec48099012234261cc9f5140a140c5094c35922210d448b4c298b6216bc5144c25933a15844cd4c239b46341409b8be2983722f4135886e983309ac43188791e0a21a2602c9a1145e259446583392165300e67f8c390a3235f24fec9fd13da140c5054b399672008a5ffc66723312ace5598bff193a0a846a34abf820a461a559cbff053e0a7463b45ff8b6216d42ff47cf8f9e2afc5594c0193c610dc50f4931925a24dc281893097ff350c64882a31b5d2ef61e18ede975b3e241e18ba09253009c01580251779240e0d190611205203e4078bd6902324a421a8810927f2eb449f8a2683a72e4c0e9490f9176278c4aa8991100e243a404cbff0866255c4fa89111012264a5ffc8bb13c625544c88809121d2fae21a843713a92f6e459874697af2f5c6db8ce3058235a25ebcbd719a60af46634bd7857e0b0c6ad4bd5857e0b0c6ae4bc7872a2ed62958f2c975b159c8904953816e01ac4a98602974706140114ba18af215c40f49278872f17ac214842507a60e5a5ccc03517312e7e84c85ed1ef12e768ca864921323a3424d4b9b8d061aac17d861c972707640e881d70fda35120edc1db1725074e3f681d291ff23fc0d489038a5a18723f6c1c70fda072a0edc3a5075a36620e9c1d303b634fa2a3c54712052e6601c8037198900fe01f81df00c92d661c69166953f2a7c50e4b5796b22d5c30e4b97807e01925c9cda50752365a5c8c6670d892e3e36086c50c8245625c6c1e503d60ae25bdcc671916322428c8c1a953f159454f4b7983ca07ac15a4381933a264c1c0899489af276c26b8a0896d30ef41af83b10ad60e525b0c29105262be458483688d7f1afc2224b4d8b2a169c203486d82be126a004c00910d92c9e13588ca961f17a492e458b8b1610dc574c43313d523464688b6911a927764ee888910d927761358009086622f21fbc3f722d5162e4f1858b13b92b360e08e53056d29ae34180f10d56034a45bc03f116d295e06580e6936b19ac36249af9f3a0e4c1b2846c92a7251c05348b795f2008c0be82b68deb1a0c37a80f08c7721d413588c2817b02f431d483b8d8a1b04320836c80a301440d248398486091c60c43df8516317c1df846a86db19d425a84ab01e10d1e19b82bd04ba227a1a0c18f119d04ae2e5905304710156241812b06821a1434185a70b3a147c0fb8ba10852042402a434182561a14340834709060d0427683df08e2147c5d0848b08ca2e5c5c7841106d91bae27984fd1e32299a241c6830d021b021a3c6830d021b043098609092e04ac1a081511e890d0628e8ba482a31a142d385950d0213b42328fdc8297184c30481010212125a095c14b02a20574095814b02a20564593815d02c22dec34286830b4e3b6c1a083470906044c4bf44838d060ce4467434786822c3c34286830c261a1c4a9884b05860afc0db8b4d1fb62d821a0c6850d0e13cc1a0894d068e22da1a0c33d068222920a8c14b0d0a169c2ce86870852120c0ab815f164e2dec0a886eb09e625c419e89ae8dd71a14341868714d6044c4da450b89e213f450a44838b4e) (ReplayFast.packedGroup 6 0x173411185ac846308c4641829d18e51ee62e68b2708ca10123d7c12f02622fe23bacc6f02762f3a37ac5cd0475195632a8abc8d5333d466885f119dd199e2f88dfc8c5316445204215842a417c11c418b8b3e164406380bf0315000e6d38d751b8a33bc0018c58843b368c10e80ad18ad000e05680f7000517fe67d813318f5178e16182c11b79171e6748ccb057a335a0c5c18b1fb9162e57489da8a6f0cdc1a783510a6d14f649f8e148a6f220446888110f4a30020a3cc591a5e051c677421d843a368a286cbe7182e17c460644d7991a32f42f88cb289a7021c119806e8867384c6d685f11c35103e114922287e317b47ff43e58c3a19c41548f4087c30cd419892951f720a3c29483330cb215d200ac06522f615d400a82990009076e4688199833222a40ed8d92873b49ac198435d996230240978d2a81130ab47d040518a821b12008c17100a217ac0448010853f2f5c4ac408982b615048414011853e014400891cd22ba17ac2148f3d07ae022218fc3cb0b92101a14fc10917fe01442f580111f6e05dc8e690fb2106017405c8ac50cba19ac3978541072e251c13f8337246a417c19882b909da05540ba835d063e1ee414f81131a2d08766768dc31ae6315c108c0f70439074e2cc8818837f098c022881883570f4403d41039ca6070415a40c1953e13843e74051a106004402891b10182014408191cd0d7a15020c5c46520f9014683680510182199c780866b002206ac159818b00b63d120d5c6670cd6197435c80c100a20f841f28f651e0206ac22f868300223d1405c91cd02e243ec0af805b06a2074c61c8211037e178a108c8ff073906ae333866b0d72030402883e107ca3d9478080110d4a3d1405c91cd02e243ec02d83510356134c6118ab30422216a1f2c54107ca11948e6840a87cb2af4063907c87c301441178f7b0a81014633386b90cba19ac0088683066208bc02843df95b62e2c59c43c7a21a0a5c3d7439d986a0d768138c75121e17c4174418b96a60ae2060c011204203020bac1551a56379409a8c08813b169404e40c182ea040c0ba818b0d72197433586830a8242642c885a10b3e166c2f68c3901820d7422f846509da0da430e8011021a10ec7a2817104be0134560811d16262be40c085ff101e2acc47e435d8a8217b42cf818b0d723d4c008909908763d1405c805b038605548fb835d04fa23444ee88a903b709246aa417583161ae432e866700220e740ba845f08ca13b426783d921da168c8c48b7b09da10ec7a280b902e243ec0268947069e2c0440485e303b6294c7b14175873a062c35c84b30cce46040e489af16f600447a280b902e243ec1a8834f087605540ba85e31a5604c4658439d8a82166c25a865d0d063d1405c817101aa05aa0c5c6b900220cc40c5822f869e05c20c5c66b0d72004419a8331051e0ad40c5865d0876199c3418541213201442c885a10b3e166c06087a720ce14f441d8e7f02aa08bc1f04051866201442d2926a86bb32c4604813b1bc905d64ee8c0113660c6c6c5405186620cd414790e924d63ee483381750b322bcc29e805085472be4159429f921210dc4864231921e0a8c14f8d3a84430acc15c8619044108be219858b228e1584630421d8582000a0eac2910569074e7cc88450aad05fe115821c81e3074c5c98d3b03aa35fa008c0112105030634180d90d5216b2008c23106ba08c41ce806d045e199c07884650fce1ae432e866b08be0f7c3418011230a4144276805b0182131457b861d01b20f1c35683012236049449e8221057220245598907123205fc49043c7a13215048ac8c39239e060459c439d845e199c07884650fce1ae432e845f04621a0c1ae801109da133c87685970b5601c4580914d010e016c481422f8d72197433580f108be08c4341822d045e4af427290650c3a0ad42cd88030d6d08be078823108be08bc1aec0831e8908be35c865d002213b41178b0121d908c684190fb01e211941188c5106ba17341ce435d81e208c4621854108be314435c835d09d90b6e0319096846343ec078869908ca117c11885cd05b61b141e385a307390f1e341865d0b9a4a8428c839da39a101216dc23101e2173434c846508be1a0c3628b91065e19743f381ff047244fc481423181e21a6422f868309da08c4362865d05b615041ce8619020643b21cec0f10d3208c4362868308be197416d854109da4a8428c835d8206133a16dc5910b42166c9508238846303c434c84ed08be08be362832f0cba08bc30c859b21da0bf42a0422f8d0618745cd82ff242e150210fcadf065d06462e38cf681e30644078419f89de28420ccc8ad11510646841817102122ffc87d85eb096619742a08f45239a4a0c0b080bf072e10a48b6905f0a3103c687d90830cce03c43f3909d033e066432e85270d06419c2308ff30d7212d42598f4502e2013405f894709920644621854104fe0cdc11841bf837e072e1898321134506fe498831b120d064635c832f0dea2e6c17f8a7482ff0c6c61f4175856a29da078d0fb21061ae425a865d0cd612cc333864f041a1a0c0e489af0aae03c419b8a6b032229b40bf8f4502e202a405c80bf02b60d441a7823518a2394c0c58b270396087c1b581bf0866300429b84e102e906fe52a8f571132293c4fe85230ac206fa10fcb990e0e24a415983f11012)) (q (ReplayFast.packedGroup 6 0x1d8a1f0c3e109da3efc3e1832e843f054430e804d239a1194275818b03a6171428b85ad2542087a4e9cf510486091c61b49c5852a0a44196442b8856341245acca717fa04bc68f470b8e163232215cbe3025e32220c8c3c3174210ac2b88bbd0322274a091c64b09da0cbc09184c5023a2d8445a49319612456a1a0c1ef2335063e0c7926d06811f3e950917881e347340b880f1138a135c0ab906d05d72d74097850c81e341b44e286a9006a12ac01984710a1a00940b8814508ca135c07a87a301661f3c37d86ff0df21bbc3f6829b1262071c17580f0926324c436349c58956489401949b3828a05c24d7c7a3000e1bfa498d1ab0752385246ac3cb0f9922be45284f3115d082e30a820a806700cc0b848d38c3e4112468c161164107167ed81c4915b16d459e48178b62448a3f6c0f5214502762cd809c8f7b03d452b471983d22a22047c5a7011d199e40b8b1e8bff00ec59243678bae48e2180c30106cd12b60d08e46854b009c152441b8c962c5a203c68715e90f9e3338df4853b01bc14e403380660a66255928084e7397c8c24033a0da00ca0d5d15d0446106a060ca2113d6142450440858b3a169c2164033806603040d584a9239212b4743817700b602140aa8014810b12ac7c88084835700cc255844d018242dc8e68f4500b60216805880e806712ac0608145239a02147a280b901320e4401940858182473425581451e8a1b0c05c8085213200ce4a28032810b12ac3618649128e11342368f450172021406091cd09523a1c0a2815f22b60d7c1ca80330aa606ac2c5835c835706ac2c585ff07ce0914644813d17c506ae0d588d509b223aa0d5c4df09aa234a042c0c1239a12ac0e484a9089a100c84d907d169a42dc1b98f450d861b14139805b009a19249428acb0d2e06ac2038af918b60212139c03b20fa1b0c3628649128e1adc1a78acb0d2e101c1e880a715f2016c19690610a3100ce019829903b604dc09987bd177d076e1ae8415043903060ac80c123c64af406087ed1f4e12a445640c1a0da1fb40608e5f1f221a742c8859703b610b406087ed1cbe3e440ed84ab0876055c8ad864b0ae223fa0edc44d076211b2060c4ab0fda076c206844d028a11c40ab81b7125a055485b8571018232f409e8c1683b712a43f681db0c924a247d282fd02ca456c2aa839483b712ac254844d0fda05140ab815b04e6016c06388ff128a15ec3258e9d216e456c1f091d902aa39a40ed427382ae12a43f6814508e2110c49881450fda055c0ad84a9088612b42268155157a426c131827311a2195448580410912000c38c851d082a29646294931925a317420a8e12925b305465d8c5d19e624ae59f87a28fdb056c0ab844d095611b45ce86c287fb10941fe848681e31fb407849298d0e3ff238cc68705fe28f430e450b8a161c62477c4f11179236e47784fd09e6236a477c8ef09e2238a48cc63b155613cc42647198e3227da3e7ce050f9e366a487c2bf057a3322484c24517b10a7614e8e5691ff10cc468c4d7027a1432456cf53023e29b42cb85ab05f6390419848a983162b12440c04100462b641af846c90bf3aac75885f48efb14ac29485a30b361df242dc27904ee0192019d0fb1e8a473483680a9053200cc10e813702662ea214cc299179a0d7409e8c6a8533216c14c813d18ce17c4637429990be2f22019c033206e1b9414c835d026e04cc5df42998f7a04cc097829917d91ef63de8137176e17c45e047bd991617c465c4299804e04cc09780fb0f7a304a0e2d05f038a0a441584187a2f20a640c3823690b7341c2f88d34908b13bc439458b97d6162a1edc3db099520ee020916d071a2e8a416c5af0b6a21da10ecc21176604bc61741db83b6087240cc3c319ee15c2407c4330a1a04dc5ae4803818e29e23f0c4ed0da7113c26746558da620b20a3c147000518a6198832f045a0ad229bc0af016a3102001c80f000500468368010816702c40598da680f701ec35940118022420a17dc7e1065d01ee35a860f201d005669b8cbb025e3052008c0111ece3e947148c391fea190434184b500f63d9429b8015051e0bec0ad812885f718a430d859f0b42164432a8465080a0da453c893905f519562cf85a10b22102455e89c506e60bee02681ab15f100560088e291ece01ec31484b505c2004425a807b0d0619047b385370c360bec32a8e290c5212cc2cf85a10b223e9433888030aea119428b80151f42442411d462980b618a2401c59f0b2210244018abc8cab08bc7fa42fb8d0619040088f6700f614dc2598e291f4a0bec15482ad0ce2145c2ba90570c5341d432a42fb80223fd434186411ece01ec29b82fb1cbe0cba29bc59b20ce18a203dc171002201ec0bac15b1fe901ee0088f6700f6117c2cf84cf009613b203dc0111ece167c2d085911ed238a47fa8fa523021a7429b846d08a605d40b88155087601ec97090711e8a415c219453780223d9c2cd86410d06118483381751f7239c47b385910d3a46040aa8291052638a421d859f0b423da47fa8fa500f705848388f4500f610cc026892d20ad05d60b880111ece164434e91811c523fd41a7843b065e055429b817490230c5c18d887e901f33bc6ba82c11b8908c6118890e90132be415b4427876245cc213480386f6415a314c61d08be18a23f3c29500451f3e2f88dfe853b) (ReplayFast.packedGroup 6 0x140c538465d865e0cc414881970569169e7db85a689d313a490044d38c2e182c26945a793f6288428789ea87cb19c416e83e48aff3aac87c863712ed150e3c591f28867150c55842619e9e0c6c127c9b91362273a02bc057210504ae7b29051010e01c43694057976204ac33690fb239a3d1405c906d00ae056c32e81f700ae056c7a280b920da43ec8e6812b0cda19ac32e805b0cca1df4454883f04c21a7c34e868108be0f9210fc21f0c362e2a10fc21f0c3228ca10fcfb91e81015e7a280b9009a016c02e90fb239a04ac33686650cd6042402b86871606087c51e81f7115220fc130869f049e1a72130c15509da10cc1a44057825619b433590fb239a3d1405c804d00b6017483686650212015c7878685089e3e9c26982610f4d134e30c881b21d909867a083e514b20aac6eb823515ed015e95b825d00ae07dc12e8f651f4e1e9c85084d31e860c441558af70b4d04ae09582611e8a0994026906d239a0d3c87d815b02c23c3c34387c3089e1b4c32e85a32159098687d908317623d14026805b20da4734095815b02c204241aa87cf17fe1984901826103ee026476d8e810afd09867db844f1eca1b4c30387a70b56167c1ec8b1d04c246241978a5303823e7c62890610b4d1f3e095816102b647348368f0f0cbb3edc369860707b21b048c4865505d629c22d3cde9042e220a095d1cd0255120e5fe8d9501622ea2108c0ad0421093e22f8928843f120c2d2868709061864186412b9e8a02e402e812b043e42641cb421f9e8a013410f8b031e1d087e1278f45017204ac41f80990e0a1df413280a900b6017487d85a704be19742aa91710ef6179c10f84288cbb051488d85e70ef645545d545a79f6e3c3a241c0d514e9093e0958b8f06863c3a095cbb11e8a02e402690fb0256169c12f848304ca02a4026805b049d16fe4fd89eb0a062822127c1f71e2a113c7d3865d0ce2093c321832f066230e408191f90b7d1976227881b215a051432e825d175519762278e81030a16fa127c1f71f4e19c43078643056630e45298655049e2e822d3c12b1e8a01342418f45017241b487d81f70da616ac2cf88b504c62962095cf45009a04ac241cb0303ed04ae7a282650cba1b0487d8483009a169c5e6869903ee046408e881b089e3d943d384c709921f3c2d5812b13892f36360857d03ed169e360860703ed16762ce85a7085115f6273857c97930acc5dfc60f0ce12ef642089b91363143c4d8484190821a9c287897697772abc542850f14e116fe08e8119099211942df4bb78c1a19c25d9cd11193204bc5f84bb18022286a5d7c3fd0c7623d25d5ca59175336546748c531b7a08446b74ba38b16286a5d0cd831baa373c6238dcd0be2104c5384b9b97d2323c0978d0a94a334645fb812f1941134e12e818509a63a4475144d3830a0c4419843e787ce36521ffc3ff09a6022a1ffc3ff05390bae17584d689b32a4426c8a5097330ff45f04b938b164092485c3b722a6242a5c8cad908d12e2e579830c963f24fc5128fbd14691da60308059088503265dd876917a5017e80a85ef00be0324141901520f61c4a564c6a30d812a562d88ff69303198c30e488f963e281c27b89f6911b0afc564488996020aca1a4c349155d21ae4448323063621aa444c88f062e2732441c88311122232478ca1d14822a5426d89c1005225ea220c9c911e211044c04aa3955a2aa4535856115450fbe06191e11f5a0fba425c2e71095119e3068466879f0f3c1ea843a8cb7196c30e4b85889e11a25bdc0c320a106ee0dd826096e7452c0368f2496c318dc31c897696a70a344ae4b4d967a13e459fc4f313f1276626f84d513b12cf655d8a06964f409c18b8858964b13bc48a4a53943e0c8448b44af85be12ba18eca5310fe0c744904811902221a419189a2964322c418d88cc963f13f427c89e6962f07f40114b0983b23b8257bca1f064621d257aca9915d3138426a8a12952b136c54a49d193a2287256fc2e7139d2b7650f8999062a245a520ca4113992af61a58b0c90db21b435b497d89aa13844be49d192ba050c4cc498f946a27440a1898e953f267c0898a0e9533282426d8a1e951328d44b182d3123929e64e78143131129de021899712b600a45084a49994a34740978bfa948329045584909955e272c01489849073135426f8a4887fb0ff441c8243048e2eaa41cc909175d0ff61fe812f1072090c1238c26907330ac1228cf887fb20e463c82451839086e10d83fc85973ccc1654a6b930e2aa45c288f694d3261c169893a92fb2a644be8a9c94af267c0a1896294ab255c1698910949f0b4c5614a418052261a4fec28d1309277601d80410849206656e84288d3707e442a455991ea1e0c4c2454f869e4a222a1c9cd11ee11044c344af85ba019212bd1451441093e42089b0843f169c9214033a1f600ca0c8c559095d048e2d88eb50e1103c612782570b5902262d891bd0e1100ce019808909564892044c08901e2473419940f18066022423285930a5212ac40c4089806603c4044869917210226019810901e212ac2268465011241b40bb81710322016c0a881570c96402c24d892901b2087c2a7812309ce1a6c8e543e191b62372044c03308ca1134255810901e20f0c8e6906d02ee016c0268151128a402c325861d043e0f8434d854325420224808855d0b16))))) (q (q (q (ReplayFast.packedGroup 6 0xd9a271c097049e16fc1b1c3430c6a191c22784e71c3a398c264818506c512fe4ae891708eb0a1c45943299686492a165d2c1242a22b2127c2cb012e093c560834f0b7e0bce362917e8577495415d84748597093c04b864121de0b2656085be849f287c1278097059212fc1a88883143a27f42d8861f0c6e1a343e487c70f161db416589b91382253c2249099133a152c347925485972a4c50e8e990b62187c34687c11c921f243c587c705e60b2c19492d30ed512fe164824f012e220c50e861f097e272c45c85b10d1a1f243c58fcb129e4b044ce44bf943a187c25f8a8513fa261454884490c620cdc14684db0f8912fe50e861f0b621a343e487c10ef21dbc72486010faa1814146811309b6229c92583372132260c27187f086530b2c541850314dd0b264cc824f0592025c32087b08593093c04b888314360b2419b8a990b622d4c34887c10ede392430087d50bf64452164cff5171e16fa127c24f143d098690a85f2849f266404b8f65152a093c1648a1d1f9644dc13042f392ee12fc4b942618636187c34687c11c92156418d861f0d1a1f0472487c90ef21e2c3e3832904c242e47db84d1021a0bcc14688a713063a7c2a584e3848648ba179d2af05e6229c96988f286530ca43c18977097f1fbc4c1432991ce1fbc47942c986363d9454a844f0c8224f419482c90a820cdc25f874d0f961a4426884e31ea6202c58e42c9927a190418d859f05923d4c3a68a1b09a21df2194c285051a1f9419444bfa07e0bcc3ee810d16020ca2164c59f0b361b4c3d3810d050a4abc461424f8bf2025c2898add049e0d441648a930e510b262fc8513143a025c56e824f06a227f431b861f21a61f1c16489b9121a253c4e08449124e3fc484c899c85932b742fc80970a262874127835113fa187c86987c10ede1f1c31b82c90226136c2c6892f120218c422484bf051a16222c6c7c11c921dbc3e3892705ee161c2c685fd097e426454142c995ba187c86987c70eda025c499897b05a6495484c8a8e849f2874164861f049e272c4fe88f515220cdc34d42c9939a24ec47b898714d21a9c482833917b61e0a127c61f0b62434c3e387c10e721db43b78e49049e26e448688b9129e18c449382d3124a48c4474855f133a11f491a81ad0591093e12786018faa136c08987bf0c02239c2c684be8fab23ac3c1897a8f7f07e43c18601022625ea289c0970c8217e428987b1a50616fa289c6410b7e456419b8a1b122e287c2d885130f8239244cc9007186223aa394ca73150d1a9e4e688f715522b0c4c345f980ae025c2fc8a1d15ba1b1483f8fa5149d1a4e2eb85d111e518de33c867f139917f63b686230aca249423a89768bf317e422784d108d117e648b893d1332287c4618a710f49174e2f3921a8b4f183c339457f88a23f3a282d257143100be1e5802e8883047c8818b02886737ac23e8ce0812f3c3c04b811f0b4d0d263c1895c859729ec54787ef14c50a9e17d86a0812f2884786809700ae139c5c2426191ba1e0c4b9424f85120a3448040979442025c19b824f139626e43f589cd0ba616c431b8ea90faa1f443bc86c90a26243413087091f6a0c3c43589c9054e3efc0d0820106ee2022130c4e309b626a47b289c0849f287c50d831b012e0cdc2e985b116c215fc39487d10bfa189c3a286c905e61c24086811309a2093c92985f905960d24499424f866e0c6c2d8857f0fa21d142e98b610e5217f417986c90e120434268918103ed025e127809714f22872127c097143a242404b8a1d0882273430f824f129e27341308adf0bea42e452c8692849f273402b824f0865110604b8a1d1482025c50e80570c3e0c6c28284410bea10ca1a4c8e502a9025e04b8a210d82220c12b8dd717022e0c198832f06923c243538f4f07aa17bc050817f20010d265b0805708660d242e985b10afe1ca43e885fd0e8a1b243d8824f95be17d412747b18f621efc086811309a2138c8c08a47214e07da1a4cbbb0bea0d22239c4730c4e271a353caa3246e29aa2fcc97b25ae222a282c6a712ee14144bd45f59eca1cc492883b3239111062e985b116c22104394443396c210cc4e58a3311e910ce45a8b6114b23aa43e886c91e6616c442987090bc222a426d89c91ee22702194c4d30f4d025e02b85290c86220c360844106522c3c2f485f50cde157c2b6856b095e025c2fc8433143517e65588eff1bae3c2415487a6886728842d88b610ba610cc31289c9228617e442f887704d240022fac883065e095c6eb43298d821104321852900ae29646eb8b8306620cbc15782df05ba14fc33780d5065215b40868a7488831b0432180570ce510ce2e98b610b621ca48698bbd0f921de42fa85f304d210bc95b432994b210cc19489cf155e2a944c485b10c4a0a3430081f911f10ca65b088b5088216dc19443eb8c86432a194c6250e51068e19481ff1f660fac2e590dd221a453423281a2949f266448b895d1432293c4614a93971e45fa539ca930a0629ca538c8c3067225724fecf57150a2ab44e58a910c3e0c6c26d89fd08924264553923b24b1294e30f8f85202d28f631d8a1a946727f482549c58652408a4d8c4d10e11206e050881a91532a5445485e109c626a245ac5d3202522a654a86909107287c18d8998903717bc42d9000863f13ac18f47cf8e9a1df63e587088cc3) (q (ReplayFast.packedGroup 6 0x1b0c008846885f7139c4df811f05f511ce0978d32858f015c27b82c68643047c27442f3948a12fc4d342c780ae027414e8057013a0b1c4f984a103be0a242738f651c3a27541e789f11726137c0088e0c858f077c04e805705120a7435c8fa685130a24163891285a7159496e8eb3102d0b1e02b84f7013a2444144c09d0512279c02b82d3051228141638a030642077c560832f12b20b8c35342c78512027402b89e7058e0b4e27889f8858f0a24502805709c2077c560893d132a22fc50085b10ad22562144c05709ee02744fa8321013a015c0ef82891eca0a7627789e8851327542de84ef13d22b04197899313e200442c5843b1bc62dbc23d8472850f09ac04441df813a223c02b40a3945a267c54488c90ada258a04ec05705e60274051419f90b20b2c48e40a392260d0c592409d85120bcc05180570bd61a0c0ef819f09a20a1c1a880a1013a426477789d90796172456287df21ba0a747108408850f0a2402b80a305e6077c0cf84d509a20a1c163860d0c8e1e5c31842c7a1de0cb41a190dd13b10a1e14480a305e6015c0ef819f09aa0b1c14390990d950b1e1a18a1083bf2564501863305a6188c0ef88bf06a242644ff8a010a2649520efc62312b20b4c0ef8995069e42644ff92311401077e16983130f060ce4561874708ea27fa0cfc28901460bcc17180570bd6067c25086d9058e426431b81df065a409c33d848105a615bc6d8467b8e62494433d83b31dd21c7a31bc289058e426402b80a30c6e0d0c17942c781460bcc0cf8057066e0d0c2409083058d1b6614480a305e6067c17180570d06172c0c6828722fe426436580a10ff607ec853881307aa0f5c8f782770902394c169914d1c4e1a6458f85711b911b2e1a1863789de18c631b88c0850f0a24179862300ae128431880a3066e0d44365834309020a1c16988e9058e1ecc0088735058a1b3e51681b311911b2e1448351066e0bcc0c685cb0146015c34d8481058e15be008856e890313bc4ad42c78c46128431882e3050e0b4c4748b6516c61ed43d984ef0f521cd424082c68d3718d42f5868307aa16b410081fd02e62d64589419f80ae0d0c0cf4693869e43bc307927c85e7015c17986930d36244a349c4d121721a4a34dc28900ae028c179891f1242128434d8647123618bc48e469b91fa43bc941890711260c6c3c18eed202d144e28987ba85e7028c17182f3065e072c34d8a0312b21a9e16986c51b691a6e17981cb065e028c14480570d361b141718db509de180234dcfb70d8a056c8bf42f38512028c1a782f281470a24320872f00ae43bc94180a31242241c48e88fd11260616270831b02cf1f3c3c140a3851217ac2a083370c8243bc397928300ae1b2c34d86a70c824a0c87785eb0a821cbc3418f651f6e059c40a911b01460ecc0c288328d9728144ca88bf09c21e9234dc2890c8243bc39785eb0a820cdc94180570d361a9e57484ef132e284c3d288c08d373d9432090ef0e5e0cbc2f585411f6e04645b98167102a446c1d98b7b212608d48bc87a68d27138426a89368d1f303434c8c088c4f409c2facb27120d14564268a0e8513145414485f5167e015a144cf65051117860e58907063624822b7c4ef141d0a2614480570bea2cfc28ac05709f217d2144c3430bea3edc08f80570d820a2427c891285130cbc08681cb09f2265450289d714020a2431385bd086e17847cd8de9117e0cdc389870502ed0de62b78378871b11e42428cde830b190c2f3925d1f6e0f540b3842d071a2c4c3d3820b030a14522faca0700ae2aec1a1868f00ae281c55d89a512460a2402b8a3f09c249cc7f487c11c923edc08692af0bea233a347c0570e562cf2329c4e109aa2a72163c601058e256a31bc601122a283c4ad8a11100a2832165c5650595181629285dd1675180648a85fd92b60b4c50845fb823e1f0c57f45f98bd2098a2dfc1b11191163e13588be836306c4465420383ea07e442b41bb840606ea2c6cc151bde04ec65d458997fa37ec09e8ca68adb0c4c56143898bce0e242b692608aef183423545598b662cea2a5c61f0ca514fe2578672843307d436782188a271e2c0c9c5d10aca152c0c981ad06fe15da281c6591d9112fe521802912d511de6ef847d19b50d8e7f98906859300a44ba424f834214fa04bc7d10d92214a02bc097049e015c560834f06c60b2487790990c1e49f423b81df9d4a250c0ef875688ef49f423b83271d0a46e418381f109a2043486e8a1b13f6286450489db0d264ae429284490792207a23bca1d1412245c4ae828708ed0b2604b82c900ad11de33e8a1b13f6257450c88c3122e1594224862305a90d8e04b824f00ae2b0435c8e290b7d015e4fd8999097e0d8c04b824f068619fc3978a1d0d06015c5048a1b12ba286422481130a4a17442b292cb11860d44941860d0c161b6448b850310ea163c4ed84eb1f9e11da281c5cb0ff6429c0fd832b07ae47bc271ce53229912fe4fd85bf06c612fc50e8a1b13d628642ea87ef0aca3d943c4858b13b61e8486444bf812e0d8c12780570d72190449e866f166a157c4cc86b9059a3fd419b895d11862864146873a86c727ec04b824f06c6191c02b84e30e5e42649418a1d066e191c2f28a1b133228244ae88c30892044c3ca81f90e921d1c3a584bf0d963fe44ed90dd09d64b141958a3d105a) (ReplayFast.packedGroup 6 0x9c40ad811b221a0c1418ec60f09b109c624a80410c45061e12e818e812b027404a80a31e950256051809d028a025493d8fa51cce4a242a7815f02c20cbc38f4095a0b6028c04e8471028a061c0ab815b02b209c46c08cd71b7a325c62287a3015a091c37f86e7012a475c20685491b8909c6138832f030e047c2b7418784e20cd4197905b227e013c051809d0e56343c6c08187109212fc307861b0e25061e5b3905b08e205140af816119ae311405682d91b8a0a248e68549030e3b2a16cc415206e1b9437e87a3192d09c689f804f0146027413885e1063a17ec16c815702b6056408d8117221a3eec188860f04ba142c1f042d984e2178418e81ff013a408c185844d02be183c24b906d0e5218da138c0a3013a11c40a28db51b1a075c395815702b605646708dd71946312c3d182d9015a084412387011e62359c3969113041a09c2395c09d0e5315b402184f309fa180471980c88e3f17846708c4b1b6a363410880c91ace105c5998de08e2741b47b68710801f4a74903800e8e0f0ee45be47059bf2147c6fa46d986f611aa365c51f0be317c470c467b997634dc0988dee890f19ec6d34045808a121a353cce5189e36e46b582111b210f861f0869793a636546ac82491881086618b82188cf7367c6208d9b039e3422327ccf31af2372c6d6821118b9188e86186228c6f18dc09a813b18d118de5dc8131179518c63ba8131026a2f02313c44d08d914265ea890f19a90f861f088db11d6142447c4623892e186c57345fd92fa23c22fac04309fa03222b7c601008613cc2b6ca1d15e2245a298c455092a125c32587ac87bb090c1ee45179ac6360c1228c468a27217451a450b8046116455c44d9892a01045724493a14e0a22244cc93091204dc0998bb889132f2c09e8c68890f07ec189823887fb0ff43004187883a1252051c0a30d86061c515809c88f7122424343fd81921424021436d9216154c4a24313a0023a3c12e42e18c9624c20dfc40b037d07064c989f30286255a0c3c09d0146061c05f86c302ee03ac5af418787fa028c04e86c10d86013c89f86810d321a543228b5f095626340ab810102be03b48a7825502ee0b841d88f3f06be03141b683eb03820f1c5b49293030e0c4a221caab12321ffa060c50b01810c4e313831287fb028c95a90dd07f90c4e1aa8312880f0edc28f8d1517ea04bc64f43fd81461b02174cdaf19ba361c1748c4887bb091c61943b79a2632740978bf2865b06342b64313831e2eca184c1fd08b10ba61088d64846312ac22686450926046c203421587aa38748ca8e3302ca072a109c44d0f2649d2105cb931745062e1d58046819329544f940a3813a49ec324818b232a17ac877815b02c2057c051820b0d72032482d913f20e211340db84970af24734836842904261a8c019891c84271a642328c51175a17d458f8a50841702740c5919502be072a051c09d031646540ad815f02c21924877927b01460c22064c5c9051220fa051d05b227e41c435c8ab70bd61924341844d036e125c2bc91cd20da20fc21480c90d4600cc05140c98d3211946288bad1206409c11880c9173631d410982e9054221dc2988c9a833f0ecc221418b8416067c0ad818b0c0e245c48884f11229082e0cf815f0611067e105809d213244fc82d927b038641c432486b70b3e16440c5844d1c3a08540ab815d15fa144c0cf86a308d241f4019889d061a06620cfc6490d6e1ae434c8c43033d085632486b70b36113456586b9227e41c48ad8b9d0b8611b48308699239e067e44988fd1236067c48f420b813a42643628191a29e3a344c6418b83160d3c0ad816102be0c2482d913f013a49ec83886b9156e1ab43248683028a11348ad8607092e2ed48e6906d072a14a4731820b0d321a5c19680330e0e08540c8905d2016145c1868a8919250c3641c84d8841724d486e83dd041646ec1d8870684171a541058215061a0c4c4cc899709e2264a186c47b17362a242c58d651892084466e4309813a072e5af86c48317027432486b70b4242640e582e307fa2b041db818b02ae0c2434c856f00660c322b7ca0f034727c42788a1a8317027484c913f20b615e493d90710c921adc2cd8683251a04248e68f45217629d48ad818b173a046c49485c31206068c1188ab3172628f21fec1cb013a192435b859b0b3e16842c8927b0d060edc838913f07fa1a641968e350ade055c0768513047245e487843fd813a49ec84c913f038641c417186490d6e167c2d085910c46055c0ae8e230a2608ec8138b9b08f617f451e83fd11dd188e32486b70b22436c2b7c6490d6e166c341844d22b6125c46f8109076a29d21dbc1cb253e0272186c44d153611ba0e5c09d0c921adc2d0909924f61ae455b913f0386072c25583b702ae0c347418e8d229d0ede24a8f49092e0edc44b41cb813a49ec83886490d6e167c2d08591065e072c5af815702ba388c289847b04760ff428a88bd09e22eba2b6c1ff0b96310c62885ac8ad3443c61d4513817e254c0bb84e9820205aa25fcc971a1e04bc5f7448180b623b206ac10101a911ee6428bdf025e340223ad07f05f724f4362404f809a013a163c12f19690a263898ef883bf139c153409d80ae0b1c04e81df13f213c44f341df88ea0b1c1448a030afa0bec35c81de88eb193c1638a010512113c273857d05f6))) (q (q (ReplayFast.packedGroup 6 0x1d145a3465b81a63c2a32bc3b30aad0cfe19f87a2807b00f47aa463781a608c4216cf8324bd108e2268568817b10b405e84228c5b0d3c01780570c922c2a311c5eb250a015a30ec15b2465186635c90108c2f1ae43eb4611a3ca2e1c716460b89de13e452646018c8a134a2b3c5230ace1e422ffc61b0565104e1008b16800f02bc209800684ef09dc56642878bae0a1a2e0c5b30b8221ea2f8c26b116111de187869e871b0e3423b45e383e20f622b1cc87047111ee32286730552158a107c20f13c9112e29281f908950036006847a81ab003406a45e1801a1a6a1f2c00d07c9017e006805e8b8f00344c045bb801a196a1f7c00d07dd16b600691068b4b003495d40f1801a03c20d5c00d0355168e00689288b370034913417f801a05fa2c9c00d183d163e00692428b1b0034950456f801a2d42047c00d011d15b6006919e8ad300345654563801a42d22a7c00d1cd914b600690a68a5700349244529801a3ab2293c00d1f7101be006806e84a300341284503801a458206cc00d01b11406006917689ab003488c44d3801a43c2069c00d01a512fe00690a888e7003483d443d801a42b2180c00d06010ffe00687a687fb003479f43d9801a16b21e3c00d0c390ea61a589431d4a3ecc8f543478c8a14fa199c31b13410cbe0d98d6a865327cc16588bc85b30c6c4cb4213a132465410942bb8bd6206215bc377034909567f981a10cd20ae211cc01b00420f640b9410f821e08a616c8824814b0ebc05241e7a21a08a2014c96d005226aa0e4d0351ef906ee0898328835b187c96e87c70eda19e42e8856505761fc20d4c8b723f1063618d899e82df003414791071f91030e2c78870812b1f0c580832e8127192443640638bd206ea016c1ad068d00ae307883a801b0724027800c801f018c804400d801a43ec12a400d801a00ac3a78619031a003a015c00d0b4a164c061823b0e9e1864007c1a9056e0f1c04a8170801b00340c6869900561d3c0f3802d06d6164c296913f23b6003a015c699031a4a3c0b4906d087900361e3860b0b36030c3a7800d20f20ff40b8400d878e00b4015860b0b36185c30c86af03ce00345ab8b05174e2b445b383a902de16ec058812f01f6140427e84f9165e024c5a780370daa3b8437286ff23161e8c57685ff1629030e1e3860b0b36149c294928f017e030c3a782390d5e0ccc21e800d146a28b48df8ba7154213cc2698563152d030e06183f9025613b20d4c6190a4e14b41ff81a884730f1c362400f878e186415a800e83cf079c11c43ff87fe0aca21ec3c70a4e14a42b883331e2e28d21eed05b0ae908e62d28593047200b41b5852707b9079e016836b0c16185c308852703ce0abc48143ff805a0dac2c9852d03ce476a1e3c255239a11cc12a86190a4e14b41ff866b21f6124c158843d18aa0f1a249c02f02e111ce24984730391124e8e6825488e710f412a802d06d6168c2c9840507fe3d1434c8171009a134c27643ff84aa182c30c85270a5205c401783ff0a0619c21ffc25521f612ac294852b0ef614b4336911706660ffa21ed06d04a90ffe5ca8a2c87fb234435b43e1855e08e2029c053009a11121eecb41243a21da1e3d13f03490d166088473196d075682f81d50379044653b84d513a1043e088810f132d0cfe80e87ec85a7187c169422b8b8e0afc115431d868a0cfc4a740e981d239ba163cc0f058e34c2182c20b028d0b8e658813b18110b660898828854f0ecc15342d19ade178c67442a787f210f2139c0330021096e56c86d884530f1c08d802281470f742b4409d8c5a40ac32b402f813a028c017809516be08a441b4231a29e2da44c6422981d61ff20efc5f11c1d032608b8231229d0256171802f814602747a580a3013a0324733840d012a00bc23881450452055c0ac91b104b615b42b783e103bd08a604e80c90146399c04a802f1cbe408418240c9814602747a580a3013a08a404a91b102b2055c0178471028a397c7d3843b0192325c66b8c4517de37143d1841500ce02bc9524229814600bc04a8e5f1f4e408406484be8283147c6e24095813a028c0178f4b012a4a2423881451cbe3e9c0a0840d0452055c0ac92bd0ade096e64b8bef19ae24ac6224229809e416c89f80a3013a4a24017830504e61c44075816a82830254051802f1f4e027494480c0812b00bc051901103be0274051802f1e96056c808818d054e025473383550ff6023c1824095805e028c72f9011013a113482d8f4b02be1a0421d80950c923e945e3849a812b00bc2e580a30d3e056c80882a702c2057c0c68681013a11c40a28355012a02fc114808f07fe096c0a040c98c0215b427880c884570b0c6b0409587fa12fa017c09d012a00bc0758e88805f025418e83350456027419780a30a9e0b4483890fb009e3d2c55e802f0b1a0b62017c49509da1134235802f0fe50c7604a809d092641c487d834b24ca44347ba811b0639124e2f084928beb3cc43f64493812a0314051809d20e243ec89f81771e763d343ab814b16ea36d46708ca31bd61cac0ac8c4b0ada20c42fa84931bd116362b683e180861ca4279811f0c010c16051809d0e5212fa16ccdcb192e04f45f74141800614dc1fe8d0f19ae0b64622413f8b1a0f840a0813f178504e6182867b027204fc63843e197f204f465143059a36328c0998dee84e3) (ReplayFast.packedGroup 6 0x15044a38337000a259c46681f902ce28a401781ad042a061450987f514622d1c96487490abe1c9c7f9925710fd06b6002802f02ce28a401580370c82251c4668967143e17ac0088a05035a278c5b584ef10fe284c2888ff31f6e28c42af810d259106b64b38a050c7e00bc3208947119a07e440085eb0a820cdc1e58ac506f212bc1f586751462157c9648679021a1fd47b184cb0a723efa0c2c3911f3d059e2d78523005600dc3208947000a23340fc85d712ce200450f85eb0a820cdc33f8683005e059c5098b470e921e2c3c08b3b23e60f144f184ef14622814161929910fe0a440d6906882cf001401780370c82251c4668967100217ac0158fb707fe043408e829115f21e5476187490a8628c2002c5eb006e150419b8641128e00ac2d88167000a18940c2889f03f2138442a8e9f166e256a0c2c6250b62251c32d828d030a2c847cd810d02263edc4604167806e38a43208947005625744618057042a0c6c54c8166800b16c42f580370a820cdc32089470056196c3418287079600141468185118a0c542e285e2800b17ac2d88541066e19044a38683113e257c0fc831b112a1f04724903f05ea0a140898005089e256a143c2e5113e175c14342e58b620a3417285870bae0c52172c28d0b62061446288bb062a00bc44a843703ea1f241728850862b2c84718889486130c6c8978894850f16c444f895f0f3a00bc2708895050e1f2443182e58ef2438c7f941ad8b9a0f641008308806f00dc17241798bd60d44722403780562a4c36283511f4a399c0bc8967113e259401b896082f31b1473380111f4a2a4c1a88179119a28ec5028a31036615942508d77258638620bcc6c51cce2a4c1a883370056196c270828d1f4a06b45178179118d06b60d68a030ec222fa0d6c5b1051a00447d281ad1196201c0d9891f03e60c5458f8571180a11f470c43159fe63efc2af92c31c4230142428d7083e7144c243402b8cb60c5401586c51f4a399c4d1894913420d8c4ce81ad132900ae18a8a9306a20cdc32d864113462524458802b10d207cc4cd836306ea264421b828686eb3c047d4855f0e4226721b1c65b09c2268a0f9c26b03e6196c4a489a30bd6189455a899d09c21a2a015c65b062a2a4c1a885eb0d0600ac4c883cb0b9a0f640fe83630bc24a6439f43638796196c45885d7134616c44a4899d06c6266c612862523e61e1c3c4877f0d921e8446b92dd0be60dac268842f08010d8e2f585cd0d060f2c1ec8201158a196c3f4802f06f23efc25781a106ea2be415a402b8cb60c5454983511162175c4d185b11292137421b802b133a0d8c2f9855f184a3fcc01743638f421e7c3c486c923e61d0c406899b0abe0d8a015c43709ba22c42eb85b10c8217ac288899b1f6a1f243bc85f30abe40342ab899509de265c7db811d023200ac1ff44a38c7a06cc85843158cb62662172c6c51cce015a136c65b1345090e18a8ac2835f048427789c281ff064c3c487a1014203fc91781f11dc503fe29285d10aca064c3c3878905ca1e841e28e94806f15942eb85b10c3e13843f892dd11a618bc01b8243035e1f1c13684a1094620743b687e301fe4952346c28d067207e42eb92cb0aca4b040d9810d21661e3407086cd106a05aa143c323050d196e1a78a928a7338841f988d48a6f125422687f31f29121e13e803088f712ac23d43b98aba3b3480682911f250c06193909f0b963ecc9198f3906010e0e7e0901f0c92034a1a6c65b091a3f7a124c4ab002105e62d8861f063603963cc868c80a317b438e834d00a102367b18031806205c2026d0a5206d00f6332919a80631a7c668913f028a00c46d58109007a310401d80b912722c6c0328da71b3e0eec2428d9b1c5e1d4c38180e4807b00f40188dab0d3e334489f804d090a367c02083b523461c2a026c08d007a00c46d58145009a0efc1dd83b5090d013634f8cd1007a34240188dab021244fc0a2804d00ca47340548da7082a40dc37286fd01cb1e8c646404d807a1a7c6688d09019e0514020804d1b3e105c0bc86ff01ca42346c041798dce1d548c5915f03720ee45f3403d991a0564620803d1b4e105429b815b1b2a00c46d581090d3e334489f814501ea032c3588d9f00820ed458d91a317ce462c37286f10dfa22346c091a7090100f60ad8d9502b231040188dab02121a7c668913f018e0efc5cb80651ab20974124817880631a7c668814508fa0e0c684815902b6310401e8107191a1e8c41886ff1b4e1b9c018853917cd00c66468d9519a244fc0a28067015614d401882411ab20754017403d870600f468443838d3e33440a2835b1b4e043482d838286b711f428f8b6c807b056c6ca815918821a7c668847d093a44fc64680cb1062369c063835b00ca2e5c01e8d5904ba09243ed4713805e0a6c19f40e58d3e334407b8145090a03921dccda718be366a1c1cd09191a04cc385828b1b590d6e646839b077e0ee41d98dab1b36367c07e835b082e11e41c1875b0dde037c36cc29b005d1a7e080817102ee055c05f870a80e7040403940d181a2055c7e0469b81b2491a29cc061051636b44d9810109a2334424e851b08fa3f4c02b883c858707cc135836684c3175c2b28261258105f6729817d1d2249820a7c5391eca4332018c14f058600c48b4467b878601940f791e68cf317740d987248ce3)) (q (ReplayFast.packedGroup 6 0x80c89583c51c3a0a72101c10d0226181c4f441e38b960cac7ff81b713ce15f414e41b783f647bc29683d709c505e635c802f036e455c19584d103c60d440fd89ef02f209dc8f741e3918e03844ce867f0bae07e44f780ff0672286451790dd0afa277c50684370b660f245a385670e920fa451141b7801e27ba070c04f005e2b041a79277064e0a3c3168fb3060e3a14070904d13de22f443781b712de13bc4b841b7859629742778a66824b015c41541059eca192434284ab07fe18dc5af40d38baa221a04dc0d70fce0492042d00d07863b340f1864b0bce497422681b7020a019404284250132026c5464085889a06dc082900d0c96179c92e83c31d9a078c0328439127242bc04283d307ae0f1c069803b00460a542ae416784fa2aac018402b866628ea007c5eb001e2b141e5816701fe1a0c020872f0b9228d41ec81f101c20c3c1a184eb0406267c43d8a1b141e2a7c7d6828d05ee10243a4836b06f63c9c51284ef0c422804927927b0c9200ac58f420381c201040e5c327005d038600790dd0081003e070800f04da003c1a181670bd6267c94281cb0c45003e070800f01fe080c1ea824d25061834267810d0686278c10c887e840719fc176800f02ce03fc3418267232a49ec19b89e1141e23242e082030792108c2268723077228b2133c1671436072e0e58a0e849b003c0b389e102ce03fc464882110f5090e1468783247e0bc2015c4d3089a0ee2007c26900560d440508b9f001e4ada015c02b00820d0c0b38a3d0a2a072e2778a00805700ac2f5824282cf059c2f581cb0056090e8ca8423005e2bec0eb41cb8082072c2f5824d04ce09d421483d707a618d4323824284eb093413385eb2236072c84c835104fa00440b3805702be06c413a89d7086e092e1258da284eb09f44ec8ccf08fa36a2133c1cb02c24262126c1670396031c22290590cad092e28d8da08397072c008824b20b60e5c0b0908522b1092e0b382888397059c0e5802b005e2bec020872f20b644fc1448fd1072e05848bf86990565090e017872f0d06389401d8699040b4a042ff41cb82ce17ac0e5915903af0a2484341cb82ce17ac0e580bd9c4202f20e5c60d002211aa0d8c0c309de14520b3c04103961cbc32486470022059c1e584eb08ce15fc1bd85cf0361059e07f804102ce072c3248647040a075c19c82430642188c12589ff09de2832125c2cb108a21c2121c86905962672102c24104fa191c2e4834f0d5600c423b8c1883af03fc02085eb02ce072c12085c90d060f2c1ec86472366192400881d70c4626643468a1883af090413e81d71b22146c2758d9283af0904061826b09420cbc43c41cb80824a0c39781cb036213ac86e82732589072e0e580410bd6059c2e4868307960f645628fad04d6456419b85d70b6a17ac13f85eb0082172434183cb07b207c407f834309d6437418f840904e64b14217836b0bee13343cf899b0ce2282a0e5c041250617ac13f81670b921a0c1e583d9158a03fc428886909d6437418782730f061d2479392c51f5a21dc910840882cf0104397887d00821cbc0e592830a26456419b85eb04fe059c2e4868307960f640f880ff0b6a28bc4d088cb06ce1d2418b87828397059c020872f0c8e28ba0b3c0410b72010439785eb158a172434183cb07b23eb42a280ff039600bc4d08167064e09f48d988cb0a2606cc6a941cb8bd62b1402085c90d060f2c1ec8fad00821cbc2a280ff02ce232c289824a82cf01042e483cb24f602847268e2109d6102207fc167250619044b285eb02ce0d44941864712c6072c33f862b03ae16d407f896083af1a0c2f5816724f60d4494186470c82258c02081d7039619fc31580a110ce03fc2d9882d10ca1f7c71085c283af02840fd852d0b963ffc13383d71ca600bc195914c8397258c0208167250619041a88683040a075c12181fb0a5a1a4c2e5894b0a5616cc0e54205840a2542121c861040b47b401741d792c616d40e58ac11291072e0b3896300824a0c323862b06a217ac0179277129a267433e80fe82cf01041a1896302ce17ac341889f12aa256c2d9895d09de25648ca8649250a134c226833712920a141dc81f90226258430287491c55059e01780410b9213ac2f5868307960f64562872f22ae3eb418f8409085e0dac1bd8166835b12b419590d4830b228c27788a482cf258c4b2889f0a66257a072c44d08ca125a070c6890081014e14884d28083001432d899f12c628dc146804111920ce40298a250c4a16dc0c680e480a7014c7d280050082232451b89630cb6267c2f580e10c3e28d42888fa91436221418440e1933e258c4648339051a28dc36285111f5206b2029c65b000a267c4b1804111920ce40fc828d146e28b40298e291cce28d4500861f02ce06142af8b1f1e0203840d6c88510f60c640724185851a19fc16a92c9089204347db8a0e82cf258c48e8a890485038651b88e513c2015c2de858280a700144b18a2d0c7a0104367865b133e232419c81f9051a28dc3628053140203840c6873681c310344b184850c7a177419c81f9051a128c2a687870f1a1d1436486cd0e7a1e54102824d1d420b1405681d704ea1ba48b140538bba072c4c680e106fe128a020d07f06a22e3a01dcaf9078d00de2e681fd07b100ae01d804113ba1f7c0294005805617ac01b86411c52) (ReplayFast.packedGroup 6 0x25041da84b7009a36d45e482c1007d019e8e68de91946001c6708067028a04240ac815b1896375c05786b11bc20ed4017829b0fda0cfc37686f308e21be425b882f009a36d2033d191239a37a40038ce11946032c07a8c4b250e02bc20a882b0a3a37bc0848e5b237e2fe47ec80c500ce462c37286e308ca1bc436e8ddb01be44e41d283e305360dc410b404d800e338465180f5004e00d40b9866d006237c405a83ad161100fe7408d66801741b42014007800e37ac0058de9194603f401f8c4b015e1054026814502ae00bc68d829b019a40dc37286f101bd00fe6518b770a0600fa026cca3020205b405f803f8f5e0ada005c25f036a346c6518707001604e201cc41f1bc1002e14587ae800f040412f8007001603b472e400b800e0efc57e80d11a36097c246848b08e20404077815d02be312c6eb82f91946312c0a280c7077e378401c8031015a002c1d18df1066600ba01ccde103d60b145c6803f03ca156c6da8df11ace3cc415e85468017009c6258069038e00e4048804d0dca002c36a80fb1b6a07bc0f581e11be2028c38d8d66800f034468d825f091637842388de9073e104417b814502ba312c0e780071bb61ddc25d84651bdd0bde5bb834c84bf097c68d82f70f5e328a17cc40d082e13fc6f042f7817e04040bb42b781a2346a14bc3a1074e37841af8dda850f0f0421c806483cb07940db428580420ada0c1c35f238e0fd48ce8553030610641ec404d882e0132141cb79050508de2268497093612a41ca4179943649ec461802f0c9205e44cc81f9889a149a0bcc1f90bae00bc0a2823702f20c3c18b88750fae455c30b80e109a2287420684eb0afa257410589db14120ce43ec83c9168e285c1f4874882f300bc324868306921d24269872724f6257419c81790d72185c7d2850510e905e64ae833905220a4c3248683143a3c1450c85e502f2106c43a82010b960cac256806f047908de50f81f9005e16c418d8237050a1d343e58af50d210a1618d8348846f192433384550ade0b0c08682851c6a0bdc26887ce83cf13dc4fc41cb85f207ec2e686f5046e020c0ce806480f3013c03c41af88ba008a0d3c32b0fae172c18083590a520a1a0c9c29703cd05be1b9832e829f427c0d341058d82059a053c16b0172029a027c1cb03ea1a040178fef20320d3c0b786c2806f00dc08289a2806f053c1b586b9009e06bc21b8193137a13ec27b8037104d064e027814f03260d9c4ca4193809e053c0d785b306a2251c84c862b133a17442b285f30f421e240c98380835f06bc4dd404f86ea192493d804e86eb49ec412899709ea053e0a7832980ae05c20a7d27b02e104164cc8375132a0dec0a2868906d60de436281050d120dac32483790d8a267c1bd81450bda1a0c71982490c022d7c06c8329085a16940a7914e86f30de41bdc375132a49ec412437989ea265a1bac689133213dc4c9804106cd0dae83f817086cf13ec412404f89ce013a111c22321350d8e040821883db3fcc0d08e2703da08d21acc5a10d5a3a121a3c515090d0c067d987d7069e0c02042c391010901e61ac89c4809f1a148fe91811ea6113c1e38079009d026e0918472809f013c04d403b809e00ea199c04f0cf50cbe02784128653013c2b14095809e025211cc04f0471079e02781e68647013c44442bb809e0aea190c04f068d0c7e027853e8633013c399425b809e096a18ac04f0a150c1e02785fa843f013c10f4303809e206a17dc04f17210be6027885a85eb013c1ed42a3809e0a8a178c04f10110b960278b3885ab013c1ef42cb809e468a162c04f14fd0b0e0278b1c853b013c58c4295809e1322143c04f060509fe027871484ef013c5894275809e2c42136c04f1619099e0278b00849f013c57d424d809e2be2121c04f0e2108fe027823e8433013c44d4203809e2bca0fac04f15dd078e02784588393013c57141b7809e2b820b9c04f0f35048e0278ada8237013c56c4117809e05ca011c04f00450196027806481c300dc17d804f01c200dc0208899005e06dc560834f1f6627d44f788bd12ae27a40fa886f09b61504191826b0112048c2d0858b0abe158493589ed022e046c58341b7806e01044fa8993117a255c2d8830913d5038601b80412132191c2f28337069e0d44070881113ea264c45e8957048621bc2d882c30e91038684c8351069e00dc020802f0d8a093c4f58c2901c106b61ff84ec81c327d44c988bd0612255a01bc04f005e1a0c35c80e12132191c2f28337069e0d440db800f0b960cac25681ad006d06de2f28647005e1a0c4c988bd12ae0a340fc85d704060be43a4817910de455c2e587f909d627a42c789d50876082c591855882f316d41614037806e47d40bc8aea806f013c1e58e75006e05e6761841281ff44fc82d857881c305e435c80e1005e1a0c0e489931332268400780ff22ae172c19581e311620d440db87fa83c7159496087890f4213ac2c089908393072407f89568393013c0bc85d10a4a1ae401781e303ea0cac0e2824d0432099c2af857103924b247b9810d02262c0450842678d7219fc2e88ff3144e24fc2d792c90896044c1e28e1d1421093619585bf1fe606840e482b8843315940d992cb1e0a04c489f905b0af231fa0fac00f065221ba0f1c28d005e1a0c1a885ed24f604940f1800f10de279c2da831703ea)))) (q (q (q (ReplayFast.packedGroup 6 0x4c62d58209040e0b92095c0bf0b35049e198800680bf017c3b440f3826e04cc5e140c3a1ba0df205bc38d018501e626b850d0276001a036c0b720da05040b8834b00da0d3c03c81ff00da0c2c05b80f30c3643d2079c1ff00da0c2c05b8ed9011e1f82036c0b7017e04ac0a080b7017e056c0b68109257a07fc3db80f31f9201b4093825b026105067dd861b016e408c95e906d21e904fe0a08dc681df07a411f40b7816e0c1c0b840b781de02dc360813f03fe1bd405b84ec82633f640a740ef988608bc94b8fba80ff01fc53284ef14b501fe27b84f114f9002e0b8802f08da113c313829b01de1bdc23791cd001608348368f450806037405c815518ba32ec00a8c1500fe055c36f8cf30de21fb2005c13100160552098c0570016408406e801513ae056c359860a809b013467e410f8d76001a085c33d051a18e430840fd8b9a3eac07e820105f503f62e68fab0476020417d40f58722021424a408d84fa0232077c0090925032e05a81708013032c004869d0b2e164435083271ede03bc1ab918302be075c5af81f681df012c065c0090d3a165c2c886a1064e3dbc8ab80cb06ae056c8c1902103ae057c0fb8015061a00cc29b40cb80121a742cb85911ede455c3578fa51d821834263832902e244fc7e8875702c2057c0a2907f038627643274009a2ae00242b98e88801303bc35083271ede455c01880cb031e28f46fd84df0011032e34e85990b22098c07a8171227e416c03980ed00ae032c53a40f582e2455c34e8f6f01de1a84193913f0eae0a242cb8f5313b237ec709818f108e082a077c69d0b221ad2076c15902e1030e0618a0081c3051407040e788ee2042071c0390439037e0ee817c819f1a0c1c140cb82123f4a05dc2151ccd02de343832c816b05e402b40af8d26196a055c03903b5019625984b500c9026e44082d480d70734709406984560b42023c509008d019e5fe813b194d00e601c8069097e019c5bf8b2b029a1a14343822880d301cc01c80b700d600bc033806922ba455c7d991852402026c050906d211a18a432e860f128e13640fb409b80ce00e48ae8069005e3ecc8ab80b72262026c84686290c1e45640c7409b80ce00e48ae8069028a46142e68d1d16fe339c0d58df320da0d6c6fb4075849a134a034c03922ba019c8118069097e1a140878b2a80d300e48ae8067204601a404d80750d06063c5bf409b807201a4898915d00ce408c2f5818f1a3a374c0988ca480eb461489883cb22ba00bc05b908d044101a603a8039230a48048ae802f22ae019c81180b700d21a0c5958b7f16e205dc177927302960b9a034d15d230a17340178069016e026c0178293012342341594075807245748c285cd0bda2b2409c40699f56094c8fc40678072058473284be809318243098496808f35b42848ce7058236ea01cc047017201cc01c804902e2058452482bf211a1222026cbdd025e31f2024cc63025e2f1201cc17100e602e402380391e8a0b1c5948c63019e051401780e305361c043a08049092a015c28f8177211a416c1ae84891cde2f9480a80a10dad012603980b9008e00e47a282c71652318c067814501c61c043a0802f0536423482d835b09120d74737841f0dae2f9201cc073008e02e40978f45058e00e45e24047817231b4023816d02ba330401a8f45058d011e636810102123304163803982e200d60a2802f053611f419f40278d323f4a003c027006a312c0568d8d01562fe40578de9009200fc6f5800719c2328c06580f508664a1c44887030ebe00e46f78169044e4b7c798833e8073146c2524035804e012401f8deb000e33846518b77006a15b425f91851a36051421981331bde0fe46f4851f02f500d6651817102b20242013c03f1bd6011c013851f1bd1009e0138c4b008e00fc6f5800719c2328c06580f5006a00e46f08433250e146c4488def0dfe1c0c06382a70ebe0cfc5fc804d094e0a6c1f682d7005e39546da4039804e312c01f8deb000e338465183a10ea100d60138c4b007e37ac0038ce11946103401a80391bc211fc94389ae807310340138c4b008e00fc6f5800719c2328c06583b308664a1c28d88911bde1bfc373918b05162fe201ac047007e37ac24f804c804f011c01f8deb0a3e37a4013839b074200e44db4027807e37ac023851f1bd2019c03a851b1bde001c21980b5081a107c2108de1092a009c1c281b90a8a376c1f980bc804f00fc00384331bd6338465180cb01ea009c01a875b0eb21d4c37787650e06037c253889100d236d416b86c6816b328c790860301231ebc68d4067807e37ac003843319c2328c065814511221bec37786d923e1011e01f8007086600fc6f5800719c2328c06580f5009a019c02381c7094a1d9c37780df0536418a034c00700d23382023c04d007e37ac0038ce1194603d40138035008d01a6943814902a602e468d80bb1bad019e026803f1bd6001c6708ca301ea009c01a80471b6a00fc6f5800719c2328c07a84a50eca1d9c37c86ef0f7a0b3c8f8404d807e37ac0038ce11946032c07a83ab074e0ebc1d082971bd2376c6f88de1063236d402680e70df61bbc2fa916b07ee0fcc09f404d800e33845bb82c10306359a01fcca300ce346c01f810b0f5d00fe0178109000e33840338d1b029247346f48ca305361fb419f86ed0de611c424286f91bc2) (ReplayFast.packedGroup 6 0x7c3ab8073004e01dc5af810680ef01cc04c8171003e01f4025800f24f64a24061801b0aaa029a013c06b227e007c3ab817100fa009c00792b70885009e0398099092601dc05c908d1e8a40c415980d101723d14013809880ef0264068807d02e201cc0b585550b0a026489f801f0eae1a04061804b0c8a036409680770e2e110a061c07301321b0c3249099046d027e5af809880e70264035913f20b605c4249868100e6027c06180d1a51201c2061c0c3227e416c0808243013205c4035868100e6124c04f8157003e1d5c03e86c3019649ec06880e7025f04bc2788514825f10ac20a86e081a305c404c80c30d8649ec89f90990386032c82d8101048601ac34080730926027c0ab913f003e1d5c0b8807d17c22e64068851481870264322913f00d61a04039905b02e2124c04f8a2b0322263422684ab1e8e13ac1c78e7b04620fac2808ea68133030c025809881ab34a4657812f180d01be05f806e8187035406186c302e2015c03e807f01c213c40f340c381aa05c402b913f003e1d5c03e809920fe01fc061803081ab05c402b801f001e0352035c01f20b605c41448549001e3e3c063908d0512172489f905b15fa47342a48493003e1a040b4817901ea40c491584950ee201ac2ba82b508ae471c34c853b07de1afa0bcc171003e416c2a4800f013105b64bc84ef12fd05a60638171003e416c2a4800f239a124c19080d500ad059e0c3848281ab01f45a640d189e204ea061c01f00fa14542788c1a818317c4434408b89e221ba037c01f0d02022c72b85c900dd014e127821a809f0c9c027401f803e014c04cc07d0a0e024e5a68056811f3ecc017407585be4b7c1219002803f007c35c8f69003e1ae432086170c3200bc1a986b2803f014c03e801f00ae032c283401f80a6420c04c817100ea416c89f801f230a4af42748242803f01d40b8808f0656416c04c80930b964b64144909903da007c06086db08d60acc22892df0431030682d807500fa0cac029868106fa45cc1af801b0aaa0fc43e690e7014e183c06a401f803e030c0094099811e0cac1028075011e0cac89f8fd111f605c40ad905b08d60ec41be801b20a64b64144857b1f2e101c58f863081270264047c05300fa034448a816709de244a03ac1690925014e24981710d02172c02980c107b207f410081e31ffe023c0b687d7065601f436186491f8e15a42c780750526106c0af80ff012640c418a8ff306be200c83681d3163e082c31883b681830304029816d0fae0cac36185eb07e21ab48388c43239e44c40ce816b0202416c12140c1811e014c0b687d7065601f434086c307e2192434d90711885023e0b6809880e301f4060405382da014c32492d880a716ac19585cb00a601c41e88c51047a0684226905b21f645cc23540538b961a0419580530b5601d40f18361079a0f1c8a68b7d033a1b6c04781b718a1023e047915682db1f5c8ab81790cd205b20bcc179034205a4421417986560ae20b6cff309d6210a0b4c4eb22ad01f61a1816900fa1a94447817100ae05a603e86a509ce3e9c51586c282cf034448b407d82e201f405a807d1441058e125851f0a3a36a20a9c2a90b4d01f67b28171005e0d0c0a9820b0876113c7d386070ff215f470e814924120b0c324807d09ee275a03ec4df0d1e13dc03e887082bb27c427b8a0082a705c4017834313ee279421884df089e139c3fc820f255210ec604414f89820b0a093c5ad0565041e361803081cf264c45e833912ad02be057800e81a30a6c24940bb803a005c06c81168133069c96c40919022049a035cafd239a40c4048402980aa00bc82d913f013e039c02a802f20b644fc04f809900521b0c362832b001d00a61e583d5084a0e4402a802f20b644fc04f8099107e399c035802901760342035c3250fae17f4276806a8053090407f83cb07aa167c2d5913f20b605143ab90210e1e00c47528e5313b20cc4753842700521a3c7078e1518b2009467740298d96147c51a898f06de00a2073c83f01ea00bc76d84290bd61b0c05d8e3301a305ac83886c300620d548799233020a13cc28a40bba0e200c407f913f028a056c94081c3000601a434b86cb1155026604c80ba813f10941c5848f01d6135424881570076090c127809e8133026401740bb907e034405d8e370d460554035c6c500d5034689f802f084a0e2c1c3883f079647a479e842920e21b0c2d0800704e2039c11d82430102041c15140bba27e10941c8883f028a4a040688e3324a20c1c05d815b257a41c40e1818f0d86120a068c4ed0fa611347e2409980aa2d7c0758177017202fc04c838b16be1804068824f049a027e21485a1013d053608e803a806f00dc458414b8522065c8fd40a38146145a0a4c0e113e104ee07088e082670abc7ed818881ef16842c883e1047502c615483c6814b09f40b380310a2a13cc51e404f82e200bc052804f2032056c96340a5a372056c5ad404f82e202940ad804e814b05c4017828f227e1a04742910d1f66080c052813b034a16b415840a582e200bc742828f1f6616ac88681930406149c89f86950d02213c1bb91db026616ec2a880fe804b076401280b1014a14d2074c2bf01ee03a20a0c8cf1d9e231c44f86391d52177c45e88c309f213cc45f8163118100f601e83c68123031c048413b834a47ea099c28506d1)) (q (ReplayFast.packedGroup 6 0x502044c8cf00a305c40578ac100a202244618089118223bc044c08f01122b040b84089803e02241208a3d04d621cc0b880af0115027e0ca801e811302ec0b8801f015e2b041a780b5005e0294270809f0a4e022418782031d0902262eb8089086a27a427789e6817705c405a8ac1015e0344278804e814b0a3c211409d8d0a02ea048c453019901d60a28712803f05c403a801f0346024203ac091097201d2048c1710122283c04e8a01023e3edc5608a390a1e27c2048c171014a027402b80dd133e02442708963021628e206ec09d00ae007c0ae40a5831a024204eca0f12c6027405286490122037c51a813d0c6639c49568fa501ba13440178029208203940c6849d1f7e2c7c52940df814a267c06f80cf819e2d7a06fc091014a3d944f085bd143649ec18488c881bb19249448e7102ca4aaa052c09100fa28e404e899f14ae2d5451a891d08f60634003409d85da048203fced90565018e19786f4807b47340b88299007a420a01fc1311d0900f602b807f007a275c03184f913c900f6031807f0cca05f401f8f3702e60274332803d211a41b40178029017201140c780670b12001c15481a6813b01fc332817d007e00f404e906d227e087c08f85a300ee118406e409d832611442938ab680ff027403f80630cca05f401f803d1e6e05cc1f3913f211a41b435e80b9156e3de40c788ff08be149a04ec0631eca05f401f8b4502e600f404e407f9eca01fa04ed08d20da1af405c92611cfa1ee40148ea3014901fe03180758ffe28e2031c17d00c600f47fa406385b63f4201fc66d068100f601e8063250219ac332803f095642348ba83ff00fd018e03a806301be0674806406380ea00f456381090cd6199433683890ba600fc0b98ad720da12043c780c722ea0ffc01885e71c4a167421483e507ae146408d8063088501d601e8ac700ea19ac332803f0956423402e80c722ea10942ce8f6080eb00f419b82cd093a01d4352800901be00cc51a8a2d0bb2027430f809081bf2b1c13282db04fd01d601e817d007e01d451c8033210501d6733801f1fa900f60be908d156e0c3c02d817102b601d4343828f03ea00f203ac171039a02fc06280c7156e0c3c5638073046a310c62881a1085241ac55b830f018a02fc03982350556310c02d805d158e40b41aa866500ea4b8c2ca80df0a020d940068392839b02fc062830f169201cc8168c431ecd072e09e8030838f089415a41b989c20c6c08541b78b4e0f0c5df41b5826e149c03541b382b6099c1ff41b18b9a3eac1b1802280c3018402c84b1064106be33982df03f60c7c13c8083039606b615786d081270b4c4ce407b80f6110404941a5834a132a0d5c13d000d06a61498291049a0d7c16a419d83de3f420cac1b10c75027e3248329011e027c32081711582014409e84ef068d03ee09e81f2811f05c41a7808e813f027c32489fa813f027c32486411406191c4ff89590c56014445f8a0101b715942d892c104c206cc3c587f10f7614842a5409f8c92027a066c29301b502b633a80250cdd021e30e8fb280ff07dc008807f15221984542404b827200542079021017e4614018820d045a08cc04380010036002c0ce8ba51a6e32ec62e8d4f0b36033405681d1009606a40848c030776090c2979151032a372c38680fb226906a665d8e17054a0eac1d08e13087e382a0cec015017e021c00c801705ea0552025c29b05422adc6e5404180822e9200ac04b002904ee112831281d728ac67980eb02be37ea075c0eb005e0cdc9448a1d00e2257412b8a1b0c3e262c96e92cd143103ae0758e170a3e3be4709412fa1ea01da087c685035e00ea00ec019003a06a2012c02502e102de2a0815b022d009601285ab0b4201f42a0815b0da5009655b82dd05be197c012829521420ffa051c0d1025a04bc2ed809e804b3bec334865f156e043c18382dd029e06740a286850cd6113c2d68501099e0a44846905b023a05640ab815b09b21c5c05f81bd046a01cc0518025031e007c84c813b073202dc567402599b2311c5f88dd11baa00946c1419d818a01f40ce8280821f1a1422780b08013002408741a7801206b2082c0090209069600487e0800b0024002405180120142015c009005502560048094833b002423a419b8012194a08ac00902290646004865c83170024314418980120e720c3c009185105560048154830700245c4417d801226d20bdc009171d05e6004927282d300247b1414980123d5a09ec0090d8904de0048330825f00244b3412d80122332083c00914bd03e60048a3081e700244d140d1801227d2061c0091515027e0048a048133002451f4091801228da046c009149501f600486c080ef0024276407380122042038c009143d01be8fe844f05e212f40cd8a6c80d7002419a405381f2062a027c0091425012e0798c71027a2f42020cb31026e2b4a014c0090121009e00489950636281200fc0090081003e00486c101190026249804f004e00a400486ad00de05c404c927b003e003c065816102b601ac89f875700fa04bc0a4400989260024014804b013205c4013815f003e003c7d284eb24f644fc0e1928102c2056c0358757060900a6013835500e605c40138161013201ac029807100522742029c171004e124c0b0809900d61a0403880531db501ce0b8802702be027a013c099227e) (ReplayFast.packedGroup 6 0x1a9403e80110c8a00cc7a5866f02a60abc51580bb019211347a38601005243d41de85a9035e41c4368401b80360074010801100662d7c0b2821280430074067801a803b004400d801d00422b5441182ff0c01008600e8011003601f404c85b100661914187802f08f601847a5866f142a157c26d87090f921de4510912313ee07e419b8137031e0c0c0509095070d0076008801b00fa0264322830f02e200bc23d8a1509b61c243e0876f1c9206ec0fc89a48037006c04c801b02e21904028801104e6043400280b5127a034409681830e9213c43c58779009e028c05680f90abe15ac0c391228037006c00e801104e616c418788d90f921de4010833702e2190402885b1061e23643e08e490f921de40868005127a00dc4ab8fe1132500de2d8912309e2157c056899712b60c24460402180a2004409b827302e23fd402884930c821a0c07086b72246034c2af82690cea02b434d80f6803b006c2d88011061e23643e08e49021a25a450384ef142a0074010811f02e100862d8830f11b21f0450384ef142a1a144b48e49026e26941848fe10f0a233c41181f1111e0f542f7817f16950076086830f066e0bf47f089a48037004402b8125003600745108057021a004402882730252257418789991fc21d343e589b117090076510805102520c740388036803704dc0288a20802305c4008802f0042011c017801d0042006c82d913f00b205dc744824301720304628811680b300bc16f80e2804300bc00d801102b6047c039802102120b7c15982b90b4e497c0d0807d21321d72010c02f0022006c08f8073003a44fc82d811d004213140ad81591d12090c6218045016e063c03e8066804347f414a82f1032e01ca00dc01b02e200840ad8157005e00445af805700b23ecc013805d02aa4af414482e309de10dc16c808c80bb055c5af802700ae416c0ad805d00fa05ec34186410d6e152434d907c803705c4010815b02ae00bc008807716be015c02c8fb3004e017403e86830c82251c838801a80bb3fd427c817880b3015c0398051169900860b8802f00220084023c00f1fde01ca010c171005e016403b913f20b6007401082b305be423496f8243018e02e437a80c10b52046c09385c700f1008600e913f20b601dc149812300420b2c8e687b88043007403b8293024618542e680210db60fcc0d48373008e46bc0d8825907f501660b8802f00ba3fbc515801100e6416c09c825500b23b64234846f05661144229837d25be06c202ec171005e003c0b0815f003a024489f8063017e031402e80c101360552031c065211a01fa02ec139004b416c03e80e1000a1524055402180ee04bc040811a802301bc02e809700a2124c3208683002201dc0b88249016a00144a3905b20e2152400d8407017e04bc84685fe803703642aa869b00c50046037805d012e1904008801b0926053c04e817101be251c0d290710361004604b80110c8201bc0288493029e017400e810f022e321c0a28005128e008415c905f20b641c407681570a920ba2010c097004a05d200ec021003901be02e8097092619040b880a5052a006403740a5812e05c44a380050926416c8388549014a02bc84d86f4815f41b407e405d81e6025c24980e9015e009415c82b303020172057c097092603a43208171016a00144a380e104fa02bc04b40f3812e124c32080f302e203a405a8005128e038413e80af815e13c442640f3812e124c32084e5034e186c12480ad08d61c6415c802501d3003c7fa40e7a51e062a072c01f00621aa41f381df08fa03a2065c0cb13a1038e0b88323005d037e34284c30299037612e84350d2e279c27c88e281b726b4083896f0372298206bc26f10e902f60a983c680233d94217820b0bd6446c1ea85eb003e0014028844f1f6e1dcc06b84231cc6004405e8012819b2d7409a850c80d701ac14185f90205022e0458ceb08fa382202ec61b052609d202dc1c721cd0166008807c809b011c09181970a31011e202816f07b100b603e8655183600c2011c04700b2461c01680c7017e02e406280a900b6017426284c302e2051402b8119023a04dc0c88023008a0c44066909905760e641b48465009a039c27b89d708620a7a026c04d0a3e1a9a066c18f00fa2ea2026cce31ad231346c782111b6d011e016817103220a52016c0bf0172031402d807702aa00b409481570b0a015c09b80450622011c0cc8184805b02fc05c80c500b62f94524848901c6091c09b8191005a0c4402640a582aa0292036c06d0925030662891ac80db0c94043806d20863f22036c32500d902ee03b84c30d0a0f1a04bc07d000d023e1fc807680e30cec4ae400f82e201c404b800f011e09f403e8105006218ec05d808904d6218c31c80c109f221c2060c28f0d0e262c300887901b603ea05dc27d018200c2047c171069601c4047400f812e05c4007834b01e5003e038800e812f01c4176808f80fa00a2038c17106a209f4002808f012e05a403880af80a2092403981371b12147c82d85491b0d025e0b8808f012e01440398029016a138438487c90ef216c41a880e109e2213406940a580ee10ec2c58de4812f19040d9408f80a204f4014408b88f233c201bc0371162153c4c8408980a2233c044805709f222fa044c08900a2233c13688c109e6230a044c051003e0cdc044812d012e))) (q (q (ReplayFast.packedGroup 6 0x2e001800122fa05c4017800f00ee0fcc0098057001205640ad80c700da0a3c0088131007e4a0489f920f001601ac12e4011818e067c1d4800a801f000c361800122fa05c402b8011001200340ac8157028a003a008c19b09f20452007ccf31c2e07dc23e840d125900368be8157005e46c48e88087022233cc70b803519750026000817100061b0c00680cb00120444007808f1a6e00448be884b002e006470b401188e2473465d807501d5003e00080030d86003c14491cd002a0fcc7a3400f80060004006800902220524065884b0512000c361917d002e003c2508e1707e60042007c003002e003c0a1816c8033044c250800f1501004600180170d860d14008844708d5005e50184f909310046250800f01862a040b685b1112a187c0898633051a1f1c59687aa801f13cc164400980020f3c36940018006000400680cb00aa05c401786c300524a0400490711d12040402d829304ce003c14881230b9a0944078816a801f01dc0254009a0b6000400680030d8600a40b8802f001e05840af835503f60044841906d0066024400482350296430406080cd05c209ea008c171001e0584000800d06aa000c361802903f6005c0af905b0196004402140178006000400680cb00aa05c4361883f084a47a492885ef0e1e0db40958077101d004637584f909fa14c406d400f8006000400680cb02e2003c0c792b7038213f4021400fa27e000400680030d8600a40658171005e0f9c6fa8705201603fc21b84352106239404282f2801b05c401780030d8601b4931800f20e20a7448c8030800305c4017800302b20044343806d051e000484190fb043600340198d0d00590006001801100da46c4361817102b200040ad8157005e0a6c0a28017143a1fdc02b8471131603fc940913f0ca21d5c059803101ca1aa406b81df00a6371200bc1710022047c001806d02b2056c0ab802f053605143619281227e04fc3ab80e501fe002c2f48ea28023005c82d8010802f05c40ac815b02ae00bc0a280030d86420c01e90fb006600a489f906d1e8a01140a580a9031e06f45d440118006032c0b8815902ae1b0c00b80110caa12540458046802f000c065817102ae00bc004817909f2009c81890e6802305c40ab80110006005c778904f06be11aa00bc0cb00aa055c2aa8395072640c487b401180064a0406580110006032c0b8815902b6055c017829b0d86005c83881371db604ec12782b4802f04fc0a292b701ca0db434b8069115d00460b88159107e01540ad8157005e0a6c0a280030d86494488d90710b42179c008845b07160d7c3268cf7016215c4072813e802341c40b8811d02b6055c017829b028a000c3618277049a04cc09f80ff01c9002e02886c300da0d1c2798104800705c400b80570016000c03e8011251e423401e80c7068a147c3b14011800605c40178011001601f400c845f2349006630d8019176e469400a80ef056900669478014802f1134008c01702e200bc00c8645078e16a4293800b0022006c0d3807d20b606d40738f4b02e606b200dc01702e200bc00c8645078e149c0058003002201f407380408033006400b800b000601f400d90fb1e8a4734175801502a210f200dc011001601f400c801702e200bc001801d055e0b7c96f801502ee006c06382eb0cc6171c0d385a90da1007600b8171005e0ad433b86730cb2190c00d81a107b9006e0b8802f001e000c008807b026d006600b8171005e000c00880bf251e0ad4116800f1f5a062200bc171005e004430786150016000c03e80bd002e41b400a401782e200bc008800b00fa185430780bd02e200bc00882a9001601f40db828f026e0ab43078003227e41b40e491cd0a321d8c3dc80771f6e162a005c00300220144139801b0016039c30d8095025d002e00d817120b600142a48051002204dc1398641005e000c0058019002e007430d81a70b9a048c010401d80a204dc3208683078e163404a80771142251c838400b8c821a0c017801d08a2002c11c8076803b04dc3208683005e093401d81a70b9a0074010c4630809007609b85cd0b3e114c08d804d25be064200dc17120b600142a4913f00a2004409b82730c821a0c017800300361734111801d07b20f341e8824d0076039c010851925be0ad2010c1970235007632085ed20fa020c1218081063e040435680a6803705c482d80050a9244fc05a801104e6000c00d859f0bda17940d290710386058c0aa858b0072315c6b98245145641da00dc0110d0601440b8813700361904357905b000a152405a82730006038401284350a36035200dc2330255002e1e381a908d5000e0b8801b0d4a01f400e80030042015c0058461169a1e5c44740218006007402b801b0d4a2e145a6400380424734010801d0022000c08f84e502b600f40118f44800700842598465096a007455f8057005e051400d86a500fa01dc0ad80ed227e43ec121803d1e8a06fc20581d5158a03740014021803a006c352807d0042190c2bb8e21006e013c076842503ed013e02b811f02ae03b40458655008f109406d403787e60a22010c01b0d4a01f4017801102a60074337867301760ffc32c82df00420a1c0fb4021803a00bc00d86a500fa19cc00882af02a619bc32c83ff0176015c02a83fd02b603b482d928f0392074c01886d1037e027a00ec02f0036) (ReplayFast.packedGroup 3 0x4a0482d913f000a056c0b0815f06a2001c2a48fa520e207142bc81cb028e033483686ca801300040288003001204f401580068013000c0d580010016000c00080510196002406884f700020144001813d2512009a004c00100a20c6c4c9800121320022005c00502e10026001800100a2032c270831b01250006004800b00023d94144400982e200240ac815b02ae0004063802f00061b0c83782892502416c8e681770a9240c424a804901ea0f2c87382b5083a040c02f859304ba1a5c0448028801705c4004815902b6055c000802f028a000c361917d001a003c03b83f3001616140149281227e1b6c02d831102cd)) (q (ReplayFast.packedGroup 1 0xc00080510196001c1398051092605c409e905b227e04dc002907f1f4a1524838857903963fcc365853c800f000c00080510196124c0048171027a) (ReplayFast.packedGroup 0 0x3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26793 : (runProg 6 (evenMask 217) (s26793,get4 s26793 0) p26793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h47 h64 h74 h78 h80 h91 h96 h106 h111 h112 h120 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26793 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4464 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1059 117),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1971,(R Z6862 u64 64),Z1971,Z1971⟩,⟨(R u57 Z2922 57),(R Z7811 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z264,(R (R Z5126 u32 32) u96 96),Z264,Z264⟩,⟨(R (R Z1233 u96 96) u120 120),Z5795,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u47 Z2202 47),(R (R Z7106 u64 64) u74 74),(R u47 Z2202 47),(R u47 Z2202 47)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R (R Z5320 u91 91) u112 112),(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨Z1485,(R Z6150 u74 74),Z1485,Z1485⟩,⟨(R u47 Z2411 47),Z7333,(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3428⟩,⟨⟨(R u65 Z845 65),(R (R Z5488 u91 91) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R Z6598 u64 64),Z1782,Z1782⟩,⟨(R u53 Z2725 53),(R Z7642 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4926,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1108,Z1108⟩,⟨Z2013,(R Z6897 u74 74),Z2013,Z2013⟩,(R u57 Z2948 57)⟩,⟨⟨Z327,(R Z5211 u91 91),Z327,Z327⟩,⟨Z1302,(R (R Z5839 u112 112) u120 120),Z1302,Z1302⟩,⟨Z2248,(R Z7135 u74 74),Z2248,Z2248⟩,(R Z3207 u122 122)⟩,⟨⟨Z644,(R (R Z5350 u32 32) u96 96),Z644,Z644⟩,⟨(R u14 Z1519 14),Z6266,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2465,Z7371,Z2465,Z2465⟩,Z3536⟩,⟨⟨Z908,(R (R Z5518 u32 32) u96 96),Z908,Z908⟩,⟨(R u4 Z1827 4),(R Z6688 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),Z7673,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5028,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,Z5657,Z1129,Z1129⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6981 u64 64),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z372 68),(R (R Z5239 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1349,Z5867,Z1349,Z1349⟩,⟨Z2326,Z7184,Z2326,Z2326⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u14 Z672 14),Z5405,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1568,(R Z6398 u64 64),Z1568,Z1568⟩,⟨(R Z2610 u122 122),(R Z7511 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3586⟩,⟨⟨(R Z967 u91 91),(R Z5559 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1863 68),(R Z6746 u74 74),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2763 53),Z7712,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5088 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1178,Z5724,Z1178,Z1178⟩,⟨(R u106 Z2164 106),(R Z7047 u74 74),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3086⟩,⟨⟨Z493,(R Z5264 u120 120),Z493,Z493⟩,⟨(R (R Z1441 u91 91) u96 96),Z6066,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u14 Z2364 14),(R Z7256 u64 64),(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3382⟩,⟨⟨(R u80 Z739 80),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨(R u65 Z1692 65),Z6512,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,(R Z7587 u64 64),Z2667,Z2667⟩,Z3675⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1935,Z6820,Z1935,Z1935⟩,⟨(R u53 Z2821 53),(R Z7753 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4468 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1069 117),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,Z6870,Z1975,Z1975⟩,⟨(R u121 Z2935 121),(R Z7826 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z279 u78 78),(R Z5141 u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1242 57),(R Z5801 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2223,(R Z7112 u74 74),Z2223,Z2223⟩,Z3158⟩,⟨⟨(R u80 (R u68 Z590 68) 80),Z5328,(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨Z1497,Z6194,Z1497,Z1497⟩,⟨(R u47 Z2415 47),(R Z7342 u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3489⟩,⟨⟨Z859,(R (R Z5493 u91 91) u112 112),Z859,Z859⟩,⟨Z1797,Z6610,Z1797,Z1797⟩,⟨(R u53 Z2731 53),Z7647,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4983 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1116,(R (R Z5641 u32 32) u96 96),Z1116,Z1116⟩,⟨(R Z2027 u111 111),Z6920,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u57 Z2955 57)⟩,⟨⟨Z334,(R Z5216 u91 91),Z334,Z334⟩,⟨Z1315,(R Z5845 u112 112),Z1315,Z1315⟩,⟨(R u106 Z2270 106),(R Z7146 u74 74),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3242⟩,⟨⟨(R Z648 u78 78),(R Z5356 u112 112),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1535,Z6274,Z1535,Z1535⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7383,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3543⟩,⟨⟨Z915,(R Z5525 u112 112),Z915,Z915⟩,⟨(R u4 Z1834 4),(R Z6713 u74 74),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2750 117),Z7678,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5038 u112 112) u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1146,(R Z5683 u120 120),Z1146,Z1146⟩,⟨(R u57 Z2095 57),Z6995,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1365,Z6002,Z1365,Z1365⟩,⟨(R Z2344 u111 111),Z7223,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3331⟩,⟨⟨(R u47 Z718 47),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1572,Z6414,Z1572,Z1572⟩,⟨Z2634,(R Z7530 u64 64),Z2634,Z2634⟩,Z3594⟩,⟨⟨(R u4 Z973 4),(R Z5566 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),Z6767,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2787 117),Z7728,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5102 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1182,Z5730,Z1182,Z1182⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R Z7057 u74 74),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,Z3096⟩,⟨⟨Z518,Z5279,Z518,Z518⟩,⟨(R (R Z1445 u91 91) u96 96),Z6080,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2382,(R Z7264 u64 64),Z2382,Z2382⟩,Z3388⟩,⟨⟨Z748,(R (R (R Z5442 u32 32) u91 91) u96 96),Z748,Z748⟩,⟨Z1706,Z6534,Z1706,Z1706⟩,⟨Z2690,Z7599,Z2690,Z2690⟩,Z3729⟩,⟨⟨(R u68 Z1012 68),(R (R Z5600 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1945,Z6829,Z1945,Z1945⟩,⟨(R u117 Z2845 117),(R Z7758 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4372 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4634 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1087,(R (R Z5629 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u47 Z1982 47),(R Z6877 u64 64),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u121 Z2939 121),Z7838,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z303,(R Z5193 u91 91),Z303,Z303⟩,⟨(R u121 Z1270 121),(R (R Z5819 u112 112) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2235,(R Z7122 u74 74),Z2235,Z2235⟩,(R Z3182 u64 64)⟩,⟨⟨(R u14 Z603 14),(R (R Z5341 u32 32) u96 96),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1505,Z6214,Z1505,Z1505⟩,⟨(R u47 Z2419 47),Z7353,(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3498⟩,⟨⟨Z885,(R (R Z5509 u32 32) u96 96),Z885,Z885⟩,⟨Z1808,Z6630,Z1808,Z1808⟩,⟨(R u117 Z2737 117),Z7655,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5003,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1121,(R (R Z5645 u32 32) u96 96),Z1121,Z1121⟩,⟨Z2032,(R Z6958 u64 64),Z2032,Z2032⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z346 4),(R (R Z5222 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1336 u122 122),(R Z5852 u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2278,(R Z7159 u74 74),Z2278,Z2278⟩,Z3259⟩,⟨⟨(R u14 Z658 14),Z5388,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6292 u64 64),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2576,Z7388,Z2576,Z2576⟩,Z3566⟩,⟨⟨Z930,(R Z5535 u112 112),Z930,Z930⟩,⟨(R u68 Z1848 68),Z6725,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),Z7692,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5060 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1158,(R (R Z5689 u112 112) u120 120),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7005,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3072⟩,⟨⟨(R u65 Z424 65),Z5247,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1397,(R Z6026 u64 64),Z1397,Z1397⟩,⟨Z2348,(R Z7237 u64 64),Z2348,Z2348⟩,Z3351⟩,⟨⟨(R u47 Z723 47),(R Z5428 u91 91),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1599,Z6450,Z1599,Z1599⟩,⟨Z2647,Z7567,Z2647,Z2647⟩,Z3620⟩,⟨⟨(R u4 Z982 4),(R Z5583 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),(R Z6778 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2807 53),Z7736,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5118 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1203 u32 32),(R (R Z5734 u112 112) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2189,(R (R Z7067 u64 64) u74 74),Z2189,Z2189⟩,(R Z3100 u122 122)⟩,⟨⟨(R Z543 u91 91),(R Z5292 u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1469,(R Z6106 u74 74),Z1469,Z1469⟩,⟨(R u47 Z2403 47),(R Z7286 u64 64),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3415⟩,⟨⟨(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112),(R Z5456 u91 91),(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112)⟩,⟨(R Z1738 u42 42),Z6556,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2713 u120 120),(R Z7617 u64 64),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3737⟩,⟨⟨Z1023,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1023,Z1023⟩,⟨Z1959,Z6839,Z1959,Z1959⟩,⟨Z2878,(R Z7768 u64 64),Z2878,Z2878⟩,(R (R Z4428 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4663 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1100,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1100,Z1100⟩,⟨Z2004,(R Z6888 u74 74),Z2004,Z2004⟩,⟨(R u121 Z2943 121),(R Z7848 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z316,Z5200,Z316,Z316⟩,⟨(R Z1282 u91 91),Z5835,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2240 u111 111),(R Z7128 u74 74),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3200⟩,⟨⟨Z638,(R (R Z5346 u32 32) u96 96),Z638,Z638⟩,⟨Z1509,Z6242,Z1509,Z1509⟩,⟨(R u47 Z2425 47),Z7360,(R u47 Z2425 47),(R u47 Z2425 47)⟩,Z3505⟩,⟨⟨Z897,(R (R (R Z5514 u32 32) u96 96) u112 112),Z897,Z897⟩,⟨Z1816,Z6658,Z1816,Z1816⟩,⟨(R u117 Z2741 117),Z7665,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5011,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1125,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1125,Z1125⟩,⟨Z2060,Z6971,Z2060,Z2060⟩,(R u57 Z3012 57)⟩,⟨⟨(R u80 (R u68 Z365 68) 80),(R Z5228 u112 112),(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨(R (R Z1340 u74 74) u122 122),Z5860,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2295,(R Z7168 u74 74),Z2295,Z2295⟩,Z3291⟩,⟨⟨(R u14 Z662 14),(R (R Z5399 u112 112) u120 120),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1564,Z6362,Z1564,Z1564⟩,⟨Z2598,(R Z7397 u64 64),Z2598,Z2598⟩,Z3575⟩,⟨⟨Z942,(R Z5552 u112 112),Z942,Z942⟩,⟨(R u68 Z1857 68),(R Z6737 u74 74),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2759 53),Z7700,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5075 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1165,(R Z5718 u112 112),Z1165,Z1165⟩,⟨(R u121 Z2125 121),(R Z7026 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u65 Z431 65),Z5259,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1415 u32 32),Z6046,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u14 Z2357 14),Z7248,(R u14 Z2357 14),(R u14 Z2357 14)⟩,Z3357⟩,⟨⟨(R u80 Z733 80),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6492 u64 64),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2661,(R Z7577 u64 64),Z2661,Z2661⟩,Z3642⟩,⟨⟨(R u4 Z989 4),(R (R Z5590 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1914 117),Z6809,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2817 53),Z7742,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5122 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1211,(R Z5748 u120 120),Z1211,Z1211⟩,⟨(R u47 Z2194 47),(R Z7098 u74 74),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z555 4),(R Z5297 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1473,(R Z6134 u74 74),Z1473,Z1473⟩,⟨(R u47 Z2407 47),Z7323,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3422⟩,⟨⟨(R u1 Z814 1),(R Z5480 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,Z6570,Z1750,Z1750⟩,⟨(R Z2717 u120 120),(R Z7629 u64 64),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3756⟩,⟨⟨(R u53 Z1038 53),(R (R Z5617 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1965,(R Z6847 u64 64),Z1965,Z1965⟩,⟨(R u57 Z2914 57),(R Z7790 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R (R Z4442 u32 32) u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4465 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1062 117),(R (R Z5622 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1972,Z6863,Z1972,Z1972⟩,⟨(R u57 Z2927 57),(R Z7814 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z270,(R Z5131 u112 112),Z270,Z270⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5797 u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2204,(R Z7107 u74 74),Z2204,Z2204⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z580 68),(R Z5322 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1487,(R Z6154 u74 74),Z1487,Z1487⟩,⟨(R u47 Z2412 47),Z7334,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3430⟩,⟨⟨(R u65 Z849 65),(R (R Z5489 u91 91) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R Z6600 u64 64),Z1787,Z1787⟩,⟨(R u53 Z2726 53),Z7643,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1110,(R (R Z5638 u32 32) u96 96),Z1110,Z1110⟩,⟨(R Z2024 u111 111),(R (R Z6900 u64 64) u74 74),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 Z2950 57)⟩,⟨⟨Z328,(R Z5213 u91 91),Z328,Z328⟩,⟨Z1305,(R Z5841 u112 112),Z1305,Z1305⟩,⟨Z2259,(R (R Z7136 u64 64) u74 74),Z2259,Z2259⟩,(R Z3209 u122 122)⟩,⟨⟨Z645,(R (R Z5351 u32 32) u96 96),Z645,Z645⟩,⟨(R u14 Z1520 14),Z6269,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7376 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3538⟩,⟨⟨Z911,(R (R Z5519 u32 32) u96 96),Z911,Z911⟩,⟨(R u4 Z1828 4),(R Z6698 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),Z7674,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5029 u112 112),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1134,Z5660,Z1134,Z1134⟩,⟨(R (R Z2081 u112 112) u120 120),Z6986,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1358,Z5903,Z1358,Z1358⟩,⟨Z2328,(R Z7187 u64 64),Z2328,Z2328⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R (R u14 Z676 14) u16 16),(R Z5408 u120 120),(R (R u14 Z676 14) u16 16),(R (R u14 Z676 14) u16 16)⟩,⟨Z1569,Z6402,Z1569,Z1569⟩,⟨(R Z2611 u122 122),Z7516,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3589⟩,⟨⟨(R Z968 u91 91),(R Z5562 u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1864 68),(R (R Z6747 u64 64) u74 74),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2784 117),Z7719,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,(R Z5725 u112 112),Z1179,Z1179⟩,⟨(R u106 Z2167 106),(R Z7049 u74 74),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3087⟩,⟨⟨Z514,Z5267,Z514,Z514⟩,⟨(R (R Z1442 u91 91) u96 96),Z6070,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u14 Z2368 14),Z7259,(R u14 Z2368 14),(R u14 Z2368 14)⟩,Z3384⟩,⟨⟨Z742,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z742,Z742⟩,⟨(R u65 Z1698 65),Z6513,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,Z7588,Z2668,Z2668⟩,Z3677⟩,⟨⟨(R u68 Z1006 68),(R (R Z5596 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,Z6823,Z1937,Z1937⟩,⟨(R u53 Z2822 53),Z7754,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4333 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4488 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1070,(R (R Z5626 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1976,Z6872,Z1976,Z1976⟩,⟨(R u121 Z2936 121),(R Z7829 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z280 u78 78),(R Z5165 u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1244 57),Z5816,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2224,(R Z7114 u74 74),Z2224,Z2224⟩,(R Z3179 u64 64)⟩,⟨⟨(R u68 Z592 68),Z5332,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1498,Z6202,Z1498,Z1498⟩,⟨(R u47 Z2416 47),Z7343,(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3491⟩,⟨⟨Z864,(R Z5498 u91 91),Z864,Z864⟩,⟨Z1802,Z6622,Z1802,Z1802⟩,⟨(R u53 Z2732 53),Z7648,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1117,(R (R Z5642 u32 32) u96 96),Z1117,Z1117⟩,⟨(R Z2028 u111 111),Z6923,(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z2999⟩,⟨⟨(R u4 Z335 4),(R (R Z5218 u91 91) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1316,(R Z5846 u112 112),Z1316,Z1316⟩,⟨(R u106 Z2271 106),(R Z7152 u74 74),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3244⟩,⟨⟨(R Z649 u78 78),(R Z5366 u112 112),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1544,Z6280,Z1544,Z1544⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7384,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3546⟩,⟨⟨Z916,(R Z5528 u120 120),Z916,Z916⟩,⟨(R u4 Z1836 4),Z6718,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2751 117),(R Z7681 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5041 u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1151,Z5685,Z1151,Z1151⟩,⟨(R u57 Z2100 57),(R Z7000 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5244 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1367,Z6006,Z1367,Z1367⟩,⟨(R Z2345 u111 111),(R Z7226 u64 64),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3337⟩,⟨⟨(R u47 Z720 47),(R Z5419 u91 91),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1593,Z6418,Z1593,Z1593⟩,⟨Z2635,(R Z7556 u64 64),Z2635,Z2635⟩,Z3595⟩,⟨⟨(R u4 Z976 4),(R (R Z5568 u112 112) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1900 117),Z6768,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2788 117),(R Z7729 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5108 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1186,Z5731,Z1186,Z1186⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z7062 u74 74),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,Z3097⟩,⟨⟨Z526,(R Z5285 u112 112),Z526,Z526⟩,⟨(R Z1446 u96 96),Z6086,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u106 Z2391 106),(R Z7277 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3390⟩,⟨⟨(R Z757 u111 111),(R Z5443 u91 91),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1712,Z6538,Z1712,Z1712⟩,⟨Z2694,Z7600,Z2694,Z2694⟩,Z3730⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1948,Z6833,Z1948,Z1948⟩,⟨(R u117 Z2846 117),(R Z7762 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4396 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4636 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,(R (R Z5630 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1984,Z6879,Z1984,Z1984⟩,⟨(R u121 Z2940 121),(R Z7839 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z304,(R (R Z5195 u32 32) u96 96),Z304,Z304⟩,⟨(R u121 Z1271 121),(R Z5821 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2236 u111 111),(R Z7124 u74 74),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3183⟩,⟨⟨(R u14 Z609 14),(R (R Z5343 u32 32) u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u14 Z1506 14),Z6218,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u47 Z2420 47),Z7356,(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3500⟩,⟨⟨Z887,(R (R Z5510 u32 32) u96 96),Z887,Z887⟩,⟨Z1813,Z6634,Z1813,Z1813⟩,⟨(R u117 Z2738 117),Z7656,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5004,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1122,(R (R Z5646 u32 32) u96 96),Z1122,Z1122⟩,⟨Z2033,Z6961,Z2033,Z2033⟩,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z347 4),Z5224,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1337 u74 74) u122 122),Z5855,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u106 Z2282 106),(R (R Z7162 u64 64) u74 74),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u14 Z659 14),(R Z5390 u112 112),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R Z1551 u78 78),Z6350,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2581,(R Z7391 u64 64),Z2581,Z2581⟩,Z3568⟩,⟨⟨Z935,(R Z5538 u120 120),Z935,Z935⟩,⟨(R u68 Z1851 68),Z6727,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2756 53),Z7695,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5061,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1161,(R Z5691 u112 112),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7008 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z427 65),Z5250,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1398,(R Z6028 u64 64),Z1398,Z1398⟩,⟨Z2351,Z7242,Z2351,Z2351⟩,Z3352⟩,⟨⟨(R u47 Z724 47),(R Z5430 u91 91),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6458,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2649,Z7568,Z2649,Z2649⟩,Z3633⟩,⟨⟨(R u4 Z984 4),Z5585,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),Z6796,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2808 53),Z7737,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5119 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1207 u32 32),(R Z5736 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u47 Z2190 47),(R Z7083 u74 74),(R u47 Z2190 47),(R u47 Z2190 47)⟩,(R Z3101 u122 122)⟩,⟨⟨(R Z544 u91 91),(R Z5293 u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1470,(R Z6114 u74 74),Z1470,Z1470⟩,⟨(R u47 Z2404 47),(R Z7289 u64 64),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3417⟩,⟨⟨(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112),(R (R Z5457 u91 91) u112 112),(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112)⟩,⟨(R u106 Z1743 106),Z6562,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2714 u120 120),Z7619,(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3738⟩,⟨⟨(R u53 Z1027 53),(R (R Z5605 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1961,Z6842,Z1961,Z1961⟩,⟨(R Z2880 u64 64),Z7783,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4438 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4699,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z1101,Z1101⟩,⟨Z2007,(R Z6889 u74 74),Z2007,Z2007⟩,⟨(R u121 Z2944 121),(R Z7851 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z317,Z5202,Z317,Z317⟩,⟨Z1288,Z5836,Z1288,Z1288⟩,⟨(R Z2241 u111 111),(R Z7129 u74 74),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3204⟩,⟨⟨Z639,(R (R Z5347 u32 32) u96 96),Z639,Z639⟩,⟨(R u14 Z1510 14),Z6250,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u47 Z2455 47),(R Z7361 u64 64),(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3506⟩,⟨⟨Z899,(R (R Z5515 u32 32) u96 96),Z899,Z899⟩,⟨Z1818,Z6666,Z1818,Z1818⟩,⟨(R u117 Z2742 117),(R Z7666 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5021,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1126,(R (R Z5650 u32 32) u96 96),Z1126,Z1126⟩,⟨(R (R Z2077 u112 112) u120 120),Z6972,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z366 68),(R (R Z5235 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1343,Z5861,Z1343,Z1343⟩,⟨(R u47 Z2299 47),(R (R Z7169 u64 64) u74 74),(R u47 Z2299 47),(R u47 Z2299 47)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u14 Z669 14),(R Z5401 u112 112),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1565,Z6366,Z1565,Z1565⟩,⟨Z2602,Z7501,Z2602,Z2602⟩,Z3577⟩,⟨⟨Z956,(R Z5555 u120 120),Z956,Z956⟩,⟨(R u68 Z1859 68),(R Z6738 u74 74),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2760 53),Z7701,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5077,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1173,(R Z5721 u120 120),Z1173,Z1173⟩,⟨(R u121 Z2126 121),(R Z7030 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3083⟩,⟨⟨(R Z436 u74 74),Z5260,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1420 u32 32),Z6050,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u14 Z2358 14),Z7250,(R u14 Z2358 14),(R u14 Z2358 14)⟩,Z3359⟩,⟨⟨(R u80 Z734 80),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u80 Z734 80),(R u80 Z734 80)⟩,⟨(R u1 Z1663 1),Z6494,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,Z7582,Z2663,Z2663⟩,Z3644⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1917 117),Z6812,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2818 53),(R Z7747 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4220⟩⟩,⟨⟨⟨Z225,(R (R (R Z5123 u32 32) u96 96) u120 120),Z225,Z225⟩,⟨(R Z1229 u96 96),(R Z5789 u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u47 Z2195 47),(R Z7101 u74 74),(R u47 Z2195 47),(R u47 Z2195 47)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z560 4),Z5305,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1474,(R Z6138 u74 74),Z1474,Z1474⟩,⟨(R u47 Z2408 47),Z7326,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3424⟩,⟨⟨Z833,(R (R Z5481 u91 91) u112 112),Z833,Z833⟩,⟨(R u106 Z1755 106),Z6580,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2718 u120 120),Z7633,(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3763⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1966,Z6852,Z1966,Z1966⟩,⟨(R u57 Z2917 57),(R Z7793 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R (R Z4444 u32 32) u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4466 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1064 117),(R (R Z5623 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1973,(R Z6868 u64 64),Z1973,Z1973⟩,⟨(R u57 Z2928 57),(R Z7817 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z5134 u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1235,(R (R Z5798 u112 112) u120 120),Z1235,Z1235⟩,⟨(R u47 Z2207 47),(R Z7108 u74 74),(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z581 68),(R Z5325 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1495,(R (R Z6166 u64 64) u74 74),Z1495,Z1495⟩,⟨(R u47 Z2413 47),Z7337,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3456⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z6602,Z1790,Z1790⟩,⟨(R u53 Z2728 53),Z7645,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4966 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1113,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1113,Z1113⟩,⟨(R Z2025 u111 111),(R Z6916 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u57 Z2951 57)⟩,⟨⟨Z329,(R Z5214 u91 91),Z329,Z329⟩,⟨Z1310,(R Z5842 u112 112),Z1310,Z1310⟩,⟨(R Z2264 u42 42),(R Z7141 u74 74),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3211⟩,⟨⟨(R Z646 u78 78),Z5352,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1531,Z6270,Z1531,Z1531⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7377,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3539⟩,⟨⟨Z913,(R (R Z5520 u32 32) u96 96),Z913,Z913⟩,⟨(R u4 Z1831 4),(R Z6700 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2748 117),Z7676,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5032 u120 120),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1135,Z5662,Z1135,Z1135⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6991 u64 64),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u80 (R u68 Z377 68) 80),(R (R Z5241 u32 32) u96 96),(R u80 (R u68 Z377 68) 80),(R u80 (R u68 Z377 68) 80)⟩,⟨Z1363,Z5954,Z1363,Z1363⟩,⟨Z2330,Z7220,Z2330,Z2330⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨Z705,Z5409,Z705,Z705⟩,⟨Z1570,Z6406,Z1570,Z1570⟩,⟨Z2613,Z7520,Z2613,Z2613⟩,Z3591⟩,⟨⟨(R Z969 u91 91),Z5564,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1871,Z6760,Z1871,Z1871⟩,⟨(R u117 Z2785 117),(R Z7722 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5090 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1180,(R Z5728 u120 120),Z1180,Z1180⟩,⟨(R u106 Z2173 106),(R (R Z7052 u64 64) u74 74),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3088⟩,⟨⟨Z515,Z5277,Z515,Z515⟩,⟨(R (R Z1443 u91 91) u96 96),Z6074,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u106 Z2379 106),Z7260,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3385⟩,⟨⟨Z743,(R (R (R Z5440 u32 32) u91 91) u96 96),Z743,Z743⟩,⟨(R u65 Z1700 65),Z6515,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,Z7591,Z2671,Z2671⟩,Z3725⟩,⟨⟨(R u68 Z1008 68),(R (R Z5597 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1939,Z6825,Z1939,Z1939⟩,⟨(R u117 Z2843 117),Z7755,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z4344 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4520,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R (R Z5627 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1977,(R Z6873 u64 64),Z1977,Z1977⟩,⟨(R u121 Z2937 121),Z7833,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z281,(R (R Z5174 u112 112) u120 120),Z281,Z281⟩,⟨(R u57 Z1248 57),(R Z5817 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,(R (R Z7117 u64 64) u74 74),Z2225,Z2225⟩,(R Z3180 u64 64)⟩,⟨⟨Z599,(R Z5333 u112 112),Z599,Z599⟩,⟨Z1499,Z6206,Z1499,Z1499⟩,⟨(R u47 Z2417 47),Z7349,(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3493⟩,⟨⟨Z873,(R Z5502 u91 91),Z873,Z873⟩,⟨Z1803,(R Z6626 u64 64),Z1803,Z1803⟩,⟨(R u53 Z2735 53),(R Z7651 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4987 u32 32) u96 96) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1119,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1119,Z1119⟩,⟨(R Z2029 u111 111),Z6926,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z340 4),(R Z5220 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1319,(R (R Z5848 u112 112) u120 120),Z1319,Z1319⟩,⟨(R u106 Z2272 106),(R (R Z7157 u64 64) u74 74),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3246⟩,⟨⟨(R Z650 u78 78),Z5371,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6289 u64 64),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7386,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3550⟩,⟨⟨Z917,Z5533,Z917,Z917⟩,⟨(R u4 Z1837 4),Z6719,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2752 117),(R Z7684 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5052 u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1155,Z5686,Z1155,Z1155⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7003,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R Z3050 u91 91)⟩,⟨⟨(R u1 Z392 1),(R (R Z5245 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,Z6010,Z1394,Z1394⟩,⟨Z2346,Z7232,Z2346,Z2346⟩,Z3339⟩,⟨⟨(R u47 Z721 47),(R Z5423 u91 91),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1594,Z6428,Z1594,Z1594⟩,⟨Z2639,(R Z7560 u64 64),Z2639,Z2639⟩,Z3596⟩,⟨⟨(R u4 Z978 4),(R Z5570 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),Z6773,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2789 117),Z7734,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5115 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1192,(R Z5732 u112 112),Z1192,Z1192⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),(R Z7064 u74 74),(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,Z3098⟩,⟨⟨Z532,(R Z5288 u120 120),Z532,Z532⟩,⟨Z1447,(R Z6098 u64 64),Z1447,Z1447⟩,⟨(R (R Z2398 u78 78) u112 112),Z7279,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3412⟩,⟨⟨(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R Z5450 u91 91) u120 120),(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R u80 (R Z805 u78 78) 80) u96 96)⟩,⟨(R Z1734 u42 42),Z6542,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2700,Z7601,Z2700,Z2700⟩,Z3732⟩,⟨⟨(R u68 Z1015 68),(R (R Z5602 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1950,Z6835,Z1950,Z1950⟩,⟨(R u117 Z2847 117),Z7764,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4658 u112 112) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1090,(R (R Z5631 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u47 Z1986 47),(R Z6880 u64 64),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2941 121),(R Z7842 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z306,Z5196,Z306,Z306⟩,⟨(R u121 Z1279 121),(R Z5822 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2237 u111 111),(R Z7126 u74 74),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3198⟩,⟨⟨Z615,(R (R Z5344 u32 32) u96 96),Z615,Z615⟩,⟨Z1507,(R Z6230 u64 64),Z1507,Z1507⟩,⟨(R u47 Z2421 47),Z7357,(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3501⟩,⟨⟨Z890,(R (R Z5512 u32 32) u96 96),Z890,Z890⟩,⟨Z1814,(R Z6650 u64 64),Z1814,Z1814⟩,⟨(R u117 Z2739 117),(R Z7659 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5005 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1123,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1123,Z1123⟩,⟨Z2038,Z6967,Z2038,Z2038⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z353 4),Z5226,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5856,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u106 Z2284 106),(R Z7163 u74 74),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u14 Z660 14),(R Z5393 u120 120),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6354,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2582,Z7393,Z2582,Z2582⟩,Z3572⟩,⟨⟨Z938,Z5541,Z938,Z938⟩,⟨(R u68 Z1853 68),(R Z6730 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),(R Z7696 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5064,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1163,Z5696,Z1163,Z1163⟩,⟨(R u121 Z2121 121),(R Z7021 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z5251 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1404,(R Z6030 u74 74),Z1404,Z1404⟩,⟨(R u14 Z2352 14),Z7244,(R u14 Z2352 14),(R u14 Z2352 14)⟩,Z3353⟩,⟨⟨(R u47 Z725 47),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6462,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2659,Z7574,Z2659,Z2659⟩,Z3635⟩,⟨⟨(R u4 Z986 4),(R (R Z5587 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1911 117),Z6800,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2809 53),Z7739,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1208 u32 32),(R Z5737 u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2191,(R Z7085 u74 74),Z2191,Z2191⟩,(R Z3102 u122 122)⟩,⟨⟨(R u4 Z548 4),(R (R Z5294 u112 112) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1471,(R Z6126 u74 74),Z1471,Z1471⟩,⟨(R u47 Z2405 47),(R Z7292 u64 64),(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3418⟩,⟨⟨(R (R (R u80 Z809 80) u96 96) u112 112),(R Z5473 u91 91),(R (R (R u80 Z809 80) u96 96) u112 112),(R (R (R u80 Z809 80) u96 96) u112 112)⟩,⟨Z1744,(R Z6566 u64 64),Z1744,Z1744⟩,⟨(R Z2715 u120 120),(R Z7622 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3739⟩,⟨⟨(R u53 Z1032 53),(R (R Z5606 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1962,Z6843,Z1962,Z1962⟩,⟨(R Z2881 u64 64),(R Z7786 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4440 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4727,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1104,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1104,Z1104⟩,⟨Z2009,(R Z6892 u74 74),Z2009,Z2009⟩,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z321,(R Z5204 u120 120),Z321,Z321⟩,⟨Z1299,Z5837,Z1299,Z1299⟩,⟨Z2242,(R Z7131 u74 74),Z2242,Z2242⟩,(R Z3205 u122 122)⟩,⟨⟨Z640,(R (R (R Z5348 u32 32) u96 96) u120 120),Z640,Z640⟩,⟨(R u14 Z1517 14),Z6254,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u47 Z2456 47),Z7366,(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3527⟩,⟨⟨Z901,(R (R Z5516 u32 32) u96 96),Z901,Z901⟩,⟨(R u4 Z1822 4),(R Z6670 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2743 117),Z7667,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5022 u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1127,(R (R Z5651 u32 32) u96 96),Z1127,Z1127⟩,⟨(R Z2078 u112 112),Z6976,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z367 68),(R (R Z5236 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1346,(R Z5865 u120 120),Z1346,Z1346⟩,⟨(R u47 Z2308 47),(R (R Z7172 u64 64) u74 74),(R u47 Z2308 47),(R u47 Z2308 47)⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R u14 Z670 14),Z5403,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1566,Z6370,Z1566,Z1566⟩,⟨(R Z2607 u122 122),Z7502,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3579⟩,⟨⟨(R Z964 u91 91),Z5556,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1860 68),(R Z6740 u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),(R Z7704 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5079,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1176,Z5722,Z1176,Z1176⟩,⟨(R u121 Z2128 121),(R Z7033 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3084⟩,⟨⟨(R u14 Z452 14),(R Z5261 u112 112),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1435,Z6054,Z1435,Z1435⟩,⟨Z2362,Z7251,Z2362,Z2362⟩,Z3373⟩,⟨⟨(R u80 Z736 80),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨(R u1 Z1674 1),Z6498,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2665,Z7584,Z2665,Z2665⟩,Z3647⟩,⟨⟨(R u68 Z999 68),(R (R Z5592 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1919,Z6814,Z1919,Z1919⟩,⟨(R u53 Z2819 53),Z7748,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R Z5124 u32 32) u96 96),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5792 u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u47 Z2196 47),(R Z7103 u74 74),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1476,(R Z6142 u74 74),Z1476,Z1476⟩,⟨(R u47 Z2409 47),Z7328,(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3425⟩,⟨⟨(R u65 Z840 65),(R Z5486 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z6586,Z1761,Z1761⟩,⟨(R u53 Z2721 53),Z7639,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3775⟩,⟨⟨(R u117 Z1056 117),(R (R Z5619 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1968,(R Z6855 u64 64),Z1968,Z1968⟩,⟨(R u57 Z2918 57),(R Z7796 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4459 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4467 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1067 117),(R (R Z5624 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,Z6869,Z1974,Z1974⟩,⟨(R u57 Z2929 57),(R Z7822 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z276 u78 78),Z5136,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1239 57),(R Z5800 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,(R Z7109 u74 74),Z2217,Z2217⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R (R Z5327 u32 32) u96 96),(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨Z1496,Z6170,Z1496,Z1496⟩,⟨(R u47 Z2414 47),Z7339,(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3486⟩,⟨⟨(R u65 Z854 65),(R (R Z5492 u91 91) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1796,Z6606,Z1796,Z1796⟩,⟨(R u53 Z2729 53),Z7646,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4976,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1114,(R (R Z5640 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2026,Z6919,Z2026,Z2026⟩,(R u57 Z2953 57)⟩,⟨⟨Z330,(R (R Z5215 u91 91) u112 112),Z330,Z330⟩,⟨Z1311,(R (R Z5843 u112 112) u120 120),Z1311,Z1311⟩,⟨(R Z2266 u42 42),(R (R Z7144 u64 64) u74 74),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z647 u78 78),Z5355,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1533,Z6272,Z1533,Z1533⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7382 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3540⟩,⟨⟨Z914,Z5521,Z914,Z914⟩,⟨(R u4 Z1833 4),(R Z6710 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2749 117),(R Z7677 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z147 4),Z5035,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1137,(R Z5680 u112 112),Z1137,Z1137⟩,⟨Z2083,Z6992,Z2083,Z2083⟩,(R u121 Z3036 121)⟩,⟨⟨(R u80 (R u68 Z378 68) 80),(R (R Z5242 u32 32) u96 96),(R u80 (R u68 Z378 68) 80),(R u80 (R u68 Z378 68) 80)⟩,⟨Z1364,Z5998,Z1364,Z1364⟩,⟨(R Z2342 u111 111),Z7221,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3323⟩,⟨⟨Z716,(R Z5412 u120 120),Z716,Z716⟩,⟨Z1571,Z6410,Z1571,Z1571⟩,⟨Z2623,Z7525,Z2623,Z2623⟩,Z3593⟩,⟨⟨Z970,Z5565,Z970,Z970⟩,⟨(R u53 Z1874 53),(R Z6763 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2786 117),(R Z7726 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5097 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1181,Z5729,Z1181,Z1181⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z7056 u74 74),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z3095⟩,⟨⟨Z517,(R Z5278 u112 112),Z517,Z517⟩,⟨(R Z1444 u91 91),Z6078,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u106 Z2380 106),Z7261,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3386⟩,⟨⟨Z745,(R (R (R Z5441 u32 32) u91 91) u96 96),Z745,Z745⟩,⟨(R u65 Z1703 65),(R Z6530 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2677,(R Z7596 u64 64),Z2677,Z2677⟩,Z3726⟩,⟨⟨(R u68 Z1010 68),(R (R Z5599 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1942,(R Z6828 u64 64),Z1942,Z1942⟩,⟨(R u117 Z2844 117),Z7757,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4359 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4543,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1077,Z1077⟩,⟨(R u47 Z1979 47),Z6874,(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u121 Z2938 121),(R Z7836 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z302,(R Z5176 u112 112),Z302,Z302⟩,⟨(R u121 Z1268 121),(R Z5818 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2230,(R Z7118 u74 74),Z2230,Z2230⟩,(R Z3181 u64 64)⟩,⟨⟨(R u14 Z602 14),(R (R Z5340 u32 32) u96 96),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1500,Z6212,Z1500,Z1500⟩,⟨(R u47 Z2418 47),(R Z7352 u64 64),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3495⟩,⟨⟨Z882,(R (R Z5505 u91 91) u120 120),Z882,Z882⟩,⟨Z1805,(R Z6628 u64 64),Z1805,Z1805⟩,⟨(R u53 Z2736 53),Z7654,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4990 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1120,(R (R Z5644 u32 32) u96 96),Z1120,Z1120⟩,⟨Z2030,Z6928,Z2030,Z2030⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z341 4),(R Z5221 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1325,(R (R Z5849 u112 112) u120 120),Z1325,Z1325⟩,⟨Z2276,(R Z7158 u74 74),Z2276,Z2276⟩,(R Z3258 u111 111)⟩,⟨⟨(R u14 Z657 14),(R Z5383 u112 112),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6290 u64 64),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2560,(R Z7387 u64 64),Z2560,Z2560⟩,Z3564⟩,⟨⟨Z924,Z5534,Z924,Z924⟩,⟨(R u4 Z1838 4),Z6722,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),Z7691,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5055,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1157,(R Z5687 u112 112),Z1157,Z1157⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7004,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3052⟩,⟨⟨(R u1 Z398 1),(R (R Z5246 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1396,Z6022,Z1396,Z1396⟩,⟨(R Z2347 u111 111),Z7234,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3341⟩,⟨⟨Z722,(R (R Z5424 u91 91) u112 112),Z722,Z722⟩,⟨Z1595,(R Z6446 u64 64),Z1595,Z1595⟩,⟨Z2645,(R Z7563 u64 64),Z2645,Z2645⟩,Z3613⟩,⟨⟨(R u4 Z980 4),(R Z5571 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1905 117),Z6777,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2805 u120 120),Z7735,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5116 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1195,(R Z5733 u112 112),Z1195,Z1195⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R Z7066 u74 74),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,(R Z3099 u122 122)⟩,⟨⟨(R Z540 u91 91),Z5291,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1450,(R Z6100 u64 64),Z1450,Z1450⟩,⟨(R u47 Z2402 47),(R Z7282 u64 64),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3413⟩,⟨⟨(R (R u80 (R Z806 u78 78) 80) u112 112),(R Z5455 u91 91),(R (R u80 (R Z806 u78 78) 80) u112 112),(R (R u80 (R Z806 u78 78) 80) u112 112)⟩,⟨(R Z1736 u42 42),Z6545,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2706,(R Z7604 u64 64),Z2706,Z2706⟩,Z3733⟩,⟨⟨(R u68 Z1016 68),(R (R Z5603 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1954,(R Z6838 u64 64),Z1954,Z1954⟩,⟨(R u117 Z2848 117),(R Z7765 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R Z4426 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4660 u112 112) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1093,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1093,Z1093⟩,⟨(R u47 Z1995 47),(R Z6883 u64 64),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2942 121),(R Z7845 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z315,Z5199,Z315,Z315⟩,⟨(R u121 Z1280 121),(R Z5824 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2238 u111 111),(R (R Z7127 u64 64) u74 74),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3199⟩,⟨⟨Z637,(R (R (R Z5345 u32 32) u96 96) u112 112),Z637,Z637⟩,⟨(R u14 Z1508 14),Z6238,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u47 Z2423 47),Z7358,(R u47 Z2423 47),(R u47 Z2423 47)⟩,Z3503⟩,⟨⟨Z895,(R (R Z5513 u32 32) u96 96),Z895,Z895⟩,⟨Z1815,(R Z6652 u64 64),Z1815,Z1815⟩,⟨(R u117 Z2740 117),Z7661,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5008 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1124,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1124,Z1124⟩,⟨Z2044,(R Z6970 u64 64),Z2044,Z2044⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z361 68),Z5227,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z5859 u120 120),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R Z2293 u112 112),(R (R Z7166 u64 64) u74 74),(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u14 Z661 14),Z5395,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1553,Z6358,Z1553,Z1553⟩,⟨Z2585,(R Z7394 u64 64),Z2585,Z2585⟩,Z3574⟩,⟨⟨Z940,Z5551,Z940,Z940⟩,⟨(R u68 Z1854 68),(R Z6736 u74 74),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),Z7699,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5069 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1164,Z5717,Z1164,Z1164⟩,⟨(R u121 Z2123 121),Z7023,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z430 65),Z5252,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1409,Z6038,Z1409,Z1409⟩,⟨Z2356,(R Z7247 u64 64),Z2356,Z2356⟩,Z3355⟩,⟨⟨(R u80 Z732 80),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u80 Z732 80),(R u80 Z732 80)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6490 u64 64),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2660,Z7576,Z2660,Z2660⟩,Z3641⟩,⟨⟨(R u4 Z987 4),(R (R Z5589 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),(R Z6805 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2810 53),(R Z7740 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5121 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1209,(R Z5739 u120 120),Z1209,Z1209⟩,⟨Z2193,(R Z7089 u74 74),Z2193,Z2193⟩,(R Z3104 u122 122)⟩,⟨⟨(R u4 Z554 4),(R Z5296 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1472,(R Z6130 u74 74),Z1472,Z1472⟩,⟨(R u47 Z2406 47),Z7310,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3420⟩,⟨⟨(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112),(R (R Z5474 u91 91) u112 112),(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112)⟩,⟨(R u106 Z1746 106),(R Z6568 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2716,(R Z7626 u64 64),Z2716,Z2716⟩,Z3754⟩,⟨⟨(R u53 Z1036 53),(R (R Z5607 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1963,Z6846,Z1963,Z1963⟩,⟨(R Z2883 u64 64),Z7787,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R (R Z4441 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4924 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1107,Z1107⟩,⟨Z2010,(R Z6895 u74 74),Z2010,Z2010⟩,(R u57 Z2947 57)⟩,⟨⟨Z322,(R (R (R Z5209 u32 32) u91 91) u96 96),Z322,Z322⟩,⟨Z1300,(R Z5838 u112 112),Z1300,Z1300⟩,⟨Z2247,(R Z7132 u74 74),Z2247,Z2247⟩,(R Z3206 u122 122)⟩,⟨⟨Z641,(R (R Z5349 u32 32) u96 96),Z641,Z641⟩,⟨Z1518,Z6262,Z1518,Z1518⟩,⟨(R u47 Z2459 47),(R Z7369 u64 64),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3531⟩,⟨⟨Z903,(R (R (R Z5517 u32 32) u96 96) u120 120),Z903,Z903⟩,⟨(R u4 Z1825 4),(R Z6686 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),(R Z7672 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5025 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1128,(R (R Z5652 u32 32) u96 96),Z1128,Z1128⟩,⟨(R Z2079 u120 120),Z6978,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R (R Z5238 u32 32) u96 96),(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨Z1347,Z5866,Z1347,Z1347⟩,⟨Z2320,Z7182,Z2320,Z2320⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u14 Z671 14),(R Z5404 u120 120),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1567,Z6394,Z1567,Z1567⟩,⟨(R Z2608 u122 122),Z7510,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3581⟩,⟨⟨Z966,Z5558,Z966,Z966⟩,⟨(R u68 Z1862 68),(R Z6742 u74 74),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),Z7706,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5080,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1177,Z5723,Z1177,Z1177⟩,⟨(R u106 Z2163 106),(R Z7036 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z3085⟩,⟨⟨(R Z464 u42 42),Z5263,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1436,Z6058,Z1436,Z1436⟩,⟨(R u14 Z2363 14),Z7252,(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3375⟩,⟨⟨(R u80 Z737 80),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u80 Z737 80),(R u80 Z737 80)⟩,⟨(R u65 Z1689 65),Z6502,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,Z7586,Z2666,Z2666⟩,Z3651⟩,⟨⟨(R u68 Z1002 68),(R (R Z5593 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,Z6819,Z1924,Z1924⟩,⟨(R u53 Z2820 53),Z7749,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4303⟩⟩,⟨⟨⟨Z251,(R (R Z5125 u32 32) u96 96),Z251,Z251⟩,⟨(R (R Z1232 u96 96) u120 120),Z5794,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2198,(R Z7105 u74 74),Z2198,Z2198⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z566 4),(R Z5319 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1479,(R Z6146 u74 74),Z1479,Z1479⟩,⟨(R u47 Z2410 47),Z7332,(R u47 Z2410 47),(R u47 Z2410 47)⟩,Z3427⟩,⟨⟨(R u65 Z843 65),(R Z5487 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z6588,Z1765,Z1765⟩,⟨(R u53 Z2722 53),Z7641,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3776⟩,⟨⟨(R u117 Z1058 117),(R (R Z5620 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1970,Z6857,Z1970,Z1970⟩,⟨(R u57 Z2920 57),(R Z7807 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4462 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26793 ok26793)
