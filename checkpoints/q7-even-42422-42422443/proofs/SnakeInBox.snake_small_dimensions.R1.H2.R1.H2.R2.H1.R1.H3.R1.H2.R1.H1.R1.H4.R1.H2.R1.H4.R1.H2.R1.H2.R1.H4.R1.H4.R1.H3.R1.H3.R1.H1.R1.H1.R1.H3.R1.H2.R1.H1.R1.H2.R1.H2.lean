import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s28109 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 90117) (lf 90117)) (node (lf 12148056227) (lf 7896125293534955274286) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821732469624815622) (lf 693636811356061718) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941707)) (node (node (lf 10403045515) (lf 139648580960286) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511141) (lf 1008918473160212556) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465358) (lf 846761398649716762) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8121131093)) (node (node (lf 12013707411) (lf 117661435084876) (lf 12013707411) (lf 12013707411)) (node (lf 837768498751226002) (lf 7010555458514021908492) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108004270019068102) (lf 1153040262869221412) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3547567)) (node (node (lf 52229017165851) (lf 927828389891850270) (lf 52229017165851) (lf 52229017165851)) (node (lf 138551150149804) (lf 1153025967741452302) (lf 138551150149804) (lf 138551150149804)) (node (lf 1843297) (lf 104459913527358) (lf 1843297) (lf 1843297)) (lf 3473723))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 1035923583082487942) (lf 927840484519755828) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028807) (lf 738672807629848598) (lf 7047028807) (lf 7047028807)) (lf 1941677)) (node (node (lf 918813498284261508) (lf 11677384750) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1433647) (lf 1135023662652391508) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 1153011675298037792) (lf 62128917192781) (lf 62128917192781)) (lf 8523800631)) (node (node (lf 954846693886673028) (lf 117661971955796) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228309015) (lf 7010429358823966933006) (lf 4228309015) (lf 4228309015)) (node (lf 123709622509721) (lf 1153040263003439142) (lf 123709622509721) (lf 123709622509721)) (lf 3244303)) (node (node (lf 52231030431759) (lf 9371873817837565493278) (lf 52231030431759) (lf 52231030431759)) (node (lf 69823216705567) (lf 675621313334919188) (lf 69823216705567) (lf 69823216705567)) (node (lf 140752589619360) (lf 8560262136579375169606) (lf 140752589619360) (lf 140752589619360)) (lf 3162439))) (node (node (node (lf 319495) (lf 10603446279) (lf 319495) (lf 319495)) (node (lf 15637815465) (lf 1144026463994478646) (lf 15637815465) (lf 15637815465)) (node (lf 5302214723) (lf 846759198686937110) (lf 5302214723) (lf 5302214723)) (lf 16040911023)) (node (node (lf 113811198697611) (lf 117659824472116) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015105904783) (lf 17181925470) (lf 105015105904783) (lf 105015105904783)) (node (lf 1744981) (lf 1153018272367902752) (lf 1744981) (lf 1744981)) (lf 2072701)) (node (node (lf 1677910037) (lf 983130) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 5903651735997144842254) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389353549) (lf 882802289357127728) (lf 8389353549) (lf 8389353549)) (lf 3195163)) (node (node (lf 855771350710796430) (lf 8264925065921484406828) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499761) (lf 7010510426915794632724) (lf 499761) (lf 499761)) (lf 57731273252903) (lf 3424599))) (node (node (node (lf 1646727) (lf 8053506053) (lf 1646727) (lf 1646727)) (node (lf 1417261) (lf 139646433427510) (lf 1417261) (lf 1417261)) (node (lf 100344827885064449117683724) (lf 1153049058022850582) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 974899)) (node (node (lf 5436088337) (lf 917558) (lf 5436088337) (lf 5436088337)) (node (lf 97318524526737) (lf 8559964867118130970636) (lf 97318524526737) (lf 97318524526737)) (node (lf 9002984002601856041108) (lf 1153030366995988512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141304358953151)) (node (node (lf 50031738740763) (lf 6420241643651337650206) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124077) (lf 7010510423617259749390) (lf 4094124077) (lf 4094124077)) (node (lf 53332689936415) (lf 1153049059767681072) (lf 53332689936415) (lf 53332689936415)) (lf 3260711)) (node (node (lf 1335331) (lf 954857686519414828) (lf 1335331) (lf 1335331)) (node (lf 11953832472922519257092) (lf 882786896194338836) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 66528037642313) (lf 3162463)))) (node (node (node (node (lf 548871) (lf 3408241) (lf 548871) (lf 548871)) (node (lf 12148121765) (lf 7896134300734210031662) (lf 12148121765) (lf 12148121765)) (node (lf 127007486173379) (lf 1153006177068728342) (lf 127007486173379) (lf 127007486173379)) (lf 2056395)) (node (node (lf 13624369291) (lf 102266124582956) (lf 13624369291) (lf 13624369291)) (node (lf 130304812916909) (lf 1008919572671840334) (lf 130304812916909) (lf 130304812916909)) (node (lf 130855776895174) (lf 855768597904474138) (lf 130855776895174) (lf 130855776895174)) (lf 2072821)) (node (node (lf 14161207443) (lf 13691191372) (lf 14161207443) (lf 14161207443)) (node (lf 3557072917) (lf 792710506539778060) (lf 3557072917) (lf 3557072917)) (node (lf 1108003719927611542) (lf 792724800190939174) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227913)) (node (node (lf 34636831121423) (lf 1144001175226859550) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228341791) (lf 78071634460686) (lf 4228341791) (lf 4228341791)) (node (lf 53332690018385) (lf 1044939574134685758) (lf 53332690018385) (lf 53332690018385)) (lf 3350935))) (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 7600977391653600460852) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 7305658333195195957270) (lf 5973352521) (lf 5973352521)) (lf 7584211047)) (node (node (lf 1171471) (lf 116559910174766) (lf 1171471) (lf 1171471)) (node (lf 25841409253391) (lf 1144052852273938522) (lf 25841409253391) (lf 25841409253391)) (node (lf 101553901350691461298487368) (lf 747685504442744864) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 17114783975)) (node (node (lf 47832447049751) (lf 14227996756) (lf 47832447049751) (lf 47832447049751)) (node (lf 450613) (lf 8559955861018387841038) (lf 450613) (lf 450613)) (node (lf 1008925627905638552) (lf 7305757426680649449520) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3195157)) (node (node (lf 105014166282395) (lf 8486466131094915432478) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015911243935) (lf 693635711844433940) (lf 105015911243935) (lf 105015911243935)) (node (lf 15906709669) (lf 1044953867785797712) (lf 15906709669) (lf 15906709669)) (lf 3293511))) (node (node (node (lf 1368199) (lf 13825064967) (lf 1368199) (lf 1368199)) (node (lf 3959791659) (lf 1135020364117164086) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 1153024868766679062) (lf 13758980291) (lf 13758980291)) (lf 62129454063665)) (node (node (lf 7600842263877932630150) (lf 12080513076) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781442908838841073806) (lf 639588118269378572) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972254741) (lf 8560136014899087638560) (lf 48933972254741) (lf 48933972254741)) (lf 1153060609606975724)) (node (node (lf 2214797333) (lf 15033368672) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559979) (lf 8559982882616152113166) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389304397) (lf 891809488611885104) (lf 8389304397) (lf 8389304397)) (lf 3178785)) (node (node (lf 6509830175) (lf 6862999537914772619308) (lf 6509830175) (lf 6509830175)) (node (lf 1441185969645944864) (lf 7305703368091958116372) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 131407277777095) (lf 3277145))) (node (node (node (lf 1384601) (lf 10603642910) (lf 1384601) (lf 1384601)) (node (lf 33538124849165) (lf 954865383637680186) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713499443340) (lf 720660608143589402) (lf 112713499443340) (lf 112713499443340)) (lf 2023669)) (node (node (lf 11879456911) (lf 112162668904506) (lf 11879456911) (lf 11879456911)) (node (lf 97318457376912) (lf 6493974566855176880140) (lf 97318457376912) (lf 97318457376912)) (node (lf 52232775721031) (lf 140748226428960) (lf 52232775721031) (lf 52232775721031)) (lf 1153061709118619838)) (node (node (lf 102815008776339) (lf 774706005379743774) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094074925) (lf 6936768483318561112078) (lf 4094074925) (lf 4094074925)) (node (lf 52232909938719) (lf 1153029269363392572) (lf 52232909938719) (lf 52232909938719)) (lf 3457325)) (node (node (lf 12013838499) (lf 94565516918828) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 8560181044298291658772) (lf 13758931139) (lf 13758931139)) (lf 909421) (lf 3342687)))) (node (node (node (node (lf 286739) (lf 3539313) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 954858786031042606) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 7231844335302459260950) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8389533805)) (node (node (lf 9887797105876965343236) (lf 117659287601196) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130303739076749) (lf 963886876543598676) (lf 130303739076749) (lf 130303739076749)) (node (lf 130855776862350) (lf 972862188216320026) (lf 130855776862350) (lf 130855776862350)) (lf 2007221)) (node (node (lf 1220629) (lf 117661569302606) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 1153024868095590412) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769431) (lf 846767995719483430) (lf 66526963769431) (lf 66526963769431)) (lf 3178765)) (node (node (lf 34636696870935) (lf 7600977379558972555294) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228243487) (lf 140747018584078) (lf 4228243487) (lf 4228243487)) (node (lf 6510288929) (lf 972885277557784644) (lf 6510288929) (lf 6510288929)) (lf 3473729))) (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (node (lf 335909) (lf 963869284357554228) (lf 335909) (lf 335909)) (node (lf 14564270279) (lf 7010555464011580047382) (lf 14564270279) (lf 14564270279)) (lf 8523735143)) (node (node (lf 81605370651179753903570950) (lf 11677925422) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169870) (lf 140754333909014) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107603027) (lf 6936768493214165762080) (lf 6107603027) (lf 6107603027)) (lf 13872496543863466164312)) (node (node (lf 118208171548823) (lf 14362034262) (lf 118208171548823) (lf 118208171548823)) (node (lf 450585) (lf 6124994650483552600078) (lf 450585) (lf 450585)) (node (lf 6376087579) (lf 8560136023695180660784) (lf 6376087579) (lf 6376087579)) (lf 3326229)) (node (node (lf 87421577519247) (lf 9371954882630858309662) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015844126878) (lf 6936696429023057936404) (lf 105015844126878) (lf 105015844126878)) (node (lf 15906414757) (lf 140753058463824) (lf 15906414757) (lf 15906414757)) (lf 3440975))) (node (node (node (lf 598033) (lf 14362001415) (lf 598033) (lf 598033)) (node (lf 12550774955) (lf 116556286296118) (lf 12550774955) (lf 12550774955)) (node (lf 927853687049044106) (lf 8560145016600784257046) (lf 927853687049044106) (lf 927853687049044106)) (lf 13577312605488242360368)) (node (node (lf 1140973581) (lf 12482723894) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 6493920523659648335884) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 855771896439357472) (lf 117112149942421) (lf 117112149942421)) (lf 1139548161054703804)) (node (node (lf 729113) (lf 15436021862) (lf 729113) (lf 729113)) (node (lf 105015911276715) (lf 7010483402019495477262) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 972874282441506864) (lf 53332690034775) (lf 53332690034775)) (lf 3326241)) (node (node (lf 123705863954585) (lf 918828887084285996) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624713411) (lf 1153018271562596372) (lf 13624713411) (lf 13624713411)) (lf 131407143297191) (lf 3473755))) (node (node (node (lf 1138699) (lf 116558836432926) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 1135009369001164858) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695823) (lf 1153009475872096282) (lf 1695823) (lf 1695823)) (lf 2056439)) (node (node (lf 792721505079378060) (lf 12482986042) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3959873587) (lf 720652912501719052) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 140748226543648) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249059068)) (node (node (lf 102265185853586) (lf 7600842271570151194654) (lf 102265185853586) (lf 102265185853586)) (node (lf 103916399665325) (lf 792711606051405838) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364418639) (lf 1044938474622943292) (lf 69825364418639) (lf 69825364418639)) (lf 3522863)) (node (node (lf 801734203301724323) (lf 954858784151748654) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 14295867589) (lf 1044916484390502420) (lf 14295867589) (lf 14295867589)) (lf 909411) (lf 3424615)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 963865985822670894) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646665) (lf 8560009908611962896406) (lf 1646665) (lf 1646665)) (lf 8389500973)) (node (node (lf 95117487743115) (lf 11543707692) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707655931444491223180) (lf 9298167936022699835476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434569) (lf 6493992592248802672672) (lf 62127843434569) (lf 62127843434569)) (lf 8121147495)) (node (node (lf 10182981059645284720644) (lf 13825343566) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1098977826827436180) (lf 1153049057351761932) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622509781) (lf 1153025969352065062) (lf 123709622509781) (lf 123709622509781)) (lf 3293453)) (node (node (lf 52231030431771) (lf 7822347315643144585246) (lf 52231030431771) (lf 52231030431771)) (node (lf 34638576148511) (lf 6124994653782087483412) (lf 34638576148511) (lf 34638576148511)) (node (lf 17181712600) (lf 108857960038470) (lf 17181712600) (lf 17181712600)) (lf 3195205))) (node (node (node (lf 1351813) (lf 3473791) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 918836583665713206) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 8560081966206000955414) (lf 15638143177) (lf 15638143177)) (lf 8523735087)) (node (node (lf 113809185431691) (lf 102266661453876) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015240155303) (lf 140754334122032) (lf 105015240155303) (lf 105015240155303)) (node (lf 14295916691) (lf 792721500716531744) (lf 14295916691) (lf 14295916691)) (lf 1007675)) (node (node (lf 963853893275631750) (lf 139652339056726) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 991257) (lf 7305586271203111387150) (lf 991257) (lf 991257)) (node (lf 6510305357) (lf 7969849220534656024624) (lf 6510305357) (lf 6510305357)) (lf 3277079)) (node (node (lf 720663361889681550) (lf 7527055302971760164908) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 516157) (lf 720657310548230164) (lf 516157) (lf 516157)) (lf 129757942939812) (lf 3211601))) (node (node (node (lf 79791760605869320014184452) (lf 1106040) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 126450683035702) (lf 11745452171) (lf 11745452171)) (node (lf 5436448837) (lf 140747555340310) (lf 5436448837) (lf 5436448837)) (lf 958547)) (node (node (lf 2214731789) (lf 14362001462) (lf 2214731789) (lf 2214731789)) (node (lf 7583703085) (lf 5903633720499123699724) (lf 7583703085) (lf 7583703085)) (node (lf 134704470204565) (lf 882793494203629600) (lf 134704470204565) (lf 134704470204565)) (lf 14093884496544902398014)) (node (node (lf 10805780629) (lf 17046683760) (lf 10805780629) (lf 10805780629)) (node (lf 9224218816401005428890) (lf 8560009904213916385294) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690001999) (lf 972874282844225584) (lf 53332690001999) (lf 53332690001999)) (lf 3260709)) (node (node (lf 123156108132504) (lf 918828888023990316) (lf 123156108132504) (lf 123156108132504)) (node (lf 14161633475) (lf 1153024868632461332) (lf 14161633475) (lf 14161633475)) (lf 1908841) (lf 3195229))) (node (node (node (lf 9597722763) (lf 126454441230366) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 9298086866831360507980) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784527) (lf 792718203121172506) (lf 52232238784527) (lf 52232238784527)) (lf 1728691)) (node (node (lf 5570207763) (lf 138550948364346) (lf 5570207763) (lf 5570207763)) (node (lf 12148170915) (lf 8560027917512914272268) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 1153018272636338212) (lf 119311441748119) (lf 119311441748119)) (lf 17249042656)) (node (node (lf 1302559) (lf 7527082316872943042590) (lf 1302559) (lf 1302559)) (node (lf 103916332548268) (lf 846754801579950094) (lf 103916332548268) (lf 103916332548268)) (node (lf 105784551419033653416149022) (lf 140750105591868) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3309881)) (node (node (lf 10773132748219717271556) (lf 95665565122606) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 56630151028807) (lf 6051225692985136201750) (lf 56630151028807) (lf 56630151028807)) (lf 614443) (lf 3260777))))) (node (node (node (node (node (lf 548869) (lf 3506539) (lf 548869) (lf 548869)) (node (lf 99517413531813) (lf 918829989548884014) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768226848774) (lf 7969687076654419230742) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1941675)) (node (node (lf 11476787339) (lf 95669054717996) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 1135019264605634636) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644899552838074382) (lf 8560136011600552755226) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8121131061)) (node (node (lf 14161191059) (lf 13690945612) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 7231916387398939181068) (lf 1482805) (lf 1482805)) (node (lf 972895731106496662) (lf 6936768496512700645414) (lf 972895731106496662) (lf 972895731106496662)) (lf 3383707)) (node (node (lf 18144022421519) (lf 954849988058726430) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564735) (lf 882783598598979598) (lf 1564735) (lf 1564735)) (node (lf 6510338137) (lf 140750239694910) (lf 6510338137) (lf 6510338137)) (lf 3506491))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 963869282075590708) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416069) (lf 8560027923010472411158) (lf 5436416069) (lf 5436416069)) (lf 16980484301)) (node (node (lf 7527046280383705464964) (lf 102266258800686) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994343) (lf 1135030259721961562) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843418129) (lf 6494001599448057430048) (lf 62127843418129) (lf 62127843418129)) (lf 7986798679)) (node (node (lf 954862087049461892) (lf 14227816532) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3691307031) (lf 7231790287708884205582) (lf 3691307031) (lf 3691307031)) (node (lf 123709622493385) (lf 140748629196838) (lf 123709622493385) (lf 123709622493385)) (lf 3260687)) (node (node (lf 86441664369572614550798350) (lf 7896161313535881281566) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 34638307647519) (lf 675621314274443284) (lf 34638307647519) (lf 34638307647519)) (node (lf 140752589619360) (lf 140750776680518) (lf 140752589619360) (lf 140752589619360)) (lf 3211591))) (node (node (node (lf 581639) (lf 442375) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 954876376337989686) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 7969840199041750106134) (lf 6107553867) (lf 6107553867)) (lf 17114718415)) (node (node (lf 113811198828687) (lf 12080332852) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015105872015) (lf 5460875833932270125068) (lf 105015105872015) (lf 105015105872015)) (node (lf 5704933397) (lf 7305757417884556427296) (lf 5704933397) (lf 5704933397)) (lf 14020088513050675347516)) (node (node (lf 2214797335) (lf 16912449626) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550600218) (lf 6493947546356924235790) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510256205) (lf 882802290296651824) (lf 6510256205) (lf 6510256205)) (lf 3244315)) (node (node (lf 1318945) (lf 783720901215895596) (lf 1318945) (lf 1318945)) (node (lf 499745) (lf 6936768486617095995412) (lf 499745) (lf 499745)) (lf 108203214782563847118798918) (lf 3490135))) (node (node (node (lf 1253521) (lf 8053506055) (lf 1253521) (lf 1253521)) (node (lf 33538393350181) (lf 7600977394952135344186) (lf 33538393350181) (lf 33538393350181)) (node (lf 112713566560397) (lf 6493974574551758274586) (lf 112713566560397) (lf 112713566560397)) (lf 811059)) (node (node (lf 5436219409) (lf 983094) (lf 5436219409) (lf 5436219409)) (node (lf 797232803100295312) (lf 1153003977374351372) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1098995421161226388) (lf 972865486348484640) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141304358887615)) (node (node (lf 10404368998033136959498) (lf 6862963501421172195358) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8389107771) (lf 7305658328797149446158) (lf 8389107771) (lf 8389107771)) (node (lf 69825498701855) (lf 7305766440476973973564) (lf 69825498701855) (lf 69825498701855)) (lf 3309863)) (node (node (lf 2617548835) (lf 954857687056285740) (lf 2617548835) (lf 2617548835)) (node (lf 11953868501719538221060) (lf 7969876226739257507860) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13282196222757367775272) (lf 3244383)))) (node (node (node (node (lf 155659) (lf 3441009) (lf 155659) (lf 155659)) (node (lf 6641602578041397330052) (lf 927837186790375470) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044291) (lf 6493974572352735019030) (lf 127008023044291) (lf 127008023044291)) (lf 1663147)) (node (node (lf 7453250302387237781643) (lf 112161729380396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 113257214591054) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813011087502) (lf 1153025968546758682) (lf 113813011087502) (lf 113813011087502)) (lf 16980549845)) (node (node (lf 12013756563) (lf 138552156323916) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995749) (lf 1153018271025725452) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777753) (lf 8560081975002093977638) (lf 1777753) (lf 1777753)) (lf 3260681)) (node (node (lf 52229017165839) (lf 7600896314765679738910) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341883) (lf 140747018469390) (lf 8523341883) (lf 8523341883)) (node (lf 53332690018337) (lf 140750239809598) (lf 53332690018337) (lf 53332690018337)) (lf 3375425))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 335911) (lf 8265060178308352278580) (lf 335911) (lf 335911)) (node (lf 7047094345) (lf 747680006884605974) (lf 7047094345) (lf 7047094345)) (lf 8523751535)) (node (node (lf 43432789811215) (lf 11677679662) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637770711055) (lf 1135033558257041510) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553310987325458780586000) (lf 747685505382268960) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17114783959)) (node (node (lf 84022336846697872777953286) (lf 14228062292) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421737) (lf 5682272792713718054926) (lf 3691421737) (lf 3691421737)) (node (lf 977398781112287384) (lf 846773492338098224) (lf 977398781112287384) (lf 977398781112287384)) (lf 3227925)) (node (node (lf 88521357582479) (lf 1008893184392773662) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551866543) (lf 8559982885914686996500) (lf 140200551866543) (lf 140200551866543)) (node (lf 16443580613) (lf 140751984590928) (lf 16443580613) (lf 16443580613)) (lf 3342663))) (node (node (node (lf 1630343) (lf 14227767301) (lf 1630343) (lf 1630343)) (node (lf 3959808043) (lf 963886874261880886) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 855766397941694486) (lf 13758980235) (lf 13758980235)) (lf 13577312605488510992464)) (node (node (lf 7600842271574581174406) (lf 12080578612) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715651726) (lf 1152999579327774732) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5704818709) (lf 1153024869437767712) (lf 5704818709) (lf 5704818709)) (lf 9445872513900345131196)) (node (node (lf 204821) (lf 138553498501216) (lf 204821) (lf 204821)) (node (lf 105016045559963) (lf 1153006176531857422) (lf 105016045559963) (lf 105016045559963)) (node (lf 1567305452923551820) (lf 891809489551409200) (lf 1567305452923551820) (lf 1567305452923551820)) (lf 3211553)) (node (node (lf 6509830169) (lf 7527082324569524437036) (lf 6509830169) (lf 6509830169)) (node (lf 1597507) (lf 792714903646765076) (lf 1597507) (lf 1597507)) (lf 135805324288199) (lf 3342681))) (node (node (node (lf 1646745) (lf 102265185058846) (lf 1646745) (lf 1646745)) (node (lf 90671650296583557193433100) (lf 102262098313274) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 129756131049612) (lf 7969714100451206758426) (lf 129756131049612) (lf 129756131049612)) (lf 2056437)) (node (node (lf 10805715085) (lf 113262180548666) (lf 10805715085) (lf 10805715085)) (node (lf 97318323159184) (lf 6936696424625011425292) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232775720983) (lf 972865486751203360) (lf 52232775720983) (lf 52232775720983)) (lf 1153061709118554302)) (node (node (lf 102815008776331) (lf 9297933719155262193694) (lf 102815008776331) (lf 102815008776331)) (node (lf 8389107765) (lf 7010555459613533536270) (lf 8389107765) (lf 8389107765)) (node (lf 69825364451407) (lf 891816085681651772) (lf 69825364451407) (lf 69825364451407)) (lf 3359023)) (node (node (lf 11476983971) (lf 1135001672419770412) (lf 11476983971) (lf 11476983971)) (node (lf 14295802051) (lf 81370169344020) (lf 14295802051) (lf 14295802051)) (lf 893027) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 954858786567913518) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 720658409120333846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584194637)) (node (node (lf 81000834017446539126980612) (lf 11543461932) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884109) (lf 1008922871206723668) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071970524325265550) (lf 1044919782925385754) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16443416757)) (node (node (lf 10182836929063844724740) (lf 13825163342) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846776247694688404) (lf 1153029266142167052) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103971162662587912732344344) (lf 1153024869840420902) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3195149)) (node (node (lf 52228882915351) (lf 8265060166213724373022) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341871) (lf 1153049057485979662) (lf 8523341871) (lf 8523341871)) (node (lf 6510223393) (lf 1044942872669454404) (lf 6510223393) (lf 6510223393)) (lf 3522881))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (node (lf 401449) (lf 98963563429940) (lf 401449) (lf 401449)) (node (lf 15638012103) (lf 7231916392896497319958) (lf 15638012103) (lf 15638012103)) (lf 7449927759)) (node (node (lf 81605370723237347941498886) (lf 138550143057966) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122137102) (lf 140754333990944) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107619411) (lf 7010555469509138186272) (lf 6107619411) (lf 6107619411)) (lf 1024123)) (node (node (lf 118208171532435) (lf 123159664394326) (lf 118208171532435) (lf 118208171532435)) (node (lf 991287) (lf 6493929531958414721038) (lf 991287) (lf 991287)) (node (lf 6107521051) (lf 1153024870511509552) (lf 6107521051) (lf 6107521051)) (lf 3162391)) (node (node (lf 105014032031895) (lf 1035914783767707678) (lf 105014032031895) (lf 105014032031895)) (node (lf 139650796044462) (lf 7231844334202947633172) (lf 139650796044462) (lf 139650796044462)) (node (lf 16443285669) (lf 140751984640088) (lf 16443285669) (lf 16443285669)) (lf 3457359))) (node (node (node (lf 335897) (lf 15435874309) (lf 335897) (lf 335897)) (node (lf 11611234443) (lf 1135023662652096566) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 1153025968278323222) (lf 1679437) (lf 1679437)) (lf 13577312604388730732592)) (node (node (lf 2214731791) (lf 13690830902) (lf 2214731791) (lf 2214731791)) (node (lf 3288719405) (lf 7231790286609372577804) (lf 3288719405) (lf 3288719405)) (node (lf 134704738771141) (lf 8560145022098342395936) (lf 134704738771141) (lf 134704738771141)) (lf 2089087)) (node (node (lf 10268893333) (lf 138553901154406) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029098) (lf 7231844330904412749838) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690034767) (lf 96763332132912) (lf 53332690034767) (lf 53332690034767)) (lf 3178789)) (node (node (lf 123705863954577) (lf 927836086473244716) (lf 123705863954577) (lf 123705863954577)) (node (lf 14161584323) (lf 7010609506107596963860) (lf 14161584323) (lf 14161584323)) (lf 1108016365787996358) (lf 3490139))) (node (node (node (lf 1006739467) (lf 117658348077086) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 1135009369001230394) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523139599) (lf 6936768489915630878746) (lf 44535523139599) (lf 44535523139599)) (lf 2023635)) (node (node (lf 1204243) (lf 126456320278586) (lf 1204243) (lf 1204243)) (node (lf 3959840803) (lf 8560009903114404757516) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151126) (lf 1153049058693939232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304291885280)) (node (node (lf 102265185853578) (lf 7822203200455068467230) (lf 102265185853578) (lf 102265185853578)) (node (lf 139100906021045) (lf 8560081961807954444302) (lf 139100906021045) (lf 139100906021045)) (node (lf 52232641437727) (lf 140750105477180) (lf 52232641437727) (lf 52232641437727)) (lf 3424567)) (node (node (lf 1351717) (lf 963865983540707374) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 140747421237268) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 909387) (lf 3457383)))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 783718705347707014) (lf 95665028546606) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4899528773) (lf 1153009475603660822) (lf 4899528773) (lf 4899528773)) (lf 7315497005)) (node (node (lf 112711552835723) (lf 138550008840236) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488486540) (lf 1035944470044786772) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192783) (lf 6936714450018637217824) (lf 62128917192783) (lf 62128917192783)) (lf 8121147479)) (node (node (lf 117110136283283) (lf 13825409102) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 5534689832924518449166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441764553) (lf 891803991993270310) (lf 119311441764553) (lf 119311441764553)) (lf 3326221)) (node (node (lf 34636696838159) (lf 927828390697353246) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705591) (lf 6493929535256949604372) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101264032) (lf 1044943972181082182) (lf 15101264032) (lf 15101264032)) (lf 3227973))) (node (node (node (lf 1613957) (lf 3506559) (lf 1613957) (lf 1613957)) (node (lf 15637749927) (lf 954865381221548086) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 1153018271696814102) (lf 1663051) (lf 1663051)) (lf 7449731119)) (node (node (lf 96217938927759) (lf 112162266251316) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524477583) (lf 140754334220348) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134467) (lf 7969786161343779700768) (lf 14430134467) (lf 14430134467)) (lf 2072827)) (node (node (lf 963857191877664902) (lf 15033172058) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11511308763640348606488) (lf 675618014800035854) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 8389402715) (lf 855780692532379696) (lf 8389402715) (lf 8389402715)) (lf 3293463)) (node (node (lf 855771900802187414) (lf 7600842279266732589100) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 516145) (lf 8560009907512451268628) (lf 516145) (lf 516145)) (lf 134155989450916) (lf 3244369))) (node (node (node (lf 1187975) (lf 16912449543) (lf 1187975) (lf 1187975)) (node (lf 12550758563) (lf 8053801014) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 972859989193064470) (lf 44535388872717) (lf 44535388872717)) (lf 958515)) (node (node (lf 3288473613) (lf 737334) (lf 3288473613) (lf 3288473613)) (node (lf 7583703081) (lf 6051207673089068548108) (lf 7583703081) (lf 7583703081)) (node (lf 1098997070630109380) (lf 8560172043696106668064) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 14093884496544365527102)) (node (node (lf 14563877013) (lf 16912449656) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 1153009475066789902) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701911) (lf 1153040263674527792) (lf 69825498701911) (lf 69825498701911)) (lf 3309861)) (node (node (lf 123156108132496) (lf 918828889500385324) (lf 123156108132496) (lf 123156108132496)) (node (lf 945866985711370435) (lf 855765298430066708) (lf 945866985711370435) (lf 945866985711370435)) (lf 66528037642343) (lf 3244381))) (node (node (node (lf 10403029131) (lf 10604118046) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059301) (lf 954875277229064268) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232104501263) (lf 8560081968405024210970) (lf 52232104501263) (lf 52232104501263)) (lf 1126035163149123762)) (node (node (lf 1812127763) (lf 139650460008506) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 1153011673955860492) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 1153024869706203172) (lf 135804250415303) (lf 135804250415303)) (lf 3162371)) (node (node (lf 18144022454295) (lf 7600869293167915466782) (lf 18144022454295) (lf 18144022454295)) (node (lf 1135011022429913260) (lf 8560136005003482988558) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 105785658228184424664186910) (lf 1153049060572987452) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3359035)) (node (node (lf 10773132750418941878276) (lf 1135002771930923054) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 56630687948871) (lf 6493947550754970746902) (lf 56630687948871) (lf 56630687948871)) (lf 109412288176133264657432618) (lf 3309929))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 11611218085) (lf 9371864819434403758126) (lf 11611218085) (lf 11611218085)) (node (lf 127007486189767) (lf 693636812295585814) (lf 127007486189767) (lf 127007486189767)) (lf 1958091)) (node (node (lf 13624270987) (lf 98967589650476) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577765) (lf 9298167931624653324364) (lf 130304007577765) (lf 130304007577765)) (node (lf 113813078204559) (lf 1153024869035114522) (lf 113813078204559) (lf 113813078204559)) (lf 8389566549)) (node (node (lf 10403111059) (lf 123158993305676) (lf 10403111059) (lf 10403111059)) (node (lf 4094074917) (lf 7305703363693911605260) (lf 4094074917) (lf 4094074917)) (node (lf 1108004270019068054) (lf 7305703377987562766374) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3178761)) (node (node (lf 34636831121431) (lf 1035914782559354910) (lf 34636831121431) (lf 34636831121431)) (node (lf 4228341815) (lf 891790797853736974) (lf 4228341815) (lf 4228341815)) (node (lf 6510338129) (lf 972881979425620030) (lf 6510338129) (lf 6510338129)) (lf 3522875))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 98962086740020) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 6494001593950499291158) (lf 5973286981) (lf 5973286981)) (lf 16980484269)) (node (node (lf 918828891447050372) (lf 112161863598126) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189316623) (lf 1144037459110920282) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192777) (lf 6936723457217891975200) (lf 62128917192777) (lf 62128917192777)) (lf 7986798647)) (node (node (lf 954862087250813060) (lf 123159530176596) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638307581975) (lf 666610815545278478) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493337) (lf 7010609521500759752752) (lf 123709622493337) (lf 123709622493337)) (lf 3326223)) (node (node (lf 88521357615255) (lf 954849990474891294) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216672815) (lf 8559964871516177481748) (lf 69823216672815) (lf 69823216672815)) (node (lf 843875) (lf 1153049061244076102) (lf 843875) (lf 843875)) (lf 3227975))) (node (node (node (lf 1171591) (lf 1105974) (lf 1171591) (lf 1171591)) (node (lf 3154485291) (lf 113257214492726) (lf 3154485291) (lf 3154485291)) (node (lf 5302214667) (lf 846759199626461206) (lf 5302214667) (lf 5302214667)) (lf 17114718383)) (node (node (lf 6420178585566483398790) (lf 123157382692916) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7010555477762724118670) (lf 5903597691702104670220) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973385285) (lf 846764696245076000) (lf 5973385285) (lf 5973385285)) (lf 141304224719037)) (node (node (lf 204823) (lf 17046683738) (lf 204823) (lf 204823)) (node (lf 94905178124557991190806554) (lf 7010456380421731205134) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389402709) (lf 8560172052492199690288) (lf 8389402709) (lf 8389402709)) (lf 3277083)) (node (node (lf 2214846489) (lf 9297942734051098345516) (lf 2214846489) (lf 2214846489)) (node (lf 4094042145) (lf 7010555462912068419604) (lf 4094042145) (lf 4094042145)) (lf 108203214782563847118798886) (lf 3178841))) (node (node (node (lf 1384593) (lf 94568603549726) (lf 1384593) (lf 1384593)) (node (lf 26941055082509) (lf 9371864826031473524794) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 6936696432321592819738) (lf 130305886822541) (lf 130305886822541)) (lf 679987)) (node (node (lf 9731956877) (lf 16912449590) (lf 9731956877) (lf 9731956877)) (node (lf 97318457409704) (lf 6493947545257412608012) (lf 97318457409704) (lf 97318457409704)) (node (lf 1098997070629994644) (lf 87967239110688) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1153061709118619886)) (node (node (lf 10404369013426501148690) (lf 8486276979910565527582) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723570860085) (lf 747675609777618958) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909938767) (lf 855787288662622268) (lf 52232909938767) (lf 52232909938767)) (lf 3375405)) (node (node (lf 11208532131) (lf 963864885774172204) (lf 11208532131) (lf 11208532131)) (node (lf 11953868503918762827780) (lf 882786897133862932) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 15638257833) (lf 3277151)))) (node (node (node (node (lf 286731) (lf 3457393) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 8486430111093989425198) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 6936696430122569564182) (lf 127008023109831) (lf 127008023109831)) (lf 1126030764565676202)) (node (node (lf 1155085) (lf 113261241024556) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 9371954909019137376334) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071970524325265550) (lf 84668704227354) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16980549813)) (node (node (lf 14161240211) (lf 139651667968076) (lf 14161240211) (lf 14161240211)) (node (lf 103915996995733) (lf 7010609501709550452748) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287348821) (lf 1153018272770555942) (lf 53332287348821) (lf 53332287348821)) (lf 3293449)) (node (node (lf 52231030448159) (lf 8264979101420431556638) (lf 52231030448159) (lf 52231030448159)) (node (lf 4228309039) (lf 972855591146553358) (lf 4228309039) (lf 4228309039)) (node (lf 53332689952801) (lf 891820483728162884) (lf 53332689952801) (lf 53332689952801)) (lf 3408193))) (node (node (node (lf 106501) (lf 3473789) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 927840487338524724) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 1153012774138593302) (lf 7047159881) (lf 7047159881)) (lf 7584211023)) (node (node (lf 43433863667727) (lf 123156980039726) (lf 43433863667727) (lf 43433863667727)) (node (lf 91276186993368266130636814) (lf 140754333827084) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 101553901350691461298487312) (lf 8560036935707285307424) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16577781975)) (node (node (lf 84023517438318590189256710) (lf 138552693194836) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120623157) (lf 5903633721598635327502) (lf 8120623157) (lf 8120623157)) (node (lf 1008925627905540248) (lf 7969840213335401267248) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3277077)) (node (node (lf 105014166282391) (lf 86869472395294) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866527) (lf 6051252713483388846100) (lf 140200551866527) (lf 140200551866527)) (node (lf 16443580581) (lf 127550328914000) (lf 16443580581) (lf 16443580581)) (lf 3391821))) (node (node (node (lf 204817) (lf 14227767303) (lf 204817) (lf 204817)) (node (lf 11745468587) (lf 1035944469373550646) (lf 11745468587) (lf 11745468587)) (node (lf 13893198019) (lf 7969849206241004863510) (lf 13893198019) (lf 13893198019)) (lf 13577312605488510992432)) (node (node (lf 7600842271574514024582) (lf 138550545711156) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781505959783715618958) (lf 5903624713299868942348) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307530437) (lf 855771895499833376) (lf 119311307530437) (lf 119311307530437)) (lf 1153060609606975676)) (node (node (lf 5972893717) (lf 139653010145376) (lf 5972893717) (lf 5972893717)) (node (lf 103916399648923) (lf 6493974567954688507918) (lf 103916399648923) (lf 103916399648923)) (node (lf 1567320846489043020) (lf 8560181059691454447664) (lf 1567320846489043020) (lf 1567320846489043020)) (lf 3244321)) (node (node (lf 6509830161) (lf 7600869300864496861228) (lf 6509830161) (lf 6509830161)) (node (lf 4765294659) (lf 792714904586289172) (lf 4765294659) (lf 4765294659)) (lf 135805324288167) (lf 3359067))) (node (node (node (lf 1646761) (lf 112160789856286) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307651620) (lf 1135009369000984634) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062962225558880396) (lf 720660609083113498) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2007251)) (node (node (lf 11879456909) (lf 116560715481146) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 7231844329804901122060) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1153040262600785952) (lf 48934106488855) (lf 48934106488855)) (lf 1148555360443678910)) (node (node (lf 837756402512576650) (lf 6641611579735509680158) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8389107757) (lf 7305703364793423233038) (lf 8389107757) (lf 8389107757)) (node (lf 52232909873183) (lf 1153030368875036732) (lf 52232909873183) (lf 52232909873183)) (lf 3408175)) (node (node (lf 12013854883) (lf 918829986595913774) (lf 12013854883) (lf 12013854883)) (node (lf 13758963909) (lf 1044916484390387732) (lf 13758963909) (lf 13758963909)) (lf 1007725) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3391859) (lf 548899) (lf 548899)) (node (lf 88859811120685952419553286) (lf 963865983809404974) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466157489772093574) (lf 7969714098252183502870) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7584194605)) (node (node (lf 9887797121270128132100) (lf 126455380754476) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 6936768500368374268044) (lf 116556286345300) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412365) (lf 140747823890458) (lf 53331750412365) (lf 53331750412365)) (lf 2023543)) (node (node (lf 10182981044251920580612) (lf 123159127523406) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1098981675319574692) (lf 140746884251660) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103972048106303450790821912) (lf 855775194034716710) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3244301)) (node (node (lf 34636696870927) (lf 918821192918990878) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341855) (lf 5903633724897170210836) (lf 8523341855) (lf 8523341855)) (node (lf 53332287299617) (lf 140750642348100) (lf 53332287299617) (lf 53332287299617)) (lf 3547567))) (node (node (node (lf 1155205) (lf 3408255) (lf 1155205) (lf 1155205)) (node (lf 860201) (lf 98964100300852) (lf 860201) (lf 860201)) (node (lf 14564270277) (lf 792716003158392854) (lf 14564270277) (lf 14564270277)) (lf 7449927727)) (node (node (lf 81605370723245044590043142) (lf 139649654702126) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015240155307) (lf 1130506872374657072) (lf 105015240155307) (lf 105015240155307)) (node (lf 14430150867) (lf 7231916398394055458848) (lf 14430150867) (lf 14430150867)) (lf 1040507)) (node (node (lf 711652314142883974) (lf 14362280022) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 991285) (lf 6936651389728249266190) (lf 991285) (lf 991285)) (node (lf 104576584825607806998102042) (lf 7231979457584931782704) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3211543)) (node (node (lf 105014032031887) (lf 1134993975838375966) (lf 105014032031887) (lf 105014032031887)) (node (lf 139650796044446) (lf 7305631310497920057364) (lf 139650796044446) (lf 139650796044446)) (node (lf 134156258181316) (lf 1153049062452035672) (lf 134156258181316) (lf 134156258181316)) (lf 3490127))) (node (node (node (lf 598041) (lf 1089656) (lf 598041) (lf 598041)) (node (lf 11745452195) (lf 1008923970718318646) (lf 11745452195) (lf 11745452195)) (node (lf 5436448843) (lf 82469680971798) (lf 5436448843) (lf 5436448843)) (lf 974965)) (node (node (lf 3288473615) (lf 13825065014) (lf 3288473615) (lf 3288473615)) (node (lf 62125695688749) (lf 666609716973174796) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307415701) (lf 1153025968949411872) (lf 119311307415701) (lf 119311307415701)) (lf 14093884496544902529118)) (node (node (lf 10805780631) (lf 983152) (lf 10805780631) (lf 10805780631)) (node (lf 9224227824150620029082) (lf 720654011073822734) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701915) (lf 1044931877553176624) (lf 69825498701915) (lf 69825498701915)) (lf 3195173)) (node (node (lf 88521290481808) (lf 954857684640120876) (lf 88521290481808) (lf 88521290481808)) (node (lf 13624729795) (lf 846758099175309332) (lf 13624729795) (lf 13624729795)) (lf 1108016365787996326) (lf 3539291))) (node (node (node (lf 1812045835) (lf 10603937822) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292645) (lf 8265069198701746569292) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784583) (lf 7231916395095520575514) (lf 52232238784583) (lf 52232238784583)) (lf 2023603)) (node (node (lf 1543675923) (lf 12483166266) (lf 1543675923) (lf 1543675923)) (node (lf 3959840787) (lf 1153009474932572172) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038389123694614) (lf 6936768495413189017636) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304291885280)) (node (node (lf 102264984453258) (lf 783713204097630238) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100906021037) (lf 1153018271159943182) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418591) (lf 1153040264479834172) (lf 69825364418591) (lf 69825364418591)) (lf 3211577)) (node (node (lf 88253503491431971867082756) (lf 1035923578652377134) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 1153049057888632852) (lf 1630279) (lf 1630279)) (lf 909355) (lf 3506535)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1135002771931398190) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 6493992586751244533782) (lf 5436416071) (lf 5436416071)) (lf 2072813)) (node (node (lf 112711552868493) (lf 139649520484396) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 1035944470581657684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434513) (lf 738678305187987488) (lf 62127843434513) (lf 62127843434513)) (lf 8523800679)) (node (node (lf 117110136316053) (lf 138552290541646) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098981675319459988) (lf 5903624714399380570126) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 119311441764505) (lf 91265773994022) (lf 119311441764505) (lf 119311441764505)) (lf 3162383)) (node (node (lf 52228882882575) (lf 8265069173412979130398) (lf 52228882882575) (lf 52228882882575)) (node (lf 34638576082975) (lf 6936651393026784149524) (lf 34638576082975) (lf 34638576082975)) (node (lf 140752589619360) (lf 140750776565830) (lf 140752589619360) (lf 140752589619360)) (lf 3260741))) (node (node (node (lf 122887) (lf 3539327) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 102260621656118) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 7231970436092025864214) (lf 5302231115) (lf 5302231115)) (lf 17114718439)) (node (node (lf 113810124972175) (lf 113261777895476) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015240155279) (lf 140754334236734) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 792721501656055840) (lf 14430134419) (lf 14430134419)) (lf 2089211)) (node (node (lf 963857191810515078) (lf 15435874394) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1531963) (lf 675618015739559950) (lf 1531963) (lf 1531963)) (node (lf 6107603021) (lf 8560145030894435418160) (lf 6107603021) (lf 6107603021)) (lf 3326231)) (node (node (lf 855771900802187406) (lf 7895990184446622285868) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 516129) (lf 6493992585651732906004) (lf 516129) (lf 516129)) (lf 134156257886372) (lf 3260753))) (node (node (node (lf 1253511) (lf 95665565057029) (lf 1253511) (lf 1253511)) (node (lf 12550758539) (lf 126451891093558) (lf 12550758539) (lf 12550758539)) (node (lf 5436448781) (lf 1044917583902130198) (lf 5436448781) (lf 5436448781)) (lf 974947)) (node (node (lf 5435957261) (lf 15033172022) (lf 5435957261) (lf 5435957261)) (node (lf 7583703057) (lf 6493929530858903093260) (lf 7583703057) (lf 7583703057)) (node (lf 972894631594852500) (lf 891800692518862880) (lf 972894631594852500) (lf 972894631594852500)) (lf 115457101795695841518534718)) (node (node (lf 14563942553) (lf 17046683768) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 8560027918612425900046) (lf 1548349) (lf 1548349)) (node (lf 53332690001951) (lf 1044931877553291312) (lf 53332690001951) (lf 53332690001951)) (lf 3162407)) (node (node (lf 1008894837821472912) (lf 918828890037256236) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1613893) (lf 8560145015501272629268) (lf 1613893) (lf 1613893)) (lf 62129454243913) (lf 3277149))) (node (node (node (lf 11476770955) (lf 10604183582) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 8265096220299510841420) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 1153018271965249562) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2007157)) (node (node (lf 10134659219) (lf 113263388508236) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1153012773467504652) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 8560172045895129923620) (lf 119311441649815) (lf 119311441649815)) (lf 3416479)) (node (node (lf 18144022454287) (lf 810734800385507358) (lf 18144022454287) (lf 18144022454287)) (node (lf 138551150198964) (lf 1153024868229808142) (lf 138551150198964) (lf 138551150198964)) (node (lf 105785658228184424664121374) (lf 891817186132803646) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3391803)) (node (node (lf 11342749859) (lf 7527109347266800336942) (lf 11342749859) (lf 11342749859)) (node (lf 98530627489893313900199942) (lf 6936669408524805292054) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1958125) (lf 3359083))))) (node (node (node (node (node (lf 286727) (lf 3375473) (lf 286727) (lf 286727)) (node (lf 12148088997) (lf 7822347324439237607470) (lf 12148088997) (lf 12148088997)) (node (lf 118211393151171) (lf 8559982887014198624278) (lf 118211393151171) (lf 118211393151171)) (lf 1958059)) (node (node (lf 11476885643) (lf 11543167020) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511117) (lf 7896161339924160348238) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405532684431) (lf 7969849208440028119066) (lf 131405532684431) (lf 131405532684431)) (lf 8389566517)) (node (node (lf 12013723795) (lf 13691125836) (lf 12013723795) (lf 12013723795)) (node (lf 4094074901) (lf 792710505600253964) (lf 4094074901) (lf 4094074901)) (node (lf 1108004270018969750) (lf 792724799251415078) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3211529)) (node (node (lf 52229017165847) (lf 86869472100382) (lf 52229017165847) (lf 52229017165847)) (node (lf 4228341807) (lf 1153030365788028942) (lf 4228341807) (lf 4228341807)) (node (lf 6510338081) (lf 1153040264614051902) (lf 6510338081) (lf 6510338081)) (lf 3277117))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 1144013269854765108) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 6936723451720333836310) (lf 7047028805) (lf 7047028805)) (lf 15906480301)) (node (node (lf 918828891648401540) (lf 113261375242286) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637904994319) (lf 138546787516506) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192721) (lf 7305658338692754096160) (lf 62128917192721) (lf 62128917192721)) (lf 7986667575)) (node (node (lf 1237015) (lf 126458065109076) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 666610816484802574) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008925627905638600) (lf 7231970450385677025328) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3178773)) (node (node (lf 88521357615247) (lf 8265105202209998159902) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216672799) (lf 6493947549655459119124) (lf 69823216672799) (lf 69823216672799)) (node (lf 15906709701) (lf 118753564754000) (lf 15906709701) (lf 15906709701)) (lf 3260743))) (node (node (node (lf 1237127) (lf 13690830855) (lf 1237127) (lf 1237127)) (node (lf 3020251171) (lf 113257751363638) (lf 3020251171) (lf 3020251171)) (node (lf 13893214411) (lf 8560136009401529499670) (lf 13893214411) (lf 13893214411)) (lf 16040714415)) (node (node (lf 7600770206283894702214) (lf 126455917625396) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959783715651750) (lf 6493893502061884063756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973385237) (lf 846764697184600096) (lf 5973385237) (lf 5973385237)) (lf 141304224653501)) (node (node (lf 5972893719) (lf 15033303136) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559987) (lf 693632414249074702) (lf 105016045559987) (lf 105016045559987)) (node (lf 8389402701) (lf 1153029268558086192) (lf 8389402701) (lf 8389402701)) (lf 3408159)) (node (node (lf 2214846481) (lf 810742494550982700) (lf 2214846481) (lf 2214846481)) (node (lf 401441) (lf 7231916391796985692180) (lf 401441) (lf 401441)) (lf 108203214782563297027211302) (lf 3211609))) (node (node (node (lf 1646737) (lf 98966650126366) (lf 1646737) (lf 1646737)) (node (lf 33538393350157) (lf 954865383100809274) (lf 33538393350157) (lf 33538393350157)) (node (lf 129756131049668) (lf 7010483408616565243930) (lf 129756131049668) (lf 129756131049668)) (lf 111830139851395718072385586)) (node (node (lf 10805715087) (lf 17046683702) (lf 10805715087) (lf 10805715087)) (node (lf 97318457409680) (lf 693631314737446924) (lf 97318457409680) (lf 97318457409680)) (node (lf 1761367) (lf 1044923081460154400) (lf 1761367) (lf 1761367)) (lf 9445881521099734106302)) (node (node (lf 10404369013426501148682) (lf 774706004842872862) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 68723570860077) (lf 1153012773601722382) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451415) (lf 1153025970828460092) (lf 69825364451415) (lf 69825364451415)) (lf 3391789)) (node (node (lf 11476967587) (lf 963864886311043116) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 891794095449096212) (lf 117111747289283) (lf 117111747289283)) (lf 128108541313192) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3482023) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 927837188803641390) (lf 56628540203047) (lf 56628540203047)) (node (lf 7896134315035445444742) (lf 7010483406417541988374) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1941613)) (node (node (lf 9887652990688889487364) (lf 116559775957036) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304812884133) (lf 1135020364117442638) (lf 130304812884133) (lf 130304812884133)) (node (lf 130855776895118) (lf 140747823775770) (lf 130855776895118) (lf 130855776895118)) (lf 2007253)) (node (node (lf 7748434236364146507923) (lf 116562057658446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 846753701128798220) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 7231970444888118886438) (lf 66526426882133) (lf 66526426882133)) (lf 3326217)) (node (node (lf 17044242358287) (lf 9297996769550045495326) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341879) (lf 1044913185855619086) (lf 8523341879) (lf 8523341879)) (node (lf 6510288977) (lf 8560181070686570725444) (lf 6510288977) (lf 6510288977)) (lf 3440961))) (node (node (node (lf 172037) (lf 3539325) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 954862084565925940) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 6936768487716607623190) (lf 13490512069) (lf 13490512069)) (lf 7584210991)) (node (node (lf 81604190059559036492267526) (lf 11677859886) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169894) (lf 1130506870629826582) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901350691461298454544) (lf 1153012774809681952) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8121032793)) (node (node (lf 84023517546404981246148614) (lf 139652204838996) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 450601) (lf 6051207674188580175886) (lf 450601) (lf 450601)) (node (lf 1008925627771322520) (lf 846773493277622320) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3293461)) (node (node (lf 105014166282383) (lf 1144001175227154462) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551768223) (lf 6493974571253223391252) (lf 140200551768223) (lf 140200551768223)) (node (lf 15637979301) (lf 17180639312) (lf 15637979301) (lf 15637979301)) (lf 3359055))) (node (node (node (lf 335889) (lf 14362001413) (lf 335889) (lf 335889)) (node (lf 11611234467) (lf 116555749425206) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 855766398881218582) (lf 13893197963) (lf 13893197963)) (lf 13577312605488510795824)) (node (node (lf 1187857) (lf 139650057355316) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 6051198665889813790732) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530389) (lf 7969849211738563002400) (lf 119311307530389) (lf 119311307530389)) (lf 1153060609606910140)) (node (node (lf 270361) (lf 15435956326) (lf 270361) (lf 270361)) (node (lf 103916399583387) (lf 6936696425724523053070) (lf 103916399583387) (lf 103916399583387)) (node (lf 1567320846488993868) (lf 1153030368069730352) (lf 1567320846488993868) (lf 1567320846488993868)) (lf 3277089)) (node (node (lf 10625756950164884619280) (lf 810742498980167724) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13356277955) (lf 8560081965106489327636) (lf 13356277955) (lf 13356277955)) (lf 128108608413863) (lf 3391835))) (node (node (node (lf 7379454317793767374980) (lf 113260301500446) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421184014633310388236) (lf 9371954898024021098554) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 129756131000460) (lf 8560009910810986151962) (lf 129756131000460) (lf 129756131000460)) (lf 2007219)) (node (node (lf 11879587985) (lf 117660227125306) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 720652911562194956) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1044923081460269088) (lf 52232641372183) (lf 52232641372183)) (lf 141304359002337)) (node (node (lf 86871821664394) (lf 7527055295275178770462) (lf 86871821664394) (lf 86871821664394)) (node (lf 11658900734477227950124) (lf 792711605111881742) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 69825364451359) (lf 103360401899580) (lf 69825364451359) (lf 69825364451359)) (lf 3457327)) (node (node (lf 12013887651) (lf 927837185984872494) (lf 12013887651) (lf 12013887651)) (node (lf 14295834821) (lf 140747421122580) (lf 14295834821) (lf 14295834821)) (lf 892971) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 963865985285799982) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489704943750) (lf 720658410059857942) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389501005)) (node (node (lf 9887797121270329483268) (lf 11543642156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709976289488486564) (lf 1135023662652145748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434573) (lf 1153049058291286042) (lf 62127843434573) (lf 62127843434573)) (lf 8523817079)) (node (node (lf 83418980840614172431630340) (lf 126457662455886) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098981675319574676) (lf 140746884366348) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103972048137830297449857048) (lf 855775194974240806) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3260685)) (node (node (lf 52228882915343) (lf 918821193455861790) (lf 52228882915343) (lf 52228882915343)) (node (lf 34638576148527) (lf 6051207677487115059220) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345441441) (lf 8560262135479863541828) (lf 141302345441441) (lf 141302345441441)) (lf 3178821))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 1144013269855305780) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 792716004097916950) (lf 15638012101) (lf 15638012101)) (lf 8523735119)) (node (node (lf 87420906365067) (lf 12080037940) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524510351) (lf 96763667791920) (lf 97318524510351) (lf 97318524510351)) (node (lf 14295916739) (lf 7305703374689027883040) (lf 14295916739) (lf 14295916739)) (lf 1007707)) (node (node (lf 7895918115861830975622) (lf 138552827412566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120606761) (lf 7010438366023221690382) (lf 8120606761) (lf 8120606761)) (node (lf 6510305365) (lf 855780691592855600) (lf 6510305365) (lf 6510305365)) (lf 3227927)) (node (node (lf 105014031999119) (lf 6641611587432091074604) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650795946142) (lf 720657309608706068) (lf 139650795946142) (lf 139650795946142)) (node (lf 134156258181284) (lf 140753058463838) (lf 134156258181284) (lf 134156258181284)) (lf 3178833))) (node (node (node (lf 598057) (lf 983047) (lf 598057) (lf 598057)) (node (lf 12550791339) (lf 117655797940278) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921869) (lf 1044917583902015510) (lf 44535388921869) (lf 44535388921869)) (lf 958563)) (node (node (lf 5435957263) (lf 14227767350) (lf 5435957263) (lf 5435957263)) (node (lf 7583703087) (lf 8559955859918876213260) (lf 7583703087) (lf 7583703087)) (node (lf 134704738771093) (lf 882793493264105504) (lf 134704738771093) (lf 134704738771093)) (lf 14093884496544902529086)) (node (node (lf 14563877015) (lf 16912449648) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150619963546) (lf 720654012013346830) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034719) (lf 140749300170800) (lf 53332690034719) (lf 53332690034719)) (lf 3227941)) (node (node (lf 1008894837821472912) (lf 1035922479140749356) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161600707) (lf 8560136008302017871892) (lf 14161600707) (lf 14161600707)) (lf 1108016365720617126) (lf 3178845))) (node (node (node (lf 1812062219) (lf 123155906297886) (lf 1812062219) (lf 1812062219)) (node (lf 103915728511147) (lf 927853681478058060) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535523106831) (lf 792718202181648410) (lf 44535523106831) (lf 44535523106831)) (lf 2056403)) (node (node (lf 1812111379) (lf 12483231802) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 738667311011233804) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 792723699739787300) (lf 119311441748167) (lf 119311441748167)) (lf 17249059040)) (node (node (lf 837756402512576650) (lf 783713204634501150) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139100905971885) (lf 846754800640425998) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364353055) (lf 1044938474623057980) (lf 69825364353055) (lf 69825364353055)) (lf 3277113)) (node (node (lf 10773096719422698307588) (lf 95665028251694) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 47834058006599) (lf 5903651740395191353366) (lf 47834058006599) (lf 47834058006599)) (lf 811051) (lf 3539303)))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 1035920284480454790) (lf 1135002771931463726) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286983) (lf 6936714444521079078934) (lf 5973286983) (lf 5973286983)) (lf 1941709)) (node (node (lf 774698310208405636) (lf 98967723868206) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 1135023662652325972) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843418185) (lf 8560027928508030550048) (lf 62127843418185) (lf 62127843418185)) (lf 8523800663)) (node (node (lf 810731505810817156) (lf 139651802185806) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228309031) (lf 6493920524759159963662) (lf 4228309031) (lf 4228309031)) (node (lf 123709622509769) (lf 140748629082150) (lf 123709622509769) (lf 123709622509769)) (lf 3211535)) (node (node (lf 52231030431767) (lf 927828392710619166) (lf 52231030431767) (lf 52231030431767)) (node (lf 69823216705583) (lf 7010438369321756573716) (lf 69823216705583) (lf 69823216705583)) (node (lf 17181712544) (lf 972886377472131142) (lf 17181712544) (lf 17181712544)) (lf 3342661))) (node (node (node (lf 188423) (lf 10603446277) (lf 188423) (lf 188423)) (node (lf 15637749925) (lf 112158239719478) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 7305757412386998288406) (lf 6107537483) (lf 6107537483)) (lf 16040911055)) (node (node (lf 113810124955787) (lf 116560312827956) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403519221903) (lf 17181925456) (lf 131403519221903) (lf 131403519221903)) (node (lf 963886882651390098) (lf 8560081971703559094304) (lf 963886882651390098) (lf 963886882651390098)) (lf 2056379)) (node (node (lf 1253401) (lf 917594) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 1153003977508569102) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389353557) (lf 1153025970023153712) (lf 8389353557) (lf 8389353557)) (lf 3162395)) (node (node (lf 855771900802154638) (lf 783720899202629676) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4228259873) (lf 6494001592850987663380) (lf 4228259873) (lf 4228259873)) (lf 1892455) (lf 3342673))) (node (node (node (lf 1384583) (lf 98964972421172) (lf 1384583) (lf 1384583)) (node (lf 6862972516324592599178) (lf 138546787582006) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5167947789) (lf 140747555454998) (lf 5167947789) (lf 5167947789)) (lf 974931)) (node (node (lf 3288604689) (lf 15435874358) (lf 3288604689) (lf 3288604689)) (node (lf 97318524526761) (lf 6936651388628737638412) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098997070630109332) (lf 8560181050895361425440) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 141304358953199)) (node (node (lf 1269787) (lf 139654889193596) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 6494001589552452780046) (lf 4094124085) (lf 4094124085)) (node (lf 69825498701903) (lf 140749300285488) (lf 69825498701903) (lf 69825498701903)) (lf 3227943)) (node (node (lf 123156108083344) (lf 9298077842039919706156) (lf 123156108083344) (lf 123156108083344)) (node (lf 97926090784102505085681668) (lf 7305793440084505690132) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129454243881) (lf 3342685))) (node (node (node (lf 13624254603) (lf 138549069316126) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059277) (lf 9298113888429124780108) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364581849158054887438) (lf 7231970438291049119770) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 8389599349)) (node (node (lf 10403094675) (lf 116561923440716) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 6936768482219049484300) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 90166262366244) (lf 135804250415255) (lf 135804250415255)) (lf 3514795)) (node (node (lf 34636831121435) (lf 918821190502891550) (lf 34636831121435) (lf 34636831121435)) (node (lf 138551150198956) (lf 855762000834707470) (lf 138551150198956) (lf 138551150198956)) (node (lf 105785658228184424395685918) (lf 1153030369009254462) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3440955)) (node (node (lf 11611185315) (lf 7600977388355065577518) (lf 11611185315) (lf 11611185315)) (node (lf 98531217785703672605851654) (lf 7010456384819777716246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056429) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p28109 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc0914121806e048208fc037023d032602280c8819b01140664a6d806e377209bc047026d04e60238138827b011c09e413b808e04ea065c0450195031602280c4818f011406340a3806a028a053c035014d04d602381348df700dc092420b8072082a1f9c03b07e50d4e35f835286ab1afc1aa43578d7e0d5a1acc6bf06b11b3e35d86ce8d971aec36546c98d761b22133c6b314d9098e133826315f5005e37d80169da30314767c08313d7021430649c593d60b5c16c89c493d7287416989ea9d9b104c1eb867a897b097412d867b097712ec25e802a9d97340c1918c2e9d93332c1e38d329d8f009c00f84509d8b0f542084ec3810a031a536c6b70d7229b2760c3c719e13afe5c082a51a313af60ae81de906320c44854ebb888e123a75ccb7f1b0211dc6be4eb7803600740b74831925a14f44a146a58b4a18d4352820f0b891dee35988308e071c0c3bd46c38d661b0a3b4c80f0ed13ad667d830917b13ace1258e889b97092c6e54e1d84ee1832418c6c31c3a20c23d9c80f0f653ac62b386d49d5f13dc33d4ead860219ea755c24906c23a2255ec2d315793aa63b787808ed720cc3b54a85950a0162753c059150a025a752c60705313a766ec878a957b091415747f18fe220843d8471d807a208c38e80b08e13206438480588ea31efc0e787890ea11d5e257875700b12a8e1de8abc953313f40df48158f8a1cce41187328ccf20ac40a8666952f073c74e873695271f1c394c8250e512a16389870694fb14ec53e4a81952615245404a7d8a8214fc53e4a8381ea04b253fca8314fe2a1429e8a9894ff14dc29c8a7e95072a8c5418543152d3a8e0ab81348ee720843b948179042205c3334ea18e923a7e411871c9d3b20643a64713904a1c4a74dc15d01de01ba385c51700b21c2c3e447578e1220643dd417390321d5a0b8c173003e05c274cc14502a213ca272c3430faa14d226ec4dd0cda139274bc3d7079e136a74ac2ff05fa392a3eac7850f2a1f52749c6bd0d5218f43734e1f8d76387a748c0ef03b91f0641087c08f6b1fac3da4e8f8f2a1e123f9c80f0fe5388e35c839b1c453a3616982b087331ae41788399067d20c6418877b0daf1ad436b8661067d3a2e6ec88269d131ae41c28e229d0f01b41754e85871236fa741c6151c691ebe41987ae9c4f16947134e8181d2031a73fc3fb0b8539f61b682d3079139ee22384669cf310dc037473f90461cfa73bc70b00b139d611f85e68ef31f9c3bc4e73896613ca731c5191cc539c635f83ab0dd51c0e38187649cdf18ac36a4801900217ea414c6ab0dc91bf637e88289cdb125c3274e6b84ae1832734c6bf04ae0eac32286ed0cea0d6a733c0c3091d39961f884669caf395c3e04e63896a1412730c66f0cf2137a72fc6bf04ae0eac32283530cea1bb23e6c8330f991b6e35a86da9cbb18dc36d4e5b905220ac3c64e598d421b62294c1050279149e293806b0a51141e25b84b900550b9e35f83ad0dd90b96173806505c9140e28386730a050e9631c86b50d420e9436b4e57904220da72ac44f089a00aa729c6b50d3a18c436b45c78b4a171a728c63f081a1ab42eb47ff888e38da3fec23b046e16da3e9c7030ffa17ea3b6c5fb055e1ffc415876c8dff1bfc3e94e4f8a4a01ba726c82b0f9d392e22584490055375e6eb87ce9c93009c0b743d981120f64086802a9c8f0b643264e459c5a20da721c6230d9d3906414882b101138fe6dd88069c7b1854714864d0ed620cc4034e378c4e37ea202c6011c6e16dc20286690ba538ee3158e398d6a1b5a71bc601088e11342db85b90d1e0fca71ac2d90c9d38ce344861d0b6d38c612b82ca9c5f18846fd47719c3a20c2380c7010ee138b641087f09c57092c1574e29848a0b541574dc39b8617ea713c3fb0b8d389607682e89c470bc419f4e2184960bc41a246d58d6a1b5270fc68b0d91387641988268edf203c3b74e1b8ede203c41c4e198436190410f4e178092086c3208de29c2b00d4706811e9c2701643bb870b900a1c2a18ec3cf08210c4e189866f0639384607781de9c1f012411c82b90435027e01a8287013d059e39488250e9505960b3800b02c9383608181010cf5382e17b83529c1308cc11a8cbe9be3173c2198df08ba317443064e078d220c5a702c04b07aa111c2074e0380920934127821c9c0308e411b82969bff37fc66d842319cd37fe215842719ad37f621784669bf71afc128860c9bf318fc6fbc4470c190006007800109960f7a6f8c0491be137d607f811e9be70ec432283b49be3087c01484129bdf012c219806e9bdb33cc3248ce89bd71af4354867a9bd30a346f24de79bca028431382969bcb00d404f4755904a1d526f1c2370092079410f4de1809208e41104ddf801e0014000805907fa1c143d0c8230f41068e1ce80ad03450e9e35a86a1074e1b72409c8270e061dec409833f0bee199a3bfc5eb0bde199c19f881710421dfa6eec0fd0245376e32384929bb320cc3bd4dd78dfa20d26eac83d07921e4e38087929ba70fa40154dd18412373e1f885bc9b930d0432d8dc89b9b20d43bec82b0ef9372e177833e8da31aec3684dc9868617bc3614dc7886e179a6e2c71d10461eda6e1c82b0ffd370633f86170d8536fe35b8161068536f63c58dbb906620c20edc68b0da107660ec806303b536e6031806905d5) (q (ReplayFast.packedGroup 6 0x3ee63ad872e9f6f01cc05880911f6b1c4c38f4fb38c42183413e85b69f633dbc0484faf82263de40964fad8612044c39687170eb2024400681f89f57018c296474381f6058c09687370e853ea60b1873f0e213e9e03c80e5018d1b5e6dd8dd90dad3e9635c865d0fce1e0441c86d68cbb19743318fa39c723e866e6833e9f3f39547bb4f9d8a8224127cdc1e303f139e601d8e78802739dc02c87390f5604bc00983fc9f330ecc06183b48d371a6c288855109e13e5e06a80d319713e5603b80b0895b038406b8b4c895312a402884ac876f0af41db4f93898e04527c8c7890e793e3e25d85049f1b092c1584823885e208a7c5c1e303e93e261af836911113e1e1b6836306d627227c2c15b0df53e0e12883569f0303ac0534f7f82aa04ea7bec0e701953dee0898f798e521cd27bbc63f0c193dd603d816e9ee702040b74f7181ca029a5a8c18f16a11b2e346837305ee1b2c30183589edf1c5c3964f6d85de0d7c1a04f6b80c60ba27b4c6970db112fe08684bf004605ba7b3c105026d3d96303835a901b0d8c40646938d2619ea7b1c63f0d5a10342e94f6186ca200a7afc68d0d953d7612682ca9eb7093430649db8c2e276a7acc64507561bb27abc23d05d13d561a6867a9dbf1a4476f4f3b8dd21bac33a8f3a9e13111c31f8f089ea71a442da4f5182a604d27a7c2090b6d3d3610782ae93b718644ed4e459c8a1a927a5c2f706a9209631d88249e9317642ea4dd18d1e37427a3c0ad0c760ac2626c17b02fe31327a2c7090e413d0e305829a9e830bc41a04f3f82ae04ea79ec5d90b6d3cee30383529e7305742978f3780ce077279ac68f09bd3cce2fc85349e6312d426f4f2f87ce136a796c2f7062d3cae1a581709e531aac3764f078aee3c1a793c28f0c193c960aa81349e471ca43834f2184123c7e31085bc9e3b018c2974f1b86c209241a14f198c8e183278bc25106a53c5617b867a9e27020c0664f1184a237c2787c25b1e1b09742834f0b80fa379272bc6971cad3c2620684889e0f0e5472e43d387a60fca782c6a90c7a1b92781c61906da1b0a72bc3950db113ce72b84f29e031e943dd4eff887e05847684efd8bb20fd42e94efb8a161ac23b8c7710d853be60f4820a9def08341fa85d69deb0f3c2074ef382f613ca778c63d0d5210c421c85d29ddf12d426d4eed8476086a775c3df0f3e016240dc8050d621fac40d4ee98c3e0fb42da4edb84ae0b3a3fac61d1db51ed604080c48907110c25987ef0fea39343da87c30a6a120c0c784f49dcf191416382cd04b2031a772c2cb059a095410f478587421e143304ee381020332770ce0d023d3b067608d5e9dbf082418a4edd8d1e16d276dc6890b693b661f884b50a321a3c26d4ed7888e399630f8e649dab02047214ed38102031a768c24909c93b1622384889d8719144144ea78c8a1baa73fc61f0d1e0fc42da4e598c3a387a71ec643105138a631186c89c43188c2354e158d12379e30e86c89b972d6c0c28b3e9b93041409a434584960d12541c2410bcd20ce32186e48f631ec43e084f0905703a40654825848a1f9a245c6050915208e1e78412904300b475344e58d72139240fc0451da1206616a8e3c901f056470a477f806a379a2f6c5ed0efd20363598dc8900b1a8c73f44058c7e1012401c6b91b95200601f8a828ff718bc71447f9872e38823f6c6b51cb1049601a812486871ae41a14113805e044a2e1c5a50b8507de01881f683f300c40fc41f5806207d21f0c03307c10f7e01983de87c700cc1f14093805a024a04ac02d0129023e016808e812300b40484097805a025a097c03f025d04b601f812c825700fc0954117805e045a057c03d015d02ce01e80b2816300f405840b5807a02d2109c041042508460208210823300bc08c43e580660f920fdc03103f508560208214822b00bc08a43ff80860ffa200c04308010ff602183fc8807010c20146d98d6a1b622e2c5a50b891d9e41587668f5b20ac3d647eb90661fb23cec8050f391d8640287608eb320143ac4717900a1c5a3f4c8050ff11c8e40287228f7b20143de47a7900a1e9a3cdc8190f351d7e40c875e8e6f206439b472b90321caa3d2c8190f491f0e3f587c28fcf203c40047e1901e20323efc821103d1e263c487e88fb31e243ef479f8f121e7a3e5c7890f951efe3c487be8f571e243d547cf8fce1fea3b1c7e70ec51d6e3f3875a8f3320943ec4795904a1e623a0c8250e81005e41180168ebb208c3f0470f90461d722fdc8030bf5016638780588e1b1c3402c47078e0e0162382c70500b11e163c28795107a1b72330c56f074205841a086650d6a0d0c2fc86610bea1b7441a882b0f9e14d272ec6b51cb90cfe35c833e868b1ae41a243418d720d026e0c6b31b811b7635a86dc8a6b1adc29a4ea380963b12740c0451d8539c60238ea29c8701147404e198c8a39c2414c6bd1051385e11b8e169c17012470c409f81da027a0edc6bb03b50c76025831c8a53011c2944df58d76390a6f8c6bf1c15377611d8df095f700dc6fa421b8092086a10ec0490439087e024821e8447012411144138096104a20bc04b082d10460258410881f012c207441580961052374c6bd0dd11b9e35e86e68dd71af437546e58d7a1b92376c6bd0dd90886024822086b71afc1ad46cd8d761b32052c0350149028601a80a08247) (ReplayFast.packedGroup 6 0x176c40d4eb18d3e3ac2816c621053540ae747883d1c71373e3478dcea0530e3c71c48b3847a0b8a299c53311650c6e17d8e0d0635391e34486d08a671a2429988aa9bcf1f7c40548a385b209b2299c8b10a66228c30e86d106e640aa45ac6ad0ba522be30e83750da1227e30a8e468a6718746f386ef116a22c434b88af0c560e2c71c88350efa227c2fc86d106ba14cc1a1489f9bce1bbc45a88b10d2e22bc315838b1c7220d43be86d1113e092444183772055227e1ae838b20520cfc30a82ef11060ddc44f502b866a227a6bec3fb1af940a6315838b1f49409e458902586662282811c539115540861248882a03f1764168864ca03b176473f5019871e2282807c6ef1c3d3c3633c8d011e1a0d626e8c6271ba1402e33a8314a00f0c4426e49fd8fc219324f6c9fd073627b2343c68706ca1b0a802ce3f0da9400e1f884e29e9f18847a74fff835a39c27fbc18f1f6d3fd67068ce083eb0c240fa4f778826103c7028f769fdf04e47e0c109020e19ea7b5c07901ca37940508fa7018a36ae223864720091c963d587249a4719041634d21899211be07a811688d311bc30084688ea303843a884aa9a030bf412d835899e7106c1e6811520060f7a670c159024132be31085b699430fcc30f8df6942b00b406e87049417172424384108b97172c27d841294130364016803f01ea28063838729022925fe301860b08d52086012802102e9143634885bc89231eac39e448b89161242252c63d0dd9072e28681cb1d82208403680670a1a072c67882e905d6191437582b91a4608ac25248218a1a072c6788fc11e0a16046d785951b660a2c2968db71ffe01a40318d5f05d20bac32282350dd60ae4252471d8b2236ca38dc3df039b1e7c38d41cb8a1a3f047828581039607342c38ce91bda1624676828b8516179a0e6c1cb0a1a0f1c6748ded0b1210e467641cb8396126c0e641cb839612840e6c50d0b0e33a20e5c50d1f82072c2c38581198203b4674858919da073417482b580da0a2e034852c839b3c1435e8645201a28243758b5b05720ad465781cd0a5a055c6dc8c1b05160674191860d12fe111c4c041cd80d610e4218813b19e6338460d85c1033a13bc4d441cb8a1a072c0e684a719d1072e2868fc10e3a072c2c38af516b620845004a0780d23daa500c07301621c8438f87370ebe1c4c049826105ca36e41508645201a04ec3758c1b05720514657822b064600460958011042120860bc8197033a31c42948c1a839714340e58af50b1a2c520e5c0e914120ba411c823d044a0b94130850d012e1c540e58ca1140232ba2c5c1e303ed072e0748a0905d201b47e08f050b02072c2c6858b140e2082504c645057a1baa410ca83082a36ac6d88d9d0a5a010c2108db904c208d44104a0781d23c1432186eb057a378417282e904c201b40348225047a025c2968d010e2a3484500c1e302e607da38ecfef0a1b16045038a010a1a3f047828a0900ce019406780ef01d6039c2f3900720160b5c16d86491b562c545c5802d00e600f421686af02a22864382855d0ab21c72504ca010a1a3f0478285811412282c0ef80690bce0ba480590070c920b5c6d58d9d09d21abc50c4a0b9e0a1054209864300460f54375848f035e0312504c581142928067e08581202514367e085810a1a0574800806700da10e40ee8fff201a0ba46af450d8a1a3f045048daf1b6612842c08ff7200e0b5c5018511140128262c08a07a01a0762286cfc10b02143415082d72026401c2c08ff68a1b3fd47e085812032149c0ec900d201e282c6d78db3093628242868a06a03316040ec900f201a3fdc3138a0b1b5e126c5048a0f0d1e0fc42de8511040a36cc80c8ebca01f190c223900ea03706bc24750199e0a160403380e72002179c8038fff1416405e3218ebaa02b19a433984de9feb3f042c08ff520270574800901180ce077a7facfc10b02076480682e5200e0b5c16c89bd138614447fa8db2a01f123c0d786eaa01b19141d786eaa01736c42c48db4a01317f4302846aa00f357c6ad85891aad40163138f5aa0071e7c398500182ba14b250ac06b03bd282e50a85510ab2282a50aca150aa628227fac9bd0aa226fa7e0cfc105ae3b0c71e8ff51b5e229c2a988aa9feb3f0416b8ec31c7a3fd27ffcdaf1ffb19246db4ff58936229a7e0cec31fea3f042c08ff719e216146744ffb847a0a727fcc1051ce13fde07782e900d2077a7facd5f0b0a355a7f9c0eb1d793f067e08d5f0b1a355a7e0c1cd03920b941308fc105d2089411c858709493fc62108708894b09840e681cb1b5e348c25084a5078601044108d79050e2c5a7e0c0ed01d2161c6d78b171722126c25080731f8202c27f7c58719813fb603682e89fd71844343836b0d853fa63f087909fcf180430582969fcb18947f1c68d0da13f860a680f509da04ba7efc4cd09a619ea7eec0650bcd3f6e085807b069a05d27ecc53112253f5e085867a9fab03d408a4fd3822a3de4400430f861e047a7e8c5ad1c193f2611b821a8eb7014402b841907e6114c0fb8fc9012d1cbe26a81208e330154028805703ea1d6c39787191f9f044c005808e9f8f0154028800d00223f1a7e6c4fd02713f2e07f81209f931d6c38c4fc7811e3f167b781149f8703dc08a4fc19f6a024a7dfc7230fc93ef603d80a09f77015402b81f90232))) (q (q (ReplayFast.packedGroup 6 0x34aa3e4c41b066d10065e18141005e100469687c91fa313bc69747c9887200fc02780f3003a006409787391cee033c03785cd82ba43ac6584401865e0cde2d78d26809f015c88e8c2f046a34c40278433087210dc6948d2d1a4e0cdc5e1913306560cba19bc2351a6208c467a822b1a0608940128ab5066d013e11a8d31046233d41158d03044a009455a804f066f44c47e8404f8456340c1128025009e087a197c4c9079a3f8483783e2809f08c467a82351a6216bc6938bc30456340c88e8c2f00a616fc2e78d29009e34b489984ed066e1f22027c23119ea08d469891370b5e349c1158d030b9e34a41e691390b9a16fc2d6911d185e013c55a84010a56149c0ae8581196244d433d810d065d44d688e8c2f009e042c197cc73065e429a200c2351a6208c467a8025044a16a42d6820b0456340c88e8c2f00ae014c079801f003a006455a84e70976100489a867b0f560a6c085873d18e604b40bd8cb12277057401a513985f6381a89bc01d0032009400f8507178608d4698823119ea08ac68182250b5a16bc270821f21ce08c467a82351a6216bc693801d0032009400f8507098208ac6818057156a16fc2e785cd1a5219ec1e6810b07c631cc3cb879f0f421cc42008fc309ce40046585135804a093410d5133879a015c0298d2109921cb43ce83e2a263173410f512f834e3daa896c5cf043d413e82781cea25730bc894c4eb1a5d449e873852ca24b4164105512395fe4486229911f81d6028288ec23119ea08d46988ab5044a00941158d03043e173488950fba1f62da288dc0eb1bc944660638b68a22f114c22d911581422bfa889c5ad1f81444610f8d02a21f060c0be8c2f020a31ca886c027079604dc27383fca2170f3c21783f29f7f035c23c85850a6202c47df857ca213037422d8090a20f01d404851058292061c87a51038d563f9286bc7bb0f721e9438990d7220310741fe4a97828605ec54b812ca147057407381dca123050485190909ecf06947b350ff886a01ba87ec07301a202c287dc2c31a4943e6218840ea1cf439c69750f7956a05e40c18f6b16d143d607a909aa1e7041409c50f180f2039405050ef89de0ff2873d0dd1962439c875c0e11a55439e28c90dd1962438c8738581039e43ac69550ed847e37ba875c74b0e521d2474f851921ba32c487190e70a4614942c084c121d6349c26a8bc3022a3f0c079800b01ea31cc8618c2f16d206c409b50eb8e9e1ef43a58795084611643a883df219a11c41e5840f1a51438e0bc8181030e438a86cc7130f2a4362874c4ab0f761edc3cd8e9f07be003c05850e7a1ba32c428c85250292050c5e18c2f21cb03f409c50e3985e42d463950e18a62065c43a50df8c861baa86ec5971a65436e2778fd2a1b3117c1ef90d7801e024286ac07b0efd3fc60218ff0a1a7006400e806ea1a307a418050cf9c1a0482866c41d08ea12aa865c45f012107de005809082e7015c1328fc703ee05cc3ac87150e5a023c0058114a0e3061c83850c9879e208c20790c78c7e17527e1c1491f854316086817480ff01f403f860ca18711e40c580b0a09708dc82550c188ee02c285fc18f1f2928060178a00a17b00bc0a68429140142ee0d58f6aa17306d43da472f81fe1cba049c07308b6024a85bc68b0d9942d60ab8f66a16703946f250b1896a142201ac03501d601ba7f2c6430dd92a06245844709124024323908e90070d7c1c3880294ff0ebc10d4a7d8cfe1b0a36bc38b04921b5a53dc3771fc920c64188a7f150215142a38a7a906329f453f4549906242c48598549120542ce49190b18a7e150447f50af890a121c30642bf856e0afc30650ad81ee132c67950ab89da04b2139c0f70612044a135c26b0bde09ca854c4330b9e3a8a853c14301f605ec54b812aa14b045454985129e6f057479b9000844f089c7cd4fd3828203d40c98fd2a1473de408a50a180c6019c295509f8f4e39dc00183fca13b020c15b80c8a137073c0b38114a13300cc2128e76a12f01dc0574b0d87860ef45865095852e0a7407680a0a1270504848c0f50255423e03c80c4a02301ac808508d82a603f4090508b82b2077a844c15901d6077a843c06904061bea842d0850e0d3f3e38487070e2a1ca47e750858e520462841c0e9057a0ba200dc01b00b60282840c079019141fe39c812ca0fb055483dc1ad03a922fe4958335117d41e60ac86fa902b051c275812d102a144a780c4e91e01415e0a99056a0ef18943645075866a2312839c01f014141c60a1812ca0df1e7439c506d817a123a835c7cf0e1941a651a832914b5419e10f82c6a0cb1c3c382506380ca077a830c3851d563a741e4505f8c561a5c71c4f4f8d223d3a780c4290b1211d41fe8f01095541762fe860305951f2620f83cd0992100428a87a70f91416e0f68300a0b318842da4fcd82ae3f3282bc0fd023d415625c8138a0a7055c27e9051886214aa827c74b0e52044a826c0fd02a604e2825c1e5041538a63458e288d3712cc34d504985fa096c1a94eed8bae3bb42e950478b7a08fc2da504581ce1ed2821c047008a0702820c0ef1d7940fe2598534a07b1a8471c503b86e63f8a3a2c7230e891a4e25a8692a0731dc436a48058b4a201281bc64305cd40d67818e41113d22a629b88a8a067009410d503199720eec666502f8252305a40dc62d0b4a) (ReplayFast.packedGroup 6 0x34b489483f68803114c25543f7802634c40558d2d01262f0c21680f30d5e131c08a8a930a290a7e2df85c1222102ae0098d311a5610ac0558cb101c20a7c694843101262f0c017804f004e1734207847107ee30bc082815718e6434c2008b69007a443c7a28f9487ef00bc0278d2f01c20fda2e6c0e109fa30bc69783f78b1a0fda200ccb101c22f0c017804f017a34bc2c683f7185e13f48718841066d0fde01f8187066f39dc18bc74f039d0a7e6958043009e004c698842101262f0c01780ab1962038473b872d1fe21c543a680f3004e0c5c035806302ae30bc19b8d2714020fdc260829e87ef02ac65880e101262f0c079802502260c0c1848cf50416098404b8aff21ee0f8e2c981ce866f2f0c0178043002634c4210804f012603843838795003e0cda18bcbc3005e010c0098d310842013c04980ab196203843838795003e0c5c86984351a4e0cde1e6911707c10c5e02780131a62024c5e1802f015632c40708ff10e9a019c18b8337185e160465881cf030e34ba19bc581015632c4049810518e61e5c0e743178086013c0098d310842024c5e180ab196203840798a01098214ba055cd2f062e34a40558c2f007e004c6988d2b085605740498bc3005e013c55a84ef08ea0cdc21a8d27079a0ff43d087ab0e0a285439e80d715fe20045b481791ed50cde23a84ef007e013c00e8019006a01bc57f80cf01ce28546ef8b691d3e06748604317815630bc01f80131a6234ac215815d0126013c00e8019086200d40378aff019e039c50a8b691d3e01cc697819d08f202c2055c15d003a00640828c73015634a421884fd00de039c2968b6903a6438469740ab820a31cc0098d311a5610ac0ae8093178600bc02780f3003a006401380430156349c21a803500de2bfc06780751fe2280438a84c101220a7e22983f28157010c0828c73085600bc02780ab15fe01d406e8a85221102ae0828c73003e4484856409382962f0a009cbc3003a004c0498149029a32c414f8d2c8127004c2e6809319ea2f0c017804f01e6007400c80ab1a5a10e414f8cb1062e01bc83780cf01ca139c5b48d2b221e0cdc4008c2f020a13f46398d2900ee10747a290c0866f1cd439987290e9204540e784c10b0214ba18bc01d053e32c421c85cd005e013c079802502ae30bc18481130e4e1cb474f87330eb20c5c1de8d291a4a0cdc1f190eb043639dc15082c316d2443c05a83f710010f8e07981130e4e1ccc65890f702550cde7cd8d0281572f0c07984c7022a1cb43ce833708a602ac693842507c90cde5e185cd0026131c839804f01e6033c19b40ab81e6131c08a87310f961734027801d1a5642f4214858f019e03842898e791962055489540139786173457f801319e602ac696814d01e60454396804f07c642642d58d268157173402780f3003a006421c85ab1a4e3ec46178141022a1c9c399840100de033c0558a0088030504027815d080232c4694841b141141be893852a9f6310e42e6804f01e6007400c815700de033c0a58a01083634a47d6c4fd224e414a679cbc302962bfc1f18bc315fe004c679845d1a5533ce2e680f3009e280420c81150e5a1c5c0138ab5012201d4639810d021619ec6798d2d0b9634a420e8d2a9a430c240fc4cf381e6013c19bd0bd1a55004e5e1833709822f0c01384390996349c2d583f308a610e40498cf51786013c0798ab519e630bc0a0801302ba32c406c8fac80272f0c55a843919e630bc0a08453012633d400f801d00320094869852b019e12ec69580130cf6042c63980751f6209ca009c4e7178630bc0a0803f005e013c01284fb0d5a34a410f8d2f083a3b2c23a801299e7055c7e084ff0a551f260ae852e866f131c696429f887244ea14ac2950c060a7a097d0ab08e211dc83740939786024c2d784cb1a4d024e5e18093185e052c2e6833719620554097804f01e6007c00c85af1402349c0678def1a5234ac67980dd08a644522e6c0250f910cde19b85cd1a551f2602180411a5244b468145cd812630bc0828c73178603843e48d2d02ae10e42e647c981c2052407984c90b2a1f1e84d8797830234ba2e6cbc3012630bc0a4812f009e03cc2e684c121ce2804296804309fa34a22e6c093185e2ad429584ff222504be2d780ab1a4d024e2d78d27012602ae2118d2a812702ac69485af1a4e10cc5e18141007e00bc027801d004a04bc2e68063019e1c1438487330e2a0c5c658803501ce2bfc6958b690126098489c820a8b9b050401f802f009e00646f784010e72173473b440182ba32c418bc0f31a5e049c0c390710256139c6ee8eca825f02ac69485af1a4e2f0c0128d2d062e082c3e485a9099210cc0a0803f005e013c079801f004e2ad420083e50f2e1e543cf87330f8e1c1c3988d2121f609f40508f7709ce04bc1968514a1f70f8c57f4401803e114c05084008f9313240a0803f009e03cc0678a0088032bfc22d8d2a862f16b417d831681572f0c3e484011a5a02ac19b43e381ba34aa055c4ed028200fc017804f01e6007c1e684c907c61e5c3ca87a10e661c1c1fe90ab019e11c4055906f82f24462200c7c908022f0c21c85af1a4e41bc875c127003a006401280cf00de05747658cb10642086c06990faa0df0f340a0803f005e013c01287050f42049c7658321043e086c69285bf05860ffc5b48fe188ee)) (q (ReplayFast.packedGroup 6 0x13c0798d2b1a5e162408a8a010e6201043e58d030a2e08ec3578d30842b004c00a84e7015630bc0348d2b01c2035c6588b69035604ea00ac2151a5a02ac61780fd1786131c10a8d2d002a34a411b8093015630bc07e8bc301e6045439887cb0a26160c6974215802a08546944237815630bc009806900da08dc698842d1f5a34b211bc0ab185e024c07e8bc3002603cc11d823f1a0633d418482151a5a131c1968116842b02ac617801300d201b47d64015815630bc009806900da2ad400a841f083610846968d271a6216ac83784ff1f8100560558c2f01fa2f0c00982151a0608dc67a830901260414639804f04e61c9c39687a10eb234bc20183fd002a07e2201c01300ca007c238847b16d22a4c0634215812602ac61780fd178604146398013042a08fc67a82730026085411f8cf5015630bc07e8bc306120cb63968759044d08563ca8b690026019400f8a93018e03141508471012602ac61780fd1786013c0798d310b82100c3d187a90e521d8c3e7821502260cb42f14a93815630bc09980ab185e04146398d2f0a6224c23cacfe10086024c0558c2f01fa2f0c017810518e6004c0278a9308061704698823f19ea1e5473b872d04e52a4e0558c2f0086024c07e8bc3005e013c3d087050f2b035c6954093815630bc07e8092815702ac009806d09ce01a43ca8a15a0de34b23ced06b0bc51e5e20790c7082504360868fd68f2b44a4055473b88ba0a7e039829e8b2b187c6e743ed80d2418a14fc0d1012102ae6958145015504be30f85b6815700fc0098065009e03cc00f80270f2a2f0c07f8101020631cc14f80ab025e0fb409687390e7a1ccc00c8e770f962854693803115fe379467a908709821354696858f0a250fb60098065003e05e40c79118825f02ac013879517860404081829f01fe31cc01f801300ca013c079801f156a11c40978d270b2a04b439c87330e4639dc84f8a15217e00c46948aff1bca02845b48cf5090e1214232832584fa1832097c0ab0f2a2f0c07f8c73007e013c07980190e7204bc09640ab8f2a2f0c07f8c7300260194079801f156a037406b8aff16d23dac6f290f102f234bc313812d0e7a1e240558d031c0209343cb80c8815703cc55a80d716d2037457f8795178602ac6588f6b02f204b439e87890e761d8c0d78d251a5e03fc639832507da1e5e238883e8eff0f3488043ed8026019400f8de500da013c01390810542093410a877f0b7e08fc20883ec8f2b02ac658801300ca01b402780f3004e1e5c3ca80dd01ae2bfc5b48fa7210205e40d381af054204b46398d2f1a4a1cec39a87390ec61ca43d3879d1a060c9410a82110b7e00542088d29108311d488047958f2e00fc3ca8739005e013c73b801300da009c215841d1a6234a42f284108f2f00bc01f8013009e1e5c3ac88411cee10ac698823b047e340c67a81e31a4121060558cb1156a037406b8aff16d221048978c72908311c4079812f025a1cf43c48d2f107f161429885788f8f3e2c1308de48f3b004c11b827319e91e5e39c8795900216560bc80ab1962004c28ac06900ca0752055c03f009e03cc0138143015631cc086810b01fe2f0c0178d2b01c20a7c73b873920e234ba055c0ab1a5512460f1821087db34a42e08d30815703cc0708593152d006601984231ced004e69580ab1962004c07e8c2f01fe31cc0818101009e03cc01380e1053e0fb457f84910066349c28a80e5003234b42ca9129152d006600e801902b643fa28ac491015632c400980fd185e03fc639817b037220fa248c02700260404081829f015632c407080fd185e050c07f8c7302f600fc02780f3004a1c1474f8733025612445b490970542086c7654491802603f461780ab1962050c01f80270202040c14f80e1009e1c142488d2901e603fc63983ed15fe007400c80e50a2a34b40ad85cd886201ba28ac04f002603fc63980fd185e02ac65880270202040c14f8143007e03840bd8e770e9e16540e74491802603f461780f3015632c40a180ff18e605ec3998fd102590fde03b90c0853f1064215841d1a620a7c69443ed80ea00b4070814302f600fc3828e770e0e1cfc3a7871302c6073c29c8090853f2ad421184291a4e0fb469640ab802600740ac8d2b0156434c01a829f15fd0fb62d585cb0cf50a7e0738b69019e03f461780ff18e634bc23c845d1fed02ae05580672116004a055c0ab21ba34b2055c4191a56004c07e8c2f01fe31cc0558d29085e349c097912901fa30bc0a380f3025a1cf43e58d2f0b121314289412f832634ba055c01301fa30bc0a3841900ce34ac07f8c7301e6007c01284ed0156349c21b8d31025e1e8439990ab02f2063c5b4829f018e11c4201412f8156349c07e8c2f028e1064033803f009e007c50a8aff07da0282055c0fd185e13b40a3841900ce03cc00f83cd01561e84399812f07f902ae1e6803301fa30bc2768147007e013c0798ab50e0a285406b8aff16d23dac697817908ea42ac2489100802734ac5e180ab1a5a131c1fb85cd02aa14540098d31015634b421680931786013c079801f003a00645008115008600f400280090e5a34a45b487170f3a039c037842f1a4e442489183de8b9b14541fb80ab1a5a024c5e18cb11a5616540828c7301e6131c3e3451587ee2ad469580e101ba035c6588aff21762da21fbcc2f0156) (ReplayFast.packedGroup 6 0x102c0155111847a1e523f5c7eb100d04de0ab81369a9b2dcc23d8d4ca21f36e4882c0ef03a943fe044807b08d5289e19a8333144d43ee0238045037d43de88585b521eb10cc86b50eb8dde439e4ae90e38666239a86ec2fd21220d6a86cc3f321af411c2f385b4a1a7185413850c988ba02aa861cde321831ff485ec5b71b8e16f221bc621050216dc2de84371505379e6f386b08f870b3c3cac0e905d51a06340879489eb1f0c27a4dd38402374a85dc5bd208e082a733c6471ccd40f61c7903ca167095c1d4835aa1570e542b786daa15301ec052500b8cd2402a80fc641058e407c2ea50a584ae37c284fc0bd0915427607e8136a137189c2364e8b807200dc18943998d863a2c1cc4fa3904e17d47d150998ade058436d86d90bea17cc32f84e4a12f10cc2075091804200940b7508b8c720b5c6ea86daa10f008412790948ee31dc471c4f618d0e3a2c7b04fab8c223eaa840c4b51e6941be0a190f4815703740554015885e0052835c1492135206e351881a890715b424144bd8d7e12f2766c04b1d99388e3508e22839b108c0e645cb81a2172a700c0d91c011b5e1b086d6952f03ec54b4fbf80ee3efa197c41f065d1d8e34b8762a0c7036486c4ff78b0e44127a8c0d11fed28260a18a088cbb03f47a8428b88720a2a2f8c5f10cb91e162b78784903318bc40c4fad8c7a3eb281ec62b20791d4e0a5875284e7052c13943f781ae0fda81cc0d7218540ae21790c89fff052408a4fb781a23eda0fac23103e93e7629d8f9c9ea703b47a94c438866310a549c37315251cbe0ad872e9fe308ec8964fe18d563d62402c63310093f5e0838ffe9f2f035c7cb44ad81c612b24edc61113b520060a088008ff31ae43fc412582b2049278ac0e51e293f5603c90b29fa305647e54fc981d242727e3c0e52101129635484a49e431a447904fbb8c46076a77ac42f1de9385e0f28e16863b10bc18e4fb18c8e030c1674e23873640ac7114fad8d523bb23adc2fb0eb53eae3b8903c829b05348524fa39bb20cfa7afc3771ebd3e6e12682c69f2717a42f78fa29f1710e42974f53847a0a0c175412f825e0fca7a2c68f0b75136631186d0839b037422d83e5039a025a268c4d109b219ea78ac0791f4e191c0624ecb836239e432387b49cf306c47694e47804a04e26f7cf530415367e036806705d502ce00780b29887173c20840b588f2067405a4c3f8c02123a61ec0f7029a3e4a004c0330f361c2400483de984f03b43d14aaf81d21ed2492c6070c16124a0b9c173187a108c62047c79f8e1c623a9c3090231172e22f8fb68b7f2ad437c45458582183212fc5fd0c0e0a5a0b9c173187e107462041ef83de097a11bc2371276248c2a289428a43056c113d0cf0d223e12109c089010e18320f0c08908a105ce6cf83cf009600ec20c8aaf188210a42158c43188e172c109910b1fbe169c113810b02e62b7c03d802b03de42540524173955e31042148c43079e10642158c470b96084c8858fdf044e042c26a8b9d0982367c60f804b00760154028845d03c205cc0158c2f0102090474d8b35181a38046224227988210a46218213221613545ce84c100aa01445fe80f7022a1cb438b822715be117488342279b3e307c6208429188610ac62382132216130455783cf083213545ce8bfd03c2015407b81150e4e3a7c2d3804b00760144113802b00fe01e42e48b35082211c462281971f2907860f083091f75089e02a8b9d17fa03dc08a872d0eb2307c012801f0a4244b46138309044d084e1f882128a432e7402a805700ca08ec6138309022e1cb43ac87c684270f3c20c8c410852310c2158c470b56172c5578213124a2e72109c419188210a46218213181a057429785971891084e20c8c410852310c1e7852108ca118c2158c470b56172c6cf8c1f00762abc2c9821309ee19ec1848c45188210ac623805500ae16fc3a9822703f2309c0f08a0b8ffa087a3a9c05500a2106455787550eb21d2c39681cf0226062c0798a0b166916fe0258aaf0b9e1724613807f0c1a089c0f7875900561cb40798112842710ac62384291886367c60f8057104642842df85cf0bca0c2461381e3044e1d4c387821305420f1c1748c2e9417012c505860d03de020c015492582b6433a290c453079e1064620842b188e367c60f8aaf201225fc1f887cf124a005475190a90bca309c0f185208eb70be401545218852310c622858508322ad456f842b188e367c60f83cf009600ec028875b04ca30bc74d8c0d1c022cd40748def0a4208dc49d4e0188f2062c7db4d9f9b3e31026e7c74b039d367e21585af188d34b60f28fc89a4f1afc78a46e78c8a0ebc3734d2185f20bec72a4d039c82193a679c15903a9249649283f2859b019c7d542c5859a181c1624b698c5e0ac255ac61d1c8d2a4e6f8868d142b180c368492592fe328228bc51708cd1f3e30f846a8f97039c76947a981d61e8e03d8de4846f08dc29b853b12591e56351850f10351d8e33f90388b132e346d384771b3d145e3138de508d1100e0b1873f0e4d0cb607a9090846f252c29f8924842b05047ea40aba19a11d486b40938916208c8858e050c7e123a027c3f322160f4424440159dea0f3c6504013802601b4034801509ce28540558c2f01fa2f0c04984c7009d024e20f82371a51013e10a8013012602ac61780fd1786)))) (q (q (q (ReplayFast.packedGroup 6 0x48262188412a40f0b5c736520581de0baa7b7cf6f0429480e1f88468a4032e440c18c5e9cdf156c34f8e6ea1170e4c84551ff85ae0f228fec2d7048a434a814c6a120511d7e1ca88fa80231cdc3af8010a3f701cc0574c27850e309a8fcc37523cd47ae0ac8afaa2ff03b41754aa9a3d645fc55444c3814a42a412e835881f303e4261906aa00f16541f89006a2a303d450042f189660bc2330ce33209617522f7c5ef0d850e861d08660a1bb096c86e4fbf86c6454205ac0d701691a760cb8fbe8b8f1a742e351f78d561ba27adc6bb1eb546668db80e9037d408612590208d0f1aa48cc45eb8bd61a1a8fac6e51be61ba28f9c63d0d5234b42ea51918c3a464278ec0671e3947c60618ddaa3df055c09acfc102693ebe07a8faea3db092c19f4e6d8c2639b28f5c53f12bd47a61ae8ab4a3cf18940ed51e5849e086a1afc35f1199478e3479058a3c302f407851df8936193a77dc4a10c26193a4efc61313bd393e3478e7f07e2176477d84da864f010401f832687df1a3c27184df07de393a8eec60508d9476e35c82490c2a1f9a8e8c6bb23a1476621a84e2a13314642cc4f5f8c4a3d7a330c6611b9a42628ebc5050d5a0c728eac539112520162ed8804850b0cf41bc427584ea0a1430643e98c3e392c1f4802aa05b094481643e987d2119a8e9cf930ee147463238f5a84df091416a826e916b190445a4fad80423eb27d5c62b1f55473e1248e229dfb10f43258efd08f904f67e0813ca03f095480f51cd858a08ec77247d384961f4a8e5cde3058d1a968ae86a4a393176c2e151c78d2e39ba6ebcdd71d6147163158eb0a387084c0ba51c19b9a417a88fc07b223d3bce2ba8ef2a37f030c3238e670c160b2a3e9c63b087a1f4a8bcc44322f146f6303829a8c630fa41ed45c78c62171a537c1ff053126c6355867a8ecb1b5c3b2498d93622634537430b861619ea8ddc77d0cc6370a84ec6f90dd13d3612282d31e993d1e3b78f4682a7054c84e463f881a1ab431f8eeca3670e4c5445137a26e0d6a3b6c5a50c6a083c3b6468d8d1a1b32552c0c305892a3637b8e14951318e471c49ab8c5618443b8498d93620e544c645f78c4646ca2f8c5f70be11f563ea85348aef26ac54685770ade2a22546caa50ada2a328dcc62b0ec546de0df81bb010203228dacb7d0316332a4d8c38b071226c24d5c9b1135615ac4ce44c99aea35a42648bd885c708e41714e6b8d7a19147354fed80ce3fb28d9c68d0d9146c66bc8b7d033a3122388c71106b546be1c4833ea35b1aac17351ab888605841c4856d09c946a62c98d50a34f0cd446149c185b20b5c4e04f7b81ea05047bd51a5875e3f928c7c373231d468e37086e322cf084c8b351a18666237229ed1330a7a14dc2a18902a33f3af40ae80670a5d14f629e8904a33b0dd478b453d8a7a24ea8cdc3731569466631e85d29eb718947ad511985ae44628cbc6ab1025379e31485db0d32379a8cac61d0b79464e16b862f0c9d464601d80390b79463e1d590a48a031aac28048138c8a0ebc376472b8e561eea2f6c07f01490bc61b186b3070a0bc435385ed10261b0a8c6cdd90cc51c4612883808cc717dc331833e802f005c388518b82c2251280fc219203d0d5e1ad835705ee0e028c4c38d204d461e2158336a30b10ac38451838c8e123a8c0c2f7216545fe29f8944a2fb25548bdc33311c145e631d87e69c27384c19d51778c8a1bb28bac3330a7e236a8b6c0490096175a8b1c60b05311d8610887610e7144fe16b862f22da3e340be83c894d718a489f4a1b8a7e29aa4bac06d0439259e4b382d312e927a64f482d3143544ce899916322e9349e3488d269e8f0e447a347fb841e1fea8bac53f1281458e8b191738666236a2e2c6290bb61a642e251718c4216e28b1c53f22653dee7bd812aa09f03dc0a4904e82cf059c0e743e18f761e6c1f049cd892e27322fdc383094913d635185a5088615941fd84f50bf544ce899916312b93ab601380291d5945be3ae857ca2db0e1c12583429bcf379c44f51658c5a45928b5c01f024145a61e083c71991459e0868174a2cb125c3255163a266438a8b0c3af09493d26317876f0fc21fec7a4889ea2bf1dbc3f082af0c9a3d261068f48a2bb17647a7515b8c7a1aa42ea5159886a0fca241c3fb090620128abc6010c160a72830c2d920c1455616c83c8a2a7123c21d87e688af115c327515186c2226a8a7c18b16d5263e223846a92d7263c1b0896aa29b0e341e4514b81da028a8a4ccbd18c6064c605514796a606746084c45969e30340ce8cc687a30f442284b3587864514622818b166945160c3818316f12ee65ca8bb9033a2c72578caf1158a067456c514384a20bdc1b883589e230dc47884d439ab213146a14e6d8c5a39b28a0ccbd181606745a64c73878631ca89fc5db0c9944f61d5825706ad31ce697818118e5374e3488dd2a273233419a895aa26f19d4376513588c6119430651338dde44c64ad912d86662392895ca07220944a61ba82510c4a0d6433786d0a24f01fc0505123888e399a890c0ed014d44762fe860508cd285650a8358a23318bc3265117956a1bc26e9c61f0b6a374c2db4e498046392288ac3d107e5444e1d490a48f7f01643df84aa94c316dc2dd842f079e187c1f94a3780ce01ac0ea479d88561e72513ca27146e0ca4530440b8096) (ReplayFast.packedGroup 6 0x1be01b806ea4eb4a2c22f9274a5172c1c22c8b02a513409c169888a8907223444a88930906219292bcb1104ca33ea4d8c6bd13614926322863d0439372e6e5819b0312306a6e2c4790b0a06742558dc521f914f6369853c89eb18cc27a507f808641fa7ffc0d91ffd45ae06c9248a1db11748b5439d8d6643b20d1c39d0345487e3699256a3a718148e9506d888e41b23b0c647243d120e319848282270504089441b88361d82060c44f018118661b6861890ab10c442a4f2d8d223cb218ac691062941160d39044a27f0e7489f4ef38d3e3bca639c3c718e545e635b917891471854451431b8d220c6a74dc0370872090474d5039a07216347508edaa4c3069432e411381ea044a01dc45b00121c540488005001e00ea83fc0e124c125ae0ce814101ea13bc1fe907e92c725ac1b1836d12c54a1e9438cd519e206845ad5287a50e362c0c48b90a50f06340c58b80a50b163c67252839d8a122c78a900884e7078c139428f851e09ec857526786fe0e041a683198d220c624d7c47124ae15dc2a989aea4c714c422e8902952f13bc54b422782b6499c113525f805a497a8f8c0d324c546364ad8fdd921215044a047a786d60db444243fd8e461e9c058800f07f9124611782a309211c3601680dd0e193b6e0c581ce80cf019c7ee47f18b861fc423e44bb8186191c1d48eda881b00dc32386ad081a175c8f8918d0432395425d81330a11441e06c91069b1f108c2158d8e9dfb00bc0168acc8f6718b43f087b3092e3bf2940c4b902dd46be1248361235d4646011802702e93f361e383bb19a93a2e040817481830964060808a8b93103c3cb84130b92123a42ac4fd1f9a009c209403b8066116c2118eea806f215401d8f21006e21548c88e8aa4ff20bc53e4037806e215293ecb731a7a0aac685527b8312066c6055279866a2552134cd33161609a467c52778d9218941bc4635849618d28e7c361239d49d622e8d408ef70e7c125877a8bc7171c2f152738c561932938c62b113d454601f9150806f0bdc01b4e8b86fe3a2a937c197031e305a42fcb5703262cb242ac85506660cd442f526d8cf2138a1afc36306bd47ee334867309c52d466338b51181d40be2ae902ea0c30d848304fb1818624947d84fb580e603447da91faa3231a248c84c4398860ae42e78029043925d606480230042020c04285d112ea1042935c16905fe42ca139c1f51f7209ca705ce0b1eba086a934c6bb0d7e0df2933c4cf09ae19ea932c69111720cd447b4051809a0144932812c8ec30f341fe412b8ec204aa932c7390f4e0ff27ffc7130e523ffc048526381ee05f48355261883a39da923c0e9248d497e3838713220d497607b8a00a4b70ccc46c522f86420cb242cd22f126d211642c833310894966191832c9f5f05047d7525788e2157c2bb52558e2e023a8a8c14122a11d0e29884ef0e85494e2a08912a4a303ac679524f81d605740ea4f6782aa3d9a7dacfb5011d49363a28162a2d7164c4824f9da2d637924a5cf9d129614e4485524b9286151c48152498b0e050c0e7481d903a1ac2923c2bd2171491622e8096a4870a1c172508f857a423a108c22b064608426eacdd51ca539063268e41246549061c288e6a47f08e410f523d86960df28c5d18b1101077607781ad03b948ee07381d489eb12cc27a523981d6165c75e4fff80163ffa8d0d1a11291186630c8a7c8e231c441aa4c3f8bfa30fa91bcb8b08f6367291acdaf1b4611dc5c84d999b3234742e085e71b5948ae32184470925488631e86a922d9451e218848893fb451c1dc91470c2218ac82f8839078227f28a3c611245629f266cc2d719b2464a876c619244100e601c90eca10f10c47e684fd004e103a746c2451d193ede31081ff210d39ee023804b0a1138ae32e85049c4f189c73d47f789d213b462f470188ba11e47db4147828e1d0a2e6c04b0b9918ee31d8385041e389c3f787f70efa1c0475983c11c550ace2ac84951b4d02ce02c87090f561c8405983fe855b0acc2fa82ac9e8f0e242b681a30886092c0b091ab0a6a0f147a387d08c6b18d48a3477b8c721dea90dc3732149460e22391828cab195471c46dd8d3e15d436e4e278d46389a1b3c61906cd463622780bf09253e8635c86c3105a209c8c6921a8ef71dec91a865b1f4148d671c86550ef548ce30886c2a3a7175c2ea83d5212d451e1cb8eb3041e3aa415742fd8d2234b418a425b85fa096c1ad4fe980fe027a7d1c3eb09c5389e3198e269e7b1b1c79e864c8d9f1bdc3674edf86e20bdc76f4f938cca197c32c836307163e4c8e98fa30d8539f60dd8081037d00de3488039006e0c624b0c2d912c133667f483c88e8f451c66c43458966058429a41a382c2110c0d187471c9a1df429a86650689396e7818e5b1cf91f4e35c87d2a463182c23342e381d20aec17147cb834e1f2a3b8c36307161dc2917c53f126148b6891891ca45718ac41688270fc236ec32683bb20bd235e19988d6a453038c06e8270a44f36bc2cb8ce4a44b0e541c78868a4470d8c47b5221848a370a90fc60b090a0b3a90ec2d10595486e12591789cbb15ac72e46db8a7e256a1ccc62b0db50d9e12483670731120e3518482a43344cc37c45c7808601042e352178c0e1bb290ac3f5041a171a909c6370ad61b52908c3ad0dd1483e3699132a41b190c244520b8912)) (q (ReplayFast.packedGroup 6 0x60c0c38b709603161c61b4a09846a0ef45048b00a5b70ef469e4f6f877a30c2700cbcf17962b445d78bcd173610ac0fb845d1ede061c2778751179211c49604b1f97962b445d78b1f179a117470052d99716060c62c4f23805e2d545968b59029600fc089823508563c8a5c4cad90e02305a59dcb3b1fee2e2296bc3af037d4b562c985871aa54ade02280e500dd2d0e8f28b42a3532e9c5e58b1f0d3a2f327cbcf97095a2dba379c9b10de52c862c891a896374adc5908b1aa5a706e462b81bca4f749ec0c18c3098f72f141de8bae970f318c5d38c7717f612b48374b73997e2f3c5b991f118f5194e5e88c3b16162e1c0398b748ca310e429645e98ca617a432852d1960234ec5e28cb3186234dc06e8ff69c83184433f8e40a59f353c5e88c7d1876436c6af49bf85b20b5c4df52cd8bfe182423552c785ae270a4ddc2d905ae26ea5d0c691116637ac2f3496985b225a2592cbb71742060c59246418b5e0c6432092c71b8d1906320916ca5970b441e08ec8991f323c674817b18b14b2691082010a0d4b1e02f92c6a2db19d48b692c787d61d6a962c9b90a8226fa922c25913d60b228b7c0d516a936862f3922100dd2fae20e8da097cf012c217806e902b03ec0c988149753007c09c457d97422ea45f5814302f614c454b81cf17ce1d24960875d08e215f25d2cba517d22fc45d5814302f64b0429881cf08e245bc3a44c578d7a04e43708fc095c349145704b3997da36b47fb8c568f8f2eec1df8bdc84cb00f459c422f95e6036c64f8c1915e608bc13287c722a1059e0a4816702314b0e2109150a5833bd420783d709c54afe40980c897d32fc45d58ba5152e2fa295ecc6103062e4a95dc073170d4ae60c5818318b92e8e0c5818317454ade0c18189173d4ad6266830aa567109c8a84b21830a2c82958c15702714abe5dd915118314ab62ad8551128946168c28714a55714b429784e709824aa64008f7904294a9e0ae80e703bd4a9635e86f38d761bca1b2c8010e6a3ebc3a0836502c91c9622c90ac87ef11dc1fb87250835452e141914a994f010c0208ca69a1708ac11a82331a154a8e15c8a06a53f055c01b5185846a461287ac6890c3a43d43fa43a78d3e0e9a53bc9550942126c53b4703911623a438188d29f133e2445c836111092d165ff8c6703062d1292bd257032a05fc0c88b2ca4af2d440be817b166d002e152800aa3cb217c8f2817b03022cf2160c2c11e25432e43b81cb10f5217e86591e510bd432e5a08bf7033a31b2462c867039223127b7c14302822eba6cac1af1ef925ae20e847512d52e1e7b7808e962711ec86548839106117422c8b129107365422f8b148dcf48d423c8475170d09a63738891253e225444388890c76220a131c26904c6495a950cd57078235ca94fc83311194a761998954a5371554498470384920d84755870311454a6617b929791ee4a5619988d0a527150447852918a76236a947c38511c522861c28387114110ce219831d21ad237646a88dd11c2236446d88df1e67126c2e64dbf915622b429c88a48f9b05843e68dd91e6636fa71bce4b1c6d49be310860c86171a441854e458c823d6a1d2ce45074945ae07f8f74a19703444b547db828a03d418381168faf08f414082ea8003116421180dd09561eec3dc879b0e26000486541638a961f6c3eb879b0e7e0f7c0078162a1df107487741e783ce082a838c277051242ba504c0d9098228242138d3509aa2f147fb8d3a9413050c01f80d9005a13045048707178a13548318d349f9f00bc7e743e188460f8425541f781c2061c22e916b0e921d2c399871303ee41c290fc0f520e147960be926e8907120c4484b439686318c0c18bfa8d4f1a9c4734f6d80423db2520c1ed043d24ce5aa8ca9054a32e21cfc9330ace24ea1cbc397073e290267fc0e900dd2bde73e817495ab2b5457b830908ba2faa57bc45d19fd2b5656a830915ed3db600f83008093012411d806e941b16047b649478c5e18b43148a0c9223159c2b58910892b128424a8918920b251c48284971229476e4a288f123b30e6c46d4c9798fa323c3248c96a0bb030c82e4f6da43e15542b1899a968f30140c18b46942b1a4417b837314290e662b18398819b0334065802100ca086a66cc613094233627b4c6ef1c513cee17f816906a938d607f816e9b9b1ff410d44578c56092416c838b06c21b5c3b28fa5100e115a459c23f0631186e30d8e349077476426f4721871638e46e68f6c8e3709348f2434381de0a04459412ba212116c38d40af81f6063c0b140118492476c3c08342801708a40088721015e002c006812a8fdb0eb479d46658aaa20ec3f68f6911c50d0633283408ecb092431582d90eca434a7d0c3871f414a3612583630c5e0b5c308915f0f0220b48f6928b8cb648ca7d0c3631f41419608f8025041509be30a826e9ef700b401882d904d513ce0e881d300dd0e9e2ba812909e615d41d3426f805a00c413744918062010483284908f630c8c7bd45cd8d460fec3198565088612cc3d8847c806f00dc2e643ef806e0fba1f4c03707d1102e01b840a9ba700dc6e94d21806e34823adc0370eb53c3e01b8f0e9e1b00dc7864f9f806e3e7a7c7c0371f1d12f601b84bc87b300dc1ec4e95806e3a5272ac0371ca9392e01b8e4a8a0f00dc2834405806e1012015c0370055) (ReplayFast.packedGroup 6 0x2ba4117864903f5001e0a7842b000e2e8c591803b1585001e56d81f5000e321a0fac7070ea63ee40fa4b01958a2b3c2538ce7046a2cc2567ca85176d28265048b00806300bc018802d159d06165dd80df17ba06340c28c5c9777357461c819f1a7908be64f8cbf17760c241174c0b996632f40cf8c0a893b1274574505b8c922f22743c2cd1d0e14b26d6c5930b0e36b2515c46924ea4b5451583351291324e8ad905b1bd5301e603817b03023172603cc07030e324a18bd1e516860c5c831c64917353e1e245843118013516040848e86f73e1c1dd837b077a35127c3c37b138644e47c38d249edf4bac5744d8f89822f6c6c782dd05b5363e2608bdb15d2363c0c28f6e85b70b6c1df8ae49b1f13045748e011a1e3dba5edcbdb25a136262538b2e965b2cb4194832c989712943478f450b7a0a2c2fe8f28893b3824572849d1a552f6e67e80df17ba19246c08bdb1fee312a5eecd8917ba3fdc6284cfd99a619246664ae99c12304465c8cfd15d1345693a897918d32ccc8a04c55938225c496a8b88938327044dcc9bf05ae0b6429c89b8971341d44a44b2d98262e2459649c385b20b5c4db8335138530ae5ac8c190336334a5f0c41d1b1d046608c874a96932edc66b8c6919ba052c8564b45968a312c1918d14968b0c8418f8c2a96832d145a04b3b8cde49b2592cb25165e307459d818303163152597d2df16a926b6017803317c125f6301923082331ca408c4317a5722d220b9c01902e6053c3a8401980322cba0a1c85f244e31a4298897d066a26b200cc0e1007e050c00c831681cb039403c92bf1f4d2e6e5cd817b030231527cdc0e500f23e9c06483af1f353f0e72a860c9f2f039403c8fa701924b944094eeb80ce1aa431e85d71bff1a3c9604119842a04626d2c2d705b24b124b8cc0b194649645d7496f85ae25c424b896e9a8b32c47c39138985330a46084057807e015a698c3c7168532766548c6904e632724b6c96d066a25da644c64922d12cae0c58b2a92f7267c19a897a932f30745c3896185ae25824bcc997066a25e263fcc63169a1a7465e4c299bfe38246148b30986f179c11f9194984b32e41e08cc49803190c247848b089a104a5dfc0e1039e1d343a7870920fe363a5cdcc8d030e300257cc03f15f1078e5df8bbd03c62e6a60ec0df1f2d2d4625286451dc92d065a892571682066c5fb4c1198fe2eda5fdc2bf05c92fe65e68add95ba3e5a5e6cae518212f265fd8181186d2e5e0bd8185030e322254bc17b030e0f1c63c458b829e2a5c5d380df039e1d2c394875517922e642c58b9697933f0c0b3830917f12e9e5fd8b9b183a09cc6124a97878e343c5d38bcd17922f2c0708a969a1f085407a872720d61ccc07088011a9213bc6a94c1f87862f0a08ccc1f0231326e88186ab094a0c742844b3396664b740c58c3698eb164c8f84bc5877a2f125c3d2d523522e1c07b906a9867304c5db922719ba436c6344bb5851a0a4c2db4b038d7a1b841a3867a95cb2b9466e8c13176e4b0c6734ae58c92343a56ec0e322dd1c561208da0800b0f8c01f800515ba30d45da8c3287c7326c6d24009829e49d4581803300123bac3a68715001e0f8c0488b0687c7053c01d8ae521fa0f8a581cb0324be31d2568cc9b15a2454456e9151007630ca695c0db15dd343e957841d19bd33f606e92e09937108c2158d4498ff2ebc3248bba98534abc32492e096e74b545b9475987860f1c69541fb997238245db8c9d06121d4c39682d90eb207ea611d169078634c25aec3d5081d2cc66ff915118252be602180411851015e020803d1661014e02b805301c208c411a8c2319fa2be45ae859320c6060c6e743e3829e03841f14b2f81c2343c63f85930646429a58ecdff085610748158cde959b0c1c1848c9a950b2cbc77e8b1d172a2b345428bba965f035c0708b1c95b70c24383d151005e2b6c597845d007a3ffc38344a7958a442410a872d0e2e129c5ac873b15e5442656291851659307e1838309183d43f6574817b15b942166608b75030630ea7daccc102f630ea6f7d27b16674b745994dcb9b962e0466a818318a52ed622d91090e2a1e6c1f24bb38c0609541268dee80e701cc5d983cd17693c8e06e80d11715321e01790849807300c0c28c8698232ebc6518cbf045a4b825a9d245018d04ae1558fb480e72edc5668bb3163a01cc211812a84232f2c6aa8d41042230d23d8c7b117952bb66088aed25762d4a683cbb715de3c8c95d8c1299ff011467f4bc7819e2b14022806e95a32f2c5e78ad11a0e2f1a6d8c4090eb536966aa84271a81084611a92b283c7078c1084d07829e08d4213803a968b495c5a28189030a2caa2a2cdf30a8a0ec23d8cc350f62341a584cb091b6210846ce4b09885610746d2474383261d0a253c42b046a4542251c23d06250a7e393872d1d3e1c5c87e8497053d127625384a3093a29d2582cadd16122c14277921ea5d706340c28c36a5d34ba406c80e1160d4ba657480dd19712b2672a8dda958b2b2456292e89323128424d8990958b037406b8ac4a5d32bbc0688b549593036407080d315914b9e1de8d368a9714c42a552e58de21b840dd5039829e40e2971cc7116b6063c60d52e1997232fc605842b22a14b7e609819d19c9461601e802f15b2306439d814b23092a1639d842b007e051411a8a84a5bb))) (q (q (ReplayFast.packedGroup 6 0x10c420a4b5d8d7a1a3c31091668b9709ec79340879fbe11a2039c073051a021c37782cd0c4a1af42e586e300fe1654050497182ae315a2e5c6ef094a0a2c719458b98de339c5ac869d19dd01ce0438a7b0d161af44b886e100e609de0ad8ee080e725c4371858b010e1bbc1668ebd0c4a29ec34584c104c21b4c13b80df188227ac5b9824d1eb60a6474082c91bc63bc42e892c10b5e11a403988c50b9613045ae407390be21f4199807296e7021c31286ef059a3af42c589710d1631044f591f90761172e5cd83350b9501ce42f807293d71b8c35e81b9075e032412989ea84ef25c437086e3010e1bbc312868b0d7a0a0413b8c390c1a0ae416f91d3217925c604386ef094a0a2c4b884d523c525c604386ef094a0a2c2c582cd1d7a1a2c26086d3184231040dd8bdb1c6609ec61b80cb168221f44b885db10f125c65b983bf12e131060ab852d20aa20ea610cc21010d30e65038fed0a59162e043858b186718948fc868b0d7a468a2c5c0870dde2f2c1668ebd23f23084619827b186e162a4c2c5db130930de2528645239530ce3128299049a162a610c4a50d1610da609c329148d021e04386f88b1746dc0b84087810e1354790858a97bb0f1c96d497196b233bc8708c6e8b17133c26b8525023e2bec1be810116061c4217dcfdf08cd021e043828d05260a1c2cb85230a4a160426082610d7a1b4c4b88bdd0d220c649608f1f0cea0bec07281390b2a0fac00d875b013201fc03d80491b42191437192d3044a2d042c5896f8b2e25bc6194bdd92e2021c146827f05260a1c35e837d17ba1aa425283471fbe1a3c78f4bdd8b2e148c29284c10da6019c2f3868f0b2a411c86080a11f7a43c426682c9003e4b4c581813917aa2d0460e8b5d878e2e1a4b8c08705260a348f184d30b6d174635e915b0d0e2d742e8470f8c4e11aa043c5230d7a021c37186e10e1e25c45828bdd0412188479083190532094c8b64bdd810e1b8c38789710a4614941be825107562f7411f8d2d1dd636825eec6bd160e49ba5eac5970286217c4b7c96f18fd2c165ca85e70d1e188478f8b0700be0a641f58fdf1bf6094c3ad837c92e3148c29286bd0e2a0a04144827704822a0c77582e10c1a1a3c2ca8f1f18863eb41e8470f9e9e021c37086bd06fa0d1c7ef91e2810f021c29184a50e1e2e542f38a830d1e188478f805f160a0a641f5837d04a61d863ad83188e1f021c3b084d312e20a047a7870e822f037c2608d8f1e7e04e40bc80f3022e2d8e8358b62822f342c06f8efd182240c4653814b022e127c39687bd1cee43342158cde8e1f148c25284150b2e14942c0837d0e220bfc3874971810e25c4582837d063219d437685fd1d492c1612891370bfa0a624b8c76109a6129421b47618a46129420a80870b2e14942c086bd167647ec376860706b60df4348831906160a0425c870f8272363a043c6210b2e148c292870f167647ec4b884a50ec22e5404349718d7a48f4371834b06320c2c10990c48ec31c3c8f1474d81be30a2387c5970a46149435e84cd0e1e16bc5e18087247a1b8c5d0821322da1d6c02f8dc6810f12940338a830532021c126834f019205c487981be8e1f134c26686bd0e1e1b8c3708b0322cd1c3e77a868709a6165c291852521e610dc77a85811b1d078e06181e2893f127c1dd83c719a1127e69d83bd1979078e323848b091e012c2268e550ec20864209400995f200c406f8971029e073c3a4874b0e9a1ccc38787290e12078c004849f1ffe2c1253bc1e107a229da4e6c2d9258d272e4e689ca97871a3c7d14b778d1e3e8c0154b558d1e32ba587d13d04350b2632282c8939f33d41848bc2938f00840419066936f0b644e78333138d0c9616c82d7136d0a461488324960f18048b1442197aa35ac6b88c411ade2ddc5878421162529de25b84e28b9729dc4a4447b9a8235245b78d53160e11ec2e54aef884e10846c645c182ae1944296806d086a391c3479124816700f46088ce7126633745aa8aef15ba32a4017814b084217040594bad9a9a35725d5c6d3095a2eb43248bdd20d62eac5f8869d16512f763698cef18de1a745ac4bad895a46a48358c7e959b2b345d6830517612f2e0ab90f2978b4b9c65c4b739aaa2dcc63f4bafa5b632fa139cc63175e32641398ca2976f052c5004b63878e2f12577cce516aa11ec66e4aed97960c2467b49df8c2218544ef4ad98c1a44d4228432d993a2eda0e6c14924b904ae6548aef199a04ac5aa403d8086010401e8b6280e701cc1968aed15b207346094bcf878e00123e1c23d0f860b925ddcc19015711740554ba385020b925cac4391ce92e3e3fa8439186d2b4e0178033005a2b4a598c68f21ae07fc27192210a0d06160c28bda94132f3c6878c388faf037c2608bdb1b1e0b6c504425581be2f320fac6bd0fae0a0411e80e92096082c1728ef904aa19147ef86e1059d037e06f81f493270ef41e18d6484cb010c13243e3829605145ca42119322264a004c2111795001606f800507c60022591cdb91d0d2b8695c8b8f031a061c6284adb842a2b820c2c1850c923dba561c2250442342a542c0e919fe0b7c06280cb00460214209920c8ea70b8c72181f11caa1222253c4a7150902ae27780aa8e0f2cd40e7422f857a0ec2108c2150ea630820fdc3c70421037e06f92e883eb4ba40718d2a8077) (ReplayFast.packedGroup 6 0x148c58d864309821af410c920d0b9641c44118413167600a47668691247a0df47ac82231a162f3c01d4219800e011403586ef0a4614940398219160e2a1481b8bbb06f9086622786ef0d7a2f1a003c07300d6148c29286431802123c35492210c02113c003866722ae08f4621806f218e0b84696400780d6148c0398c01094a1aa437785251636001c4b8869106fa40dc79f40078c86123c22786010916102425286a90d7a001c6218b070e2a1a3c17085bd00a713347ef8b031749001e321848f089e180425292210d52098435e90c7000e1a441b88d211bd622c428381b904320ec2003c6a9218e129456284c10d7a48f41be81b91eb20d1c6968fdf16022fb45cd8c0700a6001a035c6bd00e6190c1668b7700d50cb62c5885f103a0b6e1af886a80d701ac0ad84d50ca2478a035c07300d6111c31383f108d901ae3e38073163601ac33486730dc21aa48fd883b0516208c296920d00d2055c30090bd086e378c68580df09822f6c6c78bcd05b64b52035cc5d00e62c6c1308fe50df21a2c619897100d610e4328806916ba229461c92a3075e0af438388c5065a217c5a748a584c2308458391d103ea1c1c83a92d505ae408c4524707929224244a089351196154456a41f5865a09cc16b88a5094222b2035c0731fca1be43458971186647e462e8b1b0c86130413086bd0e0e478c71981ff040a01ac02e8fdf0b9607d472a80f3148240ac1478a7f165a0c5c5b14b2d81be30442538d0710be2cb2520c0df0d0e29046858bcd184a2fa41d788c5866a23125f4c3b102f2231c6d6906b17d130964a48951128224d42c985511b312ec65d88c0d24b232925d2c6430d7a0df43ad83b1008a012c5d24bf1a41a122c8ab823d19fd2fb6433832910d12f56698885e978f3d3c8f181ff02560df417f8fde9777348418c4ba5892606e430088b096ef1be434586250da201fc13f8df701412d8e43688750a7221da5aec68b0c4a1b4432186bd0b5e172c2278b3096b3111c84d4b4f90da128443b4b2999122ba258dc59720252bce2cb81d8932712543acc75918490ee64c98ccd0772331256dc09b013a145a4c2c07b250122c6086834b23851f1e8f386f88e0f1944296843523c50f1634784d501f216f2187c11f20ae007c06481b8852f456c2078029043509f624a8b4511b901ce35e807309ae135431091e3208e16f421c85e70d5203e210ec64918fd03e60ad8e0d061e089a047c3ad02dd01f603d80ff02e901ce03985bf00e61af429285230d1e188496080f900fa1aa4910863d0d0e17942eb8da1011e0a6c14a82531885023e310807f013a3edc0958ec70e3649ba03ec0f90a461a3c9608621011e1bbc2cb85250b0201cc26090d707e23edc03e804521e20a6c14a80df04a609347898b9504120814095821d02f203cc685809918ae0f1412a88c720d622c416b8e008133037c8c688c716c61f1a03ec68f0a46188486b83f101f201cc383809900ce2e54050807d052d026634785230c42435c1f8870700361494047859725a63cfc0398fb701f2130435e86d31e9e16dc13e820500de033c04c83d124de1914371924917aa2d045ee8985170d1c1e292868f011e165c9698f3f0a46188486b83f101f24b042c0807309821b4c14d8295049a2e5410483c517aa0c5c56b40f98a461a3c960808f0b2e14940398acf01f21aa4910863d094a1a1c2f285d700de03b49018fb71c1d03e634786210b02130413086d3150616dc7a9823d07c633fc5e392d301f21c1c3a587130e522bcc59c8adb17492bce59a8ad790f2176c43e4acf8c4225c42528a830b6e08f409d8cff0379282628b80a08f8f31bc6778af324c6339a1e2c0df04ea301c5f48a0920d60f1407a8c46842747ec376408f8a46149403986bd011e01ec10990f30d1e4b043e386a924421a1c2f2810d00de04ac04e8fb68f8f1884347807b0b2e148c2c084c10d7a435c1f8801b1f7a43c47db812b00ca033c03380f3021a0f8c37081bf1c16342c5fc87070e961ca408a8c7b163626143e3481d996219246624213811e03b47a985951f79023e039808f0426199c40e86a91c5e2d7240ec073011e199c3878525042643cc2cb80df052a1bbc2c084c10d7a2e545b98e2f24de1a3c3108209040a05c470191c302f24634079810d1a16231c3708255141241ac3e346678c023d0a13accef15e6339c5dd8cde842717f48de408f80e61af404786a9244218f43478621021a084c09592031f6d04ae2838b76811f01cc29182610d7a2a0c7a7868f0c42435c73f85b707d63edc11e808f04ea084c1e840f9959e129c66283071a0d023e2cb85230a4a2f1c67f8a830dde160426086bd0a161b7c32286e324923f7c08682e905da016c0158071025603e485a83e30e0e1d2c389808f161903e6038817902d6099c8c688c7169e321c2d2869901f22fc456b8b290e022fb207cc16701f21a0c333881c969f2dec6b890391aed231e2ed8335118d04ae5a790b5159e129c6c4812a969f05e40b5812b169e321c64c85db19de2bcc3808b589933488c4ad4c8786be23ca5a7caeb169e1c046634c63875a06fa62eca7b0df1306677885d087c7053c1f144919a162b746698c9f197e32b42488cd306423062628c6bd120b055c7f74495920a125424d88fc988716bc5984c218c421c6c14c49858c922d144c2898696e7)) (q (ReplayFast.packedGroup 6 0xdfc1c082f706ae3f7c3018edc800f001c582801502b63e14295869108723ba200ac0070a4e165c2c08061043a2c1404e80b304c21af436981ff0c86111c75d8ec51c4e4a7c4118015094a36ac1488f6b04f21c6c85c817922661d6417882d704e62e9c02980e120dd0bc6509833313e107fe0038061160a189c10e809b016626740ff87c70d5218f425282f1011e16ac2d68fe715b5023e35e810d011e459a178ce251cbe0ebc0b841ff960a189c178899d0b661b8c10e86bd03fe3d4c13c8b0e85e31a1c60c8ef512f907fe0038b050a4e1af410e899d0b661b8c4b6867d00c202cc37080e517961bbc2cb86270da62dcc0ff926f1bf6380c68591330eb20bc4256881b18462f320ffc6e101ca160436984631fce07fc10f91330eb22f842e845b3800e2c1410e806100ba02cc35e85b31c4a19144c845b38d7a16cc33486df12d916ce04d86bd0dda181412f8adb0b6607fc08683e8933b001c2938b050b2e087404e862701661b4c4ce84390f8e14ac35484a502ae03944f58a41a2661c1c438499d800e3d3c29386d3226622fa4c8c6ed0cd225b682c84631f65249e3ad8e0685e32a445348aa1152a0bc4528481b8bb60ccc526470980a603cc83545d1807a342c3ac84ad07c62fe4577802f00a512465808526860f0c1c4e7421d8166001c369850b14821bbc5828627131e11a44bf829d086a16bc2e89133124224ac4968927121e19fc40d42119322084424b899c825f0c8c00540b3800e2904377812f080a08741498491094a2f2c3e380b289231b8c370923d0d2225b2059ca41094a04bc00390a1080a08747de8453051a0a1c03085970b021af45968f6b202e2d445b98221092202cc3348cae8923129458340b395f2342c1f18c1101662b740178b1d0e1212443dd8649095632f423a8cb6965b29042cb8007025e1014850821d1f7a09fc14686bd0ec22c3e89a9170880b056c7e5421d800e2904030805d025e42842cb8b050c4e1c3c4c78469086a14ac0ab8405152e08743e386a9094a0ae48e9421d9482001c2cb90a1025e01740308b0508d210d42958157080a0a0480486ef1e9e0874657440588d21c3c313898f1dea43fc4bf86bd053216bc2d981ff0ba2392c08686e1186e08848db80c9161d09d66858275080a02ca587cd0b0da62bc4583cad7078e37ba56bcad717b92bc689982548e8f2bc45dc8b2f00021d1a4d2d133134a0ccc4c14265807e0992577c337078e2cca4b9cbbf15de0cda2c5cc111852132c66d8cb50c92335a036c43522290186036858a80bb018402e852a8ec319143718643236d16e617c8318843b48f433486ec825f001c52090a10dde165c35e812f050e09fc14985b908721f1c29586a9244218f4252815b02ae18344b984531bf21d8489a8e0501ca27ac1b88e69160e34c460e86d304392c1e3698b4910be0a3c63f49738b72001c3e3812f0d7a0a4c31e807f214202822dcc12f14821bbc582829304fe0a3435e8f4f195e16e41be866f226a1b8c388412f94821bbc003812f160a1884348866912fe11a42d98299152e3d641be41439a162be4384412f94821bbc00381430cea1b8435487c7160a25fc387846906b6112421a812f04120df23e3c4390bce162e034852a828729042cb80070d7a1484582862712fe4024387898f08d21bb421a89710a5601a403189eb1d022b140a185e70b5e474c951829882871bbc2cb80070da630647a7843706fa0c5c7ac8143043b44cc3e389728287050c10e858a960b001c5208b018dde152256acbed159f301c83188c4952f3fb4503852a9483001c293496d8d7a22c437642979de20a5c343476184fe0a4c306807f051a1124290876106f90c5e18b885e918b2f240c3817b18f122961448e1c8f8f0b5c5c342db90be0b6c5d84707966a217a2bec36b11f101ae2fe860706160a62003c00709aa135c35e806b0d5203e478f406b800e135403584d70a460cb2039c073044d10163248c0a865b188486b41fb8d7a1aa46f58073861a09da003c0731dae001a05cd06b00a70f1c60f4007800e01cc03586ef0a46160458d8643003643c4600848f0d521294300844f0142019406780ed00a63f9c62190c703ca3954347897101e629fc26086bd0da61a3c7a7810d161e0cb418b906b175615f2029c00700e601ac32190f1091e113c05080ed0c16180424585231802102425286a90dde2c6c35e828d0172173c164868f0b7a25c402940b98a4630043218405091d001e03980070053189c4c7400780d6148c2928073000e00a40fd920d01721aa410cc82323f502e6292852303f6483410c8667052a16bc01c862101722cc2333c24119fd08660fd920d0c861af4347862123c63edc937902b049a37320fdc48517e2199a014c007008a01ac291852500e62c6c01490f30272009c0fd86690d523cfc20980bd159e48340378205160d07ee7f281b71e7d00a6039806b0a46160458d80290cd21b8435491fb1046483421b8b07172a363a014c00700d61bbc291852500e6190c35e802903f60864383837d24de3c84129916d1fbd1c1e3218e2e851f0b5c4b642198c02113c2f28cff18862c1a0fdca83160900a60358073000e1bbc58d86bd00521a1c838828f03f63d3c1be41fb81be3f9426086bd06e240dc1a583471fbe00ec0fd8bed180e2a5c82d402980d601cc7f280070dde) (ReplayFast.packedGroup 6 0x1be41b984c107620b0c24a8b250399027600a8af30012001c5b981e10dde3cfc18786910982381c796831305c619d433c9299039a045c6f18fbf013a128c3ca8421166a129a04ec09d1a160872187c009000e0784377837f05ee1a4400a8f3f0a4616045b98af309820f8c18c8b95061e2b4c8fd8f5905ca378c06f8d0b15f2363c0b6874d043a2efc4b98b38861f002400381e10dde0dfc17b8319172a1a4400a8f3f0a4616045b98af30d7a13347ef8b030dbe378c6c782e504ae1f0a0f0c6f9156a001c5918009002a3cfc1458b7315e61be426086bd051e1b845ed8495093a0efc5e240bb89aa11a200ad20300121a440038015099e078437789df0176176418786a9094a37ac409838305da4a648108fbf067e1e043f09119204d0c3e05d800703c21bbc4ef8009002a133c0ad90e50b2e148c2c0811b09aa1a445b985e7172a019c541805f0476435c300860307b60c3c80583150772204c176838325321d648108fbf067e02ac74789c524fe2732187c30d06fe07c41d68e7d005502ee0048015061e02ea1dcd1b7214a0ee2187c6910d7a1aa407c40bb8176002400a81e102b6439437785970a460c3a1dcce7d02ea06ea187c11b09aa1a4435e90d701f2180c37092e51be22bda05dc009002a135434880ba83c3078413e40f989aa03e47a2427d800e2c6c38d41e180121a4400a815b0ca2135405dc3110b750056004869104fa005405d83ad075e25c40f042e38626381c2d78b3a83c3165c00380090d22148c96086ef022f0b942c083131c0e1d640f992990e063efc24b89bb015502ee00a8009094a02ec5ca8312817709f43778597002a002426080070b0205e470386752532204c7df82e50175005613e80070dde0dfc1d684a500120bdc18c8b950b2e43ec3488523258214942c083030d7a081c10080150ce61b7c8fd8bc31bc616c40f092d31cd233fc8c69027022e0b5c5d78bc50bb6125c48b401586fe0bdc18c8015061605ac283427d8b7e0ad4004869104fa10e414592c10d5218f425285d7102629fc69685b884fb1be400482b50d7a09f437083af052e0a3a13ec00920260b34348850b094a0b8c33a8673063220ec6f1852d02ae09f2171c6910d7a1bb44828760851f1a445c792b51c65002635e800902b6047c08082270dc2002426a8469061e148c1718af3099e135c0ad811f020237ac00f905715f60ee42f38a8300ce411c06385fd239a2d041478d1487730c3c00386ef070200240ad811f02022bec1aa84d508d20b8c579801f20ae3e241dc81ff00621c1c7218ace861f00240ad865109aa001c15a90651e890b8e00484d702b6415c57d86bd05c6165c37792e504ed0b8e004905702b62bec166901303760ebc1874291a096474a009c0cb138e031a004d203001212b42cb80070dde0e0400982e5057a397c1d78f891e7e073459a8c44839b21f419988688027004c79f84ad0b2e001c3778381002607347c4875903fe046416c826791320cd444241cd8702397c8138f3f17da0b5c13c81199a5e32c40c38c2e815702ac6978aff1a5230bc27781f68027002437086e3095a165c00386ef0a4616042608179075a0ebc6ff80130d1e25c2009c3810eb23e2406f801307c6175c055904b039e0464029401387c60e047c480df16e61d6440d80ab20962e540298c231a162be40179186801312b43778597000e0e042528b730a46160426083b900120b945418e5f1f12004c79f80ab03fe073476a8b34839b03843838c07172e1e54171842b17fa2e741128af9039907fe437849710d902ae6638aeb198602ac606401385ca19143768675094a2dcc2928581098205e4009813921e603cc01880e120d60ef45e9403198ca331c9318aea802743ec0bc84c107c606fc73e879505c63f24112823d15f22ec40f8803101c204ac19b80f3085641ac5eb4009895a165c00386ef0702148c29285810982002479f80df094a004c7c48185172a019c0248ee710360a440658b34830b0ee413981850175004e72f902705ae4b441c8838d10d10026256859701be1bbc0038381094a277c29185250b0213040bc8009024e07fc7c480bb172a019c024881b0c8a0b1c09c824300260b641338893111a224427a889490370a4402981671386273a05dc0df077209cc0298b0d029e11747ff8dce801312b42cb90fb02f2037c00386ef070212941dc8b730a4614942c084c107c606fc40d8f8906f60a8440980bb0cd201bc6c78225172a0124018800915f22ec419b83bf083a358a40dce7d21f6412479d812a895b404c25680070e372c8c4c945c195c230aa2d9cdef181512b600386bd0df20de434586c70b6612b437186e106920d1c581860d1fbe12dc2288021217512b679f800716460b3475e82b5098212941458b73094a12b47698b510442342c24a8255164a2b5a256ce6904b612540658b41095916ce1668ebd000e1be4363868b06f21af41d685b3069e0d340b58a771cd618348db86df0b823f7c62545b3875a39a40de81bb0192055c5d4454790fe21dc2a3886c895b086c5a28868864b097406441e1869e078430642f1a3ca45145fe429186262b341928cb084f31e9c44d8369119909ce40e8cc884b30f1c568421d81be2b3c5e641ff9e7604e20b6c34b06fd02ce4a5924b1275027635e810d0cf605b412c80811eda0b246f18312802b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x206a02bc64307020dfc34883ad226e37ac305920a80a7002476b868f000e00143778b1b001206ec1d6837f0372030c17280450a4a148c05e806f017e4b942c081790c861af402986010912015c59d84e31d9a141c2f281fd1e89015e06f84c10d7a169c2668fdf07d616c4411875b19261c2401d4053800e00143778b1b001206ec1d681b9008a149429180bd00de4b942c086430d7a411c1bf81b901860b9406f84c102f2133402b80131f12121418a875900a602ac0b383351399001658d80090c861af437c868b000a056c872852d0376451c370860100e61b42002c6f90d1600246208005013b111c71040058df21a2c58d80090c86001c35e81b9037602fc37083ad000a0a2c55a861d06f2015c02ec4e3259216f2002c6f9156a002458d81bb075a1b840dc80c30df21a2c0038b230982190c35e86c706f2015c59d874d063234b468589c10009015e0dc80c3008a13347ef8d21002706e405f867b03de1832004c007001207ec2cb805d00c24284009815b00de3bc421c80571f960bac0a98121003e031c18b83ba80af004c0ad800903f6428437785971f96048484692e5003e0782009c007002602747ea805680273cfc009409d801207ec8508597000e015c3d18de5003e027202bc1fb0012018402e90a10026055c037843508d22c02009c013000e00240fd90a100c20bac37785970b021b4c3d180cb00ae020476980c9036a204c33a82731cbe381c7c49133030909ce1bf926704ae30da065c007001207ec85087a300c20bac37785970da61f1c252863d0d5205b414b8469026e187c2d5808e80af004c0658e4921f21a1c0658007001207ec850806105d6165c02b86df0dc23b9411083bb18d217044e686490bb62d1446f40578196004c003800903f642843d1806105d61bbc2cb805720121bb40b683bb18d22cd41e0827280af2dcc0658013000e00240fd90a10f46018417585970da60eec377858100ae05b414b405798d208cc1f180df16a2170411089cd00ae09d42f085db10a62bba065c013000e00240fd90a10f46018417586ef0b2e1af436981bf18c61b840b680cb052e0a442d58468852f44cc3ac890f092e23fa065c013000e00240fd90a10b2e1bbc0df816d25ae018417585810da60a5c5b9822122661d6448784990ba1004e003800903f6428403082eb0b2e0bec06586df0d521b840098b410775032e17d8007001207ec850806105d61bbc2cb86d307723e5c06580c70c8a008c4d286ed21f20b0c2eb87c7159e342c57843b9800e00240fd86ef077210e43e3842105f6165c3698a40884318f4252838106fe0efc69385d723a60f5c2e443bf87020dfc17b83ab1a5a0c621dcc2fb000e00240fd90a100c20bac2cb831707720efc6f2802321f21a1c1dd43bfa01211a477a85d3077721e4439887110de1a0443e43b980122c040fd42fb801207ec85086ef0b2e4b940dc81e11f2e04dc580412f828a04ba148c10d026e05d213ec1b32169028e03d80a28427125408b41fb8012149a0f0d2bf037104de22587ce8233164c8c34117a0620f1c97340158896022a004c00700123f5400a815b21ca045c3d4807b01fe05bc6318174822f00540ad90e5000e00247ea92390372045c38381cc822f005426784d703f604dc00a84cf09ae07ec0ad84d5000e002405380a500ce007c08f83111e89005600a8119000e078435481170b2a0a4473241e1802a04de73f80cd972a165200ac119019a1bbc2cb800700123f5426090a9014a448400f809d026e005408b870703c1005605380cf224242a47ea86d300ce0c5c0f0821312c609cc00a8b8705b225a42ed896484270bdc26141e192f225ec24b8758823303343778009000e1af41bf838105ee04640f0816d069e09f489a821284fb1af42fe86050dbe0bea0f0c119019a148c377800707021a44960837f05ee39a40f086a90c7a175c696859483c339fc45985e68233033429186ef000e0e0434892c106fe165c29280091faa130436990a9014e029489092d31cd20194010801f026e086c7758317132e25ba066c009000e0b340538de50896399204ed2b1037100566b88b7b17ae31d46414009a4060274066827d0dde00540a98009099e2bcc348800703c21aa46f584a51a4e05c41d89299039a1c1c7df82bd0eb204641e38030862b00c466241e1813a033413e852309aa0024003831505ca2a0c32281e10dc2402c6f1823d17661f0a0f0c5231506078218ac09d019a09f4377801502a600245798007077217645ca8315039a4a642418fbf05b204621dcc09d019a09f4291801502a61354579800907721b8434890d70c0637c40b8830f839a2b3c18743b9813a00240f0c69101f31af407c40cd813a133c004869103f61354188835d002a054c5798007019a148c377837f03c21b7c37083b9150616ea1dcc6ef0b7617642f380670476411c3018357058e3b4c4a38483231a0b6472085b310fd0c3e60583bb19f9078604e80090d221af403940cd813a133c004869103f60c4426a828b0b750276066809d0012045e778869125820b8c34340cd813a18f43548ef100121a4400384a5258203342eb82b905c9033604e8009002a129431e86a91de22bcc348800725821a1c2eb85e5022e14943778da106fe03c41d580cc822f0274354863d1de2002434892c10bae005457984a51e7e) (ReplayFast.packedGroup 6 0x31645c580d5028a002a0b9cb5f08ee34120b3cc53063e30b2090c0ed0e29043e15e882a82174b2c76483c31981015e0038c9702f6323c02b864918c1042626b807282072c2c58c8649162904065e88bf50c922fba07cc17d1701032e43781ff10ea21cc2e68878818f172c77c40c197a2132c6a340b9a5c602e45a58183181102e60be817b167d02ae1c08d2706fd017662c8bef1612454202bcfb518f9014e16b865280632bb43d8400986ae0dfa003cded19810016004803102b63f2c004803102b642840028153000e1af457986fb02421a4408181011bd61f1c29086e100c20bac1874009801200c40028af3099e135c26a815b000e1af402e80570a461bbc04c80530dc202e4080827700e60be417b83b1018202ac0638715057a2a0c02d8db11591031e04c8469253207347df8c73062902ae01884d700a61b8407c40538062017402b86ef0a46002426b84d502b600143218007094a1bb40558053172a0dfc86b900b0c02047c2448027241102ae004803100ba12947c384d5000e00145798153061e44447a2405d8012133c26b815b000a190c07f8afb02e23adc8488e4902de0bdc72a80811bd6482424640578062056c32884d50fea1be2018c031000a05c4003805d21420014018806105d6015c05587b5075609cc72f40ab8012017402b90170a9101760028031001202ac370868f00b902ae0188009000e001405580c7010205bc08592810c8605c48488e490dde148c2c0809915e642d425286ed241219a424486010c16282c1a98381174216dc3e18d8e818f00243218031000a001c05581711d6e4244377858101322bcc85a84710d7a123c7c38e5507b21294354810b02da349c7ef8bed166a1d1a055c6f916460b34345805d0d521b8405540b98d7a19ea02ec6430d7a04348488eb7007705bc72a8d448063001c01880090c861af401d8031092100ee04c80188063001c01886ef16460b340028af3001202e479f803b0516187404c868b09822ad476b80c706f20ec4060864100b9031e30e86430d7a39a48cd881f0916173c8138c5505ae2d0a01dc03b0172001c01886ef1646001457980c722b60ec416183170399031e01d80b90dc2001c01886bd156a02ee1478378807700c450a86ef0012190c73480b90dc2001c00282cd0cc2190c35e803a8173001c00480310dde2c8c00282cd094a02ae7c3828b0c861bb425286bd23f6208c24486010c16207c61b8e32806300140048007006236e4172813b1cd20dfc57984c10132030405582b9057a3e1c8ad82e305b63e2417881cc815736e4172813b0c8612943768f870cd219d4339804522220adc08784e310461d4a018c0051e7e002476b80070062002404c800515e602ac1bf82e31f120c5463981cc815700240028af30062001c04c837f09821d640e68acf165100c600486f9000a2bcc003803100a61a3c37086430132148c35e80ab008a02e46808f0d09c619ec2d3835105fe3f0a05cc6bd07020d1c581834911660c6425c85e7040216a47cf40ab8a4a03c42458f870bca00da029ce690c861af425291371f0e019c301881e806300240038099000a2bcc06f84c100621a442698ad5185100ee7c3881f018a1804011920a806339a400380090df202640028af30a46160426080ab0dc202e402280531e5a3c345f684e3159e3824018803b1a5a40aa029c6e1000a2bcc1f180071cd2002437c809901be148c2c084c1077e2c0c0298d0b099a00c410e8af915a625cc12c8b3881731b84734831709162fb40298f2c8157190c25286ed23f6208c6c7405387020d1c029403181be2b945744005800e002404c800500ae190c35e8030800b00240028b1b179602ac0ad80ff15f602ec73e80b9152605d205dc643036a0eb4247844f02e902e60038009000a026458d80ab02b6135426b86f90b02148c05c80ff094a078c90483cb05ca037c2348471022e02f493a80bb07c20ef469a40bd9b4a271205dc0df24ea0f8465a40b98c86427c2458489008a1804823806e81570024321800516362f2c35e80b90c02113405581db0d1602ec2429209037e1aa445840bb8012001405c80ab0dde0ad40038b230d16190c58d809909822f2c24581b5018612943768221051619cc685883b04aa1f5c5ee40b98c86122424781b5094a086437640ab8012001437c85250a46001c3218b1b17961af4300844d015612149048c630d521a3c8b340ab8c16190c84f848b008a06d4061806f0dda19d40558207063102ae172838106a60dea002c0050012001c04ccfd50c86123c80b844f0149014e35e831923e63b32002c00500a6015e377852680a71af40048643000a00c62a4801988d225fc223843519420f3c2444005963600240bc8471000e1af400285810a461494377805309aa135c26780bb21ca06e40dd92e5008a02f405f80c3075a01bc172837f044a09dc113875b1a420be494c83db0812088c3ac8fbf006200640b9845d15bd014e00285250012190c02981390212041c02b84691d8a134c6f5885480af2c6c0038009000a1bbc29280530272009c084810700ae03cc2c084c102f2190c04c86690d223f9440982e71f1206dc1728315158a02e204cc007000a1bbc58d80090a4a014c09c80270212041c02b80f3008e1604260817925a6315c6f580bd01860d541f782e501be381c7c48099047e)) (q (ReplayFast.packedGroup 6 0x2dcc0ad805d0872019c5ca80490c420dfc8058297001501760818c9703c6220c0358c591ea22e2a029c0051e0a006c26a84d71dba00f621c90d68037001400d803d201a3cfa01ec03d000a017401e801b00a60404076815720f504060028f050036040410c81570dd60b3488e410180a600f4076810b003500f60bb80051e0a086400d810104223cfc0028f0502ae04e4013920901e6009480681ad036e088c2cf8007030a00f4293852d0292130420c8d0b140108460bb80050036055c3758605223a10d4732852a82ef006c0bb81791e7d05de00d815700a6001478281770b3e149c145852d09820404003843523f620cc0728139030a03cc0e5906a82ef006c02980eb0217055c8398138814710e4541401b84aa0014782801b0432167c0bb401b861e014c10e82550036001408580ed000a3c14108859f0a4e0a2c05c807b0146452c5aa418b8316061c59f421d800a014c12a830f00363c1435e859f05163dac10e430f84aa006c002859f2195095602980eb02ba006c0ea410b9e0a0952035c6e7246e48d200dc005201a01ac00d805d8b3e30e200dc00500d6042c029801b1fb60014035805d1c2a0bee1bf837d051a0c6202ed00d075a0174631401b80d6006c002900d00a61af40dc8fc70c86111c0fe8fd480d700140ae801b1e0a01ac3e3852b086a447437286691dd108ee487891d0a7e244a090c0d701c62dd2035c00505f6006a005c23b0015006e002806b00a643c4002805300360b547de81b88037014c002801b201a06bc02ed0df1f8d006e02980eb02ba1304002900d1e0a3e1c5b9830f0036148c0908fbd1cb24b3c8c682d72049006e002900d1e0a3e1c5b9805302ba0c3c291801b006a08940758f811f7a130402e828316a9017602e92ce85bb1894807405d85ba0b5c02e86e7114d0c3e7f98052860b001417dcf050537086473f4053800a014c2cf829a80a7014c0028f050432057423482cd886a39fc295429b800a3c14029821902ef39fc2934057983633c40ce8b5a80a7014c79f80051e0a014c02b817704ab437c7c382bd05ca3fb45038a848423043c753882a83df478c591417783de00142cf805703de014c0028c391646386475382bd23ea0954334907680af014c79f800503de3c142cf828b0202149c26082cd0422014c02b8ed30f6a020441990df1c320b0c0bb91fb1a16208c57c829a80af167c02b8b62842300147828f8716e607bc029859f05163cfc2cf821d04220bea175d0a103a905de07980f501ee05dc604429b820604045848bb701b7036c06e8d56852b30d46a9819d16dd09a618286e883df057402980051e0a075488280e700ce040c0028f051f0e2dcc02981e31e7e0bea0f1c6e708ba23f2036c06d0b9632ba029c05302d30014035ce150a91014e02980051e0a09a4035816908722a0c0854169800a05a40da8bcb0982001480681cb000a167c61c81e282d3403437490df0cd205a2035c00504d2014c85b87ed201a3c140d490450dd21bac86f86690cea19cc5b98e07107640040e9806b15062e5412f82632542272c17581ee80d717f40358f570b6d09a600280531e0a09a421c8a83172a0a5418980050fda3e246998eb5136d09a602980051e0a09a441990df0cea0c540e58e070b3e2e22134c053000a42dc02f80051e0a2dcc02987ed0982403414d86911c0e19d46288f4f05ca09a416c92ce853700148068f0516e6014c85b86d3053636540d6830f05ca03bc174823d16a90c3e64b918d118e2e4c6db869d05f50a6e0ae8053000a42dc3f6900d1e0a1ba437590430cd219cc2fe8607107640040e9806f00d63fec172406b8c0e17f414d918d1f12231c6bd4053800a014c41986750ce619a441d90df075a0c3c5d08e1500d50c560d78f8682d30c545e58168862b06ec2cf8c40861f0c3c345837c82d30b548db405380a6001470a816885ab167c1664169800a017e2cf80b280a7001402991fb0dd206a4002805323f61b9430286070dd206b48068d9516763c145b981690d22138c04584b900be220c17d86e711f905a68fd86e90dca0eb42fe8e1f06f9014e0ae80051e0a2dcc260900d086a1334269900103a605a402981af034e032437480830cea38540048ba11e9d01ae7a7837e80a713040298e591e0a1af41bf8f4f15062e8433a806b0dc9014e80682f706e20c1c5d082e521e6040c0808053204e0b545848b751876353c5898d5e82d305740028f05201a0c3c1d69211060e1bac33a90f3069e05a40b585fd0d921f2c02f838104c210dc029c103204e3c8c029430fa4ee0df2183c3ad24220c1637586751ec90bee5848c59162a2fbc6ce8daf16262e2a178c47521dd0bae37389ba85c71844681923285b706d4771429791061b9c53c89ff14c63d8451442919812061c64a428f9d523e3213bc8c5229107c60f8852a847731641918d1e83df07bc4e741e783ce18320f1c185000e040410e906f03c507c621a846880bf10e42f387c7172a017c11d81f1025509d670a80b2843b001c95e90850c920872139c6070bfa0a6403590d084b3037407180d7158d09562a38495043b4b64674421988721f1c2f3823f0b2907fe7df888906da23e20f5c1eb043507f6313827f0c1907ee1de8cc083df0c1c1828bbc83c7318461d864918b1076e2fe91dc830b307456e414581d64022005cd571a3e) (ReplayFast.packedGroup 6 0x101c85780130eb609ec3fe8261004a2e242c981f48113122c27e81b88063019c00c84b501563af414d86f70df2019402d80e713621aac36380310382129437681330c0e181404590bd03d204aa018c01901561bdc3558813096a0a6c4d884e31d7a01940448179035a1b8c1d690b1079e1be436392a50536125405b8c5d06160be44e085b71fe200c205bcdbf092a3db4228860d018e07ac16b80308157022424a811700321be436384b505361bdc4d886ab1026138c95280ab008a022428d851d036e1b8c85883cf082202dc03789750bca175205bc045092a05e403280b708a21d6c30680c703d6009601280308157022403380190a36147425a8179037a03c414d86f709c61aac40981b90dc646b44d88e7b09fa04cc03786f90d8e4a9414d84950ffa175c05585af01760de418180df1b7e24cc4e08b1f25aa413c63b40bb98ba0a6412783008157029c05d408982d20062036c6ab1fca06dc8584019846e006470a403d891613f40e04019a33e019c00c81bb09fe0a54109821d20121bb200cc6f9053602240db80670d761b1c05580c30dee1aac37182e7003201b41bc81b10b6a00f428682010c7d06c621a804e80db006414d8c5d00da10e40278f1f21ae34b4728406d81be0064036858b03c628aa055c6bb036e1bdc35586e31e3a3b3c0f0408980ce0a6c37c86c7037204c42978f8b086a16d2033c0670112069c0da81b123ee02ac7ea8fdb03e2056c07f8afb1e223a2a0f8d0f11faa09fc149828d063249a42ca821d046e1b24334866d215e1422055c089010202ac0ad80ff0e5e2bec0ba837305a902ae14584c1011206c40d38067036a05e47e681f081130a2c033808901561a2c71486c9052642a20b4c4b5024902ae044807b0516147405580ff0e5e2bec26b817506960dc47f980a505920172055c08901663fcc1458089096a05a427f80ab03b70a342ca41699fb606fc1a582fa8113019c70a828b02d20b7c04480b3028a3af2044c4d7096a0a7c07f81bf069605d422780b309ae1cbc04481db09f6124a16fc28b05bb12d410841698516146c03381690d5647dc782834b036642c48c8841082d305a439782d588d202ca14fc4ff04aa02240594211824a02ca0b4c17900ce0a2c26082d5034a06a410c8169162e2e4414f821085ab019c10c8ec08517019c139ce15046d07ee7e681fb1a7d019e13981b50362020414584b50dee1aac7f28813094a1bb464d80c90bfa019c76e428b84e602040da86f70d563f944098f1d019109ce139815d05360b547e8828b15f50b56139829b0352069416a84b509c6326c37b42d5a33e09ca166ceaf091509ce139815b15f61014348828b861a12d44d886f684e70a4454c848b05360a2c14882c9096a138c1398fdb0de63f7a139c28b096a0a441648255254a1bdc086867b10261bb48048273092a27045e2428b85160a5e35586f685170a6c14b92a50dee1be4371828a852f2a64164848b052d0b2627f81be852f0a5c14dc6c50df10a5e0df8131020a13e412a852f02ea10d403d846904250a5688186f685231bdc37c86bd0d561b8c362828b8d8e22c212ac6bf1ea9087624f82198432087448f8555122508762a9855f128908664a689150ad624ea0f1c2d703c508566d78bef1fee3162057c077015d00664c790090bfe0062108cbf3042a317a0f8cbd11a7e48bc61d41ef888e447424441e3915a22a4455418583fa37920bbcdaf1ffa357a0b4cbef1b0648bc62c4049891601220a2c14520d904963479002811303fc26a817500e602242ff846c82170e4c4f64103866a22ea080c1011222244c2b88930820324e44a28565123d03b671d8e3f24e503362f2882281971b1c35d90f11faa118c066827f1c8a37e47e340bd99de32f43248ce4814f08145aa40a185ae0b644de407d85c20b7c037406180c22534956893880c30e7c956929a80bf21fc440887d0c2246e202ec0730bfe1824233402585ae36fa00dd0050c9d002e0058c711836064c678400b852205ec0c08c5e800b0094005801b000a20cc334864302b6167c29691470c02111c364805e804b002c00d800521be056c782831524763e1a005c005004a149c2cf8025000a002c02e801b02b60baa02ed00d152d009601280050b3e006c26a80051e0a002c05181ee804b006c00580ef000a3c14051815b03aa006c00284d5001640348f182e48017001400585270b3e001400d815b00163c1403e805d0a5610d4850806116e604947ce8ce1223a17dc012821f1f3601ac11d407d80ba006c0ad800b03e101760b4800b860a001400d800b00ba0b540ad80a1014e007c08f8f5f00bd0176005805d24a2006a02ec00b003600148068fc7209a01740dc8c6300f90176005801b09ae13540028f0500ba10e410c832d1f0101760058e7f000a40347e38f0516e63e047f982dd231a01ac029c33311a90126441806b11f9002e0028f050536001470a800500be001470a80051e0a006c0ad800b03aa019c08180e71e6e148c0a984d709aa2dcc285832d21ae16ec30181e31bc60b2406580bd0529002e0028f050536001402985fd0dd6002c0da81a9003640340bc84d51e0a2dcc2cf828b0206001c05990ed0c4a270423d400b800a3c1414d80050016167c13a400b800a3854002900d00a617f43758d95075a0e0c00d86e50c1e41340bc84d51e0a))) (q (q (ReplayFast.packedGroup 6 0x1248bb4045803a00a434584b5006226c400380a3094a0d1c31e86bb0d56042459d804500920ddc4528f6d07a101260228007003a00a401890410d160b948cb81eb16c5011600e86bb005200c4355810902d100c600e80290dee38a424a82191b5d00a600e8007208207a454686ab1d8619143769197053607ac018401d800e08dc28e851b00b633fc11e8045005200746138057155d007600e8007046e147428d805b01d2011402e86f9005206c402f8485090e012415b81ee80bf2a04059405d803a1be471e800700520edc02dc01d0df238f4003802903620d7424584fd0032017402f404985ca07744524029803a001c82080490196030c05f82e5013e00a40594049800e007402480c321060b9412080a7000e012400e80c303d101260038049208200742458089009610c427d923d02da0d2c144805b1c7a01cc28e807d076501ce00e898f1061016e34886f50dc61af405d4049850e490c1d4837e803b08dc28e851b000e00740248045021e3f2476a81f08093007400390410df20d74024805b069637cc41483b480b747dc94381b700bd0126059801d000e410411b86f900920a1c8bf82411cfd0126804882903c615dc43b8cf1172205f464a401d800e410411b851d0a36007402280e919fe08f40248c27248e39e48cc805780fa499c26a82d48093001c11b851d0a3600740598fc901d201140248009050e1c3c03e844b0191012607482bd05ca490c0fa80c8803b001c82086f9003a2a640358184803b08dc37c80072082016c613801d00921a4456284c109ce06cc05c805703c61354039888309f601ac53a4049a4d20df491e834d15320b247ef8048803b309c82084b5010e1a4400e82c9037e0954099837f02ea07d6225870e803b309c804851d0a3605b41a582890e1e18248e1801d03e9021e934837d247a0d34164808680b7001c82081b900b606f402380b3046e1be428e851b000e07d435f83470752490c04341f586fe0a1c03e900910520eca0f8c82b03df01f400441eb821e3cac09a41b182ba3a4209ac1b1026907a65038fed0a5d078e0f18ce90b0e36ba0f1c5850b2633c20f0c2e517f6376a0eecaa31565066e75f82a3054e2d9a0c5c18b033606440ca8b3e83372d2c0cd8c0883172e04629818f19150616029891a82ef16340e74135830a217c5a381871655032e54c848a818f26042af8988817b0b5c31a405795822ab45598ab103ee2afa00cc01900ad02e624a821519d101760ee80ca8033062c90040138c3e263a003c01900ba055c00380130166055c27f86bb0d1604d202ec01902ae001c27f84f9017a004c02e8ed7249e055c05c86911a4e47d406381348173415c092405d82ae13fc23492cd09a604d2003c0bd00263ce47c5800702ee161c8d0401983c2006400981d9017a078c26a84d708d2017433884fb1ed601ac0f7916b017221ba0f1c2371c5217dc7c241e1816602f470a401983c212d405e801883c302f413941b18d561af48f740bd8dee1aac35e801303b202f425a81090362440c092821283631bdc35e86ab017a042428e84b50362004c0ec86e305220a6c37c8b03026a1b1c85881e117aa12142a241e189c60f3c0f081e310be06145a341e385821834042812508a107860f489150ada24ea05ec6f7017a10e47c580690bce129437b80bd08723e2c03485e70c7a055c78e86ab0d7a06c400981d905361be436388b104ee2f540f182c31ca22d4a05ed1a11e3a1bdc0d8801303b2078488180bd03d3155c2b0891283c31be436391a10d7a1b8c05e85570ac2244c491853d088e02dc4c740bd839202f20eec1dd129a15bc49d41dd8aae158c4a241b1836212d437b86ab0d7a004c14d8073024a2d8a0dbc9af0aee28344d041b1802600c20d1c0d31db506160af91e482b7184c22b41458ada068a098c14108dd04ae2248630822f05540ee41038c5e457a078c6891e79039631987f081b3036492f40df9a7e31f40cc8d5e819721d4440855510ed031e5598ac10b0e15da05dc48b059a123c0258d2080cf019c69d40b780fe0612055c3890ebd019e8a78cb2806321c443a853710ed006670a8210802700647f980310026135c26a80190a36019c05586ad00b60cb47ea40ab8062004c26b84d500ba02cc35d807280b713fc0dc40138062004c16e4031846e004e70a86f90032019c35d86c500261bdc3558073096a1b1436386bb09c600c47ea80cb176900c637b86ab096a138c7ef8e7b1fe606f404486e3075a01fc0188c5d04fe3ab456c403180fe0de42f683e70eb5004e36286c70d7600647f980670dee1aac409803121e20394223920d206e190c0fe84fd09ee004a018c6f700ce00647f986c5037204c427e8f8b0a5e1a1c21a8b8e804b0f1c96a4019804a02cc00c80311c2a1be436386bb052e0f12018c025106200c4953805b0062006403386bb02b642347c285210d961aac7c5817703763e6410c405b80320a5c35d85208063467c00c908d00ce06e2012c01902b611a421a84d50a5d0066012801902d209d2012c019096a0d74018802503863af414d86f700b6039c0a289b10d563f944098643091e0e0c6908dbf17123364045c103121101b644c8333110d009601880670032022405f91e10a36147425a817905361bdc95286f913621aac7f288130c8640dc3638e7b131e01bc03681b7090a) (ReplayFast.packedGroup 6 0x22e04584088373032435389388117289c045843f01460a1a093c91b11d60cd478d88bd14f62232014c6ef0052049c49f8945128203c44788a15049d03c631583350716230c82f8a7b156a20e4449835d0ed21f8430a82d90492228c0f980f0824f45f420c851921d6032401485970d82142c3158427073e24d436a8839106e20d43b787c10efa39cc09381bb03720e0c0548e8d0a660ea447b8eab11c5109e20c851921d6032401481790b020ce402b8421942a4a5219cc2d90c2a18ac1c586d706c209240ad80ed0f16201c7d285e10792193c22183390ea110661ed806c881349e446443db94f60f640f0ca7b00af0cd41ed40298dde14640af84090052439c285917d019229ec0af805711220784008890102b6466c477401194f6224431586231f7640ec1ae88ef071617c400841e1887610fc732890080af057c25985670146471421d843f088620dc3e084f107ea399453d86bb11fa222c30e919b1cce122c0f082d900ae06d469d40298a161464377815f0812165c01488cf0dde0cd44ae4417887610fc732890c8053032420b88cb12aa0e7c49a862b0daa028c3908837087e110c47b87c11212246c8fc8e731f7602740938028882f105c19a88c8882f0cd446080a3087610fc73288ba88170cd445b4409927e25144a091a714f6224c55a837311e20e2c8e08f1a84a719ac33b84de8113094c04443fd81ae11dc1fe4315a31623ea0bdd24111f503a6074831502f50fae1f589990aca268a203c333149d0fae2b4856d150d0f9e4df89e887c71adc4aa890911c6254416b843f0c261db21f0c8cb07b70ccc45b43d991c60f4e19488ca87a3254447188f7123618ec49a43c78c7623821e2c4b50a010f0e46b892a84e723948918f09204e09cc4a943bf941e0ccc4f742ab8d220bdc15543bb872640621dcc6110c2e241a1dbc38f11c90dee34b86a111c50dd61bd8375110101163218044876b190c25291371046182c90643b396c20c8c59b439f873e25021bac37510e6159c43a403ba12200ea1d2c5291b950e7e2b38934872f159c46c437b86ea24e42b4894486eb15bc2ba893086a3486454f434d8c5247221a3d13312590cb6899892a864b1ab480f840b116906461c588d0817f38ec36e80be82f703a40bd8191172e2ffa18bd21915410c560c68190815702ac1c5886a86271a144d5430f9c72394c35088de861b18ac31b8918851744cc497416d870605b2143c2870515028e2b380a284eb18e413a40a7814e442a185c38d1e990c0622e830082f706040bd430586c21d92180c0dd1b89042e90786f080af042c02b42fb9a5a16e410d42f986fe002417b90b306490bae4b0896685c33de409841678642059a16fc4d1219d05fe28384de82db05b40c4817f16950b76848821e85ab34641918c52841735d42c78d728043008410542cd885610a45f54007800e0012164cdfd08210aae25e835a8337066c69f8d0d05562dd2160c531049d0afe4bf846b1d2a0d6a025c50300963e3a14fc6690cda141211fc23f0092304a097cc17197a32ac0978b5685330a7c14c8da9084e364215ec4ab053f10a414f42b79eba385c16242a388f211d45b6429f884610ac6cb429b9a5a385c7184299884a10b46c94297805e00cc5f242959d761522149c33313ed0a4673186f88517288c1998a30847f012451641e7847e187c0f34289a26a1372143c329066a295a140c2d7229909de1ba827684ff0eb481b8675233907ae1f88595051a2d62051c4b30145048e010801f03d6048a11cc239240909ee16989e484ef47448248e5484eb0e4c5448e1b1579093e1278a25066628d2139c5db074909565b98e97082d093e19a906884830ccc522422fa01211a44118ec4843b41347f7867309c1086633f86b0842f1a1433f8a68842b18a42ed85c50b8608341fa8fb084271a5c54442118f0200720fec0050b3907de1c3928c83eb419426e41f18966110c3ea87f883d7187c0f541ef896e3cba0f5c3f10d1e42ea0f4cd75189213ac6bc41e38c261eca0eec5db1c8106fe10b8d22836f13bc6b641b396fe34ec6278d17025f03540974169854e0aac68440e981d205a4668419182f6319c0cf8bf6814f029c5f34133826631ac6678191182906c6675817f1b09065600983d281d305a4074417d9a5e2de41528d1082d305a45cb8c05031a2ffa0bdc1930332303a0b6cc7116b6065466a416982fe05ec6274135815e1d1485f4133989a300a087cea11f29042644c8511112103a66368191182d02e633984da813f02e404f40cba4b624d205dcb21017632e2064c69f017f1a8446c40bb8b1e32ea05cc5830b0e333a051c62b1bae14d204fccd10b223612043c685246501f6043807c8113093c015407d80fa4a1467540878b06161c2c28ce280fb16442c98da680bf017c38e8cf080e71bfc29a405f8b06161c676405d9212016e29c894080af28141cb8a6480930ccc19a8a20808b39542474031875a47da014cfd5037e0d2c0dc401d870e47b2003c01d1c2a00a40039041003a00c4345851d096a146c35d86c70dee190c8818fe905222c0c4c78045045e04d45b14045a32e02245d186671c6500c6014801d0d76001c0228e3d22060a6c36381e9057a0ae4018848b1ca243da022ca8d003900c622382bf230500a60188045000e00a41408b54806300c4355800705ca)) (q (ReplayFast.packedGroup 6 0x11e0168c7d1abe14c46ab803700aa04fc0008c3b0b02011c06f804f09ce146427e8d4f08ea15e44cd87e325061e943bf910d22b2351a027c037027e000409d8c3a808f00dc0008c3b1fae013c0a98046809f00dc0008c3b1572146427f84f90cf61a44536804782962f42016c037027e000461d8047005a3302023c14f006d00ee069810f034500de2cf80a71ab6000461d8d571abe00dc27e8d4f08ea00ec0d281ab035a00f47ec8c7c8077029c6ad8d571abe000461d803709fa353c23a841d0086147c0238581009e14c463e926100762f443e5802f16ea048406084ab0f7e1ee4112871322761cec585404f814e356c0008c3b009e3fe463e403b820a011c24580e71d9600ea027c0a71ab6355c6af8001187600dc27e8d4f08ea107428f851909ce055c027883f13361f8c94187a50efe024a027c15f000230ec0538d5b006e13f46a784f90a3e13fc28c84e71abe355c2c08ab901be065c7eb8b750cf6039c3488a6d17a21c946a390c916163e9c78a8a81009d00de6af8d57000230ec7b38c7d0a6203345e880f7006e05e40d58b75024201dc23c80dba49a02c2066c001209a30ea060c45308ba0ce2053c50b0b31024e88683f31a8d00de0008f7f187500b60d28dc8804304140d28f248003167c00085988027008c1ea8a088003004c5e88159000231f407d8d570b02357c0c98531028e2c2c07580211a9e10c401b8093005a139c06080a721e1030663e853116ea048409a40a78862381403c8a0909aa4142049c0eb1aae2ae4238847916ea01e48788f6b1faa3f1c0d7824d037e0c747518516805b064c07d883f0fc61f9439b87bd0e4604b402a804d217e12ac5ba845321e100860c980fb083a11d4277883f0fc61f9439b87bd07fa04b45ba804d080243c2009c00118fa355c6af81930026353c23a84ef107e3e444004013800231f400984c71ab6357c0c9853102ba044406084c10b02442c2298e1520a2139c4008faf0e6a0c0c3a0879902ca153419e836506fa34ca009c5990282000463e80fb022a1cc43ec87270e7e355c2c0815d1abe064c2988fd30a96051c05784e709de114c22c8b0b16ea353c7b88d4701d62f9c06680a68003355c0008d47005a2dd4090801300422f441c88d5f0b3225ac6a78ef50a32385411d4021800200846a340138002351c0098bd100431cbc2cc40139aae00b45ba80130002351c55c814101ea0de458580eb0f52447c010846308ca123c6af848b0c0e067421783cf17ce3ddc273828f040a0c2467c402d8026355c2c08ab901ce069c89787cb161611c467980db17a2050407a802d1a9e107422e84ab0e560452016c1a701ce33cc5e880f502822ae48978b0b0f9600b400980011a8e00fc242809301b6355c2cc909902ba00dc08a8225019a1cb473b842b1ac1024e0008d470f9e442a009c0011a8e2ae42608fd117a2131c6ad8435012644bc82287cb0c8e004c027409389823f445e88d5f0002351c6ab8b75024225ac6a7910b08a600046a384c11fa22f442638d5b086a0f3c13984e7012643e2139c4c10002351c70a910b1fa22f446af8b75033a355c23c858110021ce439e87bd0f1212a42bc857f0a7e216411d895b04e621fa000c3dd06ea03041ba8bd11aae160455c8391068244bc0008b0a8683355c1c88341084616045ba812109561eec3db879b1d3e0f7c00780b1033a357a1c8c4710f962dd423c8d5e86f33f1439d43759abe3f442608d570682108c2c0828d16ea04840ce847921d10d06229845b0673447c585428d81fe069c7b9414781b601d4048c45d1f520242098c53100ea051a016cab9005a3dac585402182aa30ec0ae8d5b02b22f4403480eb16ea357c263819d09d60a3c40083090e6a33e439481310fb60c0c6998de9051a008218ac0ff02eb01ec3d48f1102e90c363778e14841f261c107897685270a4c4aa43058bb2176c8ad8a5883fb38f40fe42e186c648cc4168827105e1dbc6ec8793227d0a3e1708800842312d434589b082b70e1c147801c81b3056c06c41db9bb205841c483410f9906ee1b1824b1f42195c32d91790421021e1b18086837318a40ee40d98c5618541b08249060a0b6478d88a30c9e0f24118842b029e0362093c67f0d2e26aa045c361011503c61c88e5a81570e646de808a812f1df437e928b0039022e0e49154805312cc2b487cc802339648f485190dde00a4008815f06ea142c2c0808b23f228545138267049e0f6404b8837107a1f043c983351192230443382d909660e5477983c8812f471c72b887a8117057c0dc80f1012e0c5404588f7066a108445c408b82c221f419c833510ca29ec433401180521bbc2cb85190b020dd40dd817118da3204078808b14f6004404b80ab127223ec4868881113a12cc1c48efe815729ec0dc80ab1c7620d43be8127084223da093c3a11e36219204bc95910f60e8447a40118b021464377802906ea06ec0b8859718da3204078808b03723b5c008895910f623d41868784802329ec008893911f6220444e84b3082e0e247684011837202ac3158e39106a1df4093844301460042045cc8d0d820de404b808a81e324fc4a2894101e223c204bc26101c21304229854f0fba1c5c04b81db15cd06ee28c86ef0376188c76b903b0812289c11f8419066a25041cf89348833230c460839f8886028a0ddd19b049e) (ReplayFast.packedGroup 6 0xfce6da8c6109d636da1f7d29311f10fa68cb84b50a321aac1f3ce2b2101029e16c80a685c70b8c6c0429d811a0a721f1c3ad1e210936315824c812f0d8c04b408b8712022a1efc3e7014d0f56308867f100a1fbc71686fd101648cc1e08a6a83bb18a41b181dc876b14641e143b3885210b46cd43a386e613620a9c84502a502264228088808b211402242ab908a0aaa0bfc84502fd0afe42282be84ef211413b43a1908a13ca1cfc845124d0e664228e36872321142064379908a3a6a1bbc84507dd0dd642283e886cb21146e94035908a00d21a9c8451e1d0d064228f0c86732114725402b908a00aa037c84500dd0b8e2c98cd083d74a4447241e7888e190c35e8e7f0b2a07ac80381e685a714446ac4227844e381a00dc62b00350b466d987f71b450b2e89c88bf0a7e093a147c3630cfe0b5c17142818646344a13dc2a5000109ce05683a30765093636b880724e107b60f68d4a845f18b48ef41ed96e211dc6a940c186660f4a05bc0c1253a02da0e5c2d3112d048613d8a168183051c0908e3d232e440c1c18643235a030405b9027039618fc7288f63041a07b42ec8819042214f444741cb8396409a10ac6ef23410486117848b07ea190c61f8147024212941d782e51e0a1bbc1c186a9000a030405b91a100fa070c10a86910da20d744dc824d120212840dfc1bf1aa509366df862f05021e443c787e11e921f0477d89dd0d36276210ac2e5137208542c785831aa508be0a38121094a3c143778005035e01f48d041218242030c1d791bf1b3e300210acd59049e14e42a88900837f160c6a84121800a03040a382150dde46840908601089a01f480884131802427c0d781df1fca056433486731e6a4362090c147018208543778005016e190c0df8fe50cd21874090822f2022435a117d1a12312027a0dfc643018202dc35e8383045e183412181bf204d08be30e8146842b00140a386c1016e190c37286eb0cd20e0c1d686c90c0208548d081cb0a6506fe19981be842b406c02f41cba52e0ccc12581bf87c62502090c823091103060a3864320da188c35e84470c1a3c2c04e40b791c6190c05b83af234a1aa447081cb0d721a5409086150181048635e8643016e465c1d791a50d5223840a381bf03961ae434a80c313ae048430989d12456208c87a41bf818609346d586251eb60b3c2278de3037e0ddc84a41cb91c2051c05b86bd11c608544438dab04fe28e430981ca842b238430a81cb816e23840a391a50d521a541d78643037e463c51e88f30d6e048205bc1bf028e238405b8f5f05ca221c16c8000816f051c37791a1016e234c29c88da8373001447040b7828e190c83686bd037206fc31184470d2202dc36841bf8816238a0dcc09d028d068e1b18a4f1536284475986350f020ca416987f3145e1a944f04147803a45f209ac447028d007600e82d7026a0b448138643075e4694061905d094a0b2c334901721ee249209ac01d05a21a3c09a83af018641745a887fd154904d600e80a985ae409a00ed131026a0d8c30886b90c8600740548383070a12940d189f9037227d20d1cfe50d2a129432188e30183048446f40a9826a44c41b186d3015220bc3c983c90386030490c81cb03fa4682060c13522620d8c054882f0f260f240e188271bb220b43f08643003a18440608a6b0666068c3479027234a465c06192d70ce6001482684de834727c48b08a4c8183190c00e83630c22068c326864f0182176421581bf14a222fc7558f4f13c506fe070814f02f239fc0df886110c628fc2508336837f3aac194815b82b6232a0d1c5f50c523a244fc916114b902a6321801d06c6184453e80870d86196c05485f50c520cfc3c08dd90fc21e2c1e481a30bd217640df8e7f231906fe50991611539068e0e185931292166c00291970a32284a054c61106c61b0c32d865714fa021c321801d0d7a02a41218249113249bc223918c82b73d3c44c40a98d720cfc3c087e10fce193c21d84551cce284c76b8a02803b0d8c30886b90c5e092c1c381a30d86195c32d815b003a02a48a987808347092c31786b9105a209c3b78dd916d2198c054915282a71a443ad867a828f189c3064135814a4a5a090c2151c5a202c061812114d6090c90e41218b4a18a410a87ef1b8610ec73340a58c86051c05287ff231a03e619988db0a82234a052c3ad028e40dc33a80f90e2205ac32187a70702397c1a9902705ca180c0a980a5026a048457f8d2508ba0e344694153a0da1e8c4c74147a27203e681b86730cd2190c1d690df094a46b436986f901f2051c0a98197a2660f0a0a9c4db09be0ed4411828d091503e632191ad01f244c4002893f0a82241a0a3c3ad21be166c37c4135a04e276c8c68a7d105a1f848c9917a82434a242a083e6821f40542a440f9875a3c442528643235a026411740df946e104a06cc4b11e8d034e30881ba80e7110c1b1816103b60e24413880d24661e0c32c8072819b140c14f84b523ae3bba060c233046a193205cccd501f2322a053c2e50001024e7928f7f0d563f0202ad1ef09fe3cfa023c62b0716036444f40378cd202e2000cd5f0002355c2c291a0800300dc00081511ab500b67a591da800300dc000814f198100060168c7d006e01340008c3b1aae357c298804702f206ac0d68b751a7e1a7423c8f95009f1c7c3a091d902c9)))) (q (q (q (ReplayFast.packedGroup 6 0x184c73681031012201c3c087ad1b861dac33182af06ba0d7c0ff820d0c423c8410485d707ba0f3c18d846101120a72053c6d30659027602d84530a91016e55a804900a602748d0805b151a001c05380bf14f6150c29c80c30196144415940c3819a248a05fd1d52341029e54680072342098416c807d07da48140df405b813a016c8d0409d814e0274055c01b113229ec1ec40a7813a0ccc0538a7b0815029e00d806c811b224c00d89448093246c053891f011a494c48e8a7b0091029e929891d061a245429c8912814715444894047808e3faa029c49700a6246a04ed0eb1c29014e24b8052811b03b44464047904e1bf46dd80468083011c3be903d0036221c04e88d10082409c04b880311ca29ec45b40418c5640f404e88d1071638e4064830f011a23541c88040811b40f404e88d10716023204ec01b207a221c02386fd1c9a028c813809d11aa3c1c0e683a911b63c4490984430ad622dc32f85351fd6057c89488e4813b028c813903d0036221c02386fd0c5602741878383244a3c4493588b704ee3fac1db409d8146409c81e83090c560e4404e40a386f646ca04ec1cd2156236a046ce5d11b5011e023903d0322417c4714047808e18ac020c1cd21560102023d03d0c56010475888d9207a01043f7837b2366484c81388d50722030c25d88df242a122a020d03d11b5006e00d88350499006e13680ab0036010434f804702d60c2400d86fd1e0619641b687671ef63fac13680ab00821a7c02380ed0c2a0b643158839106e1f843e08e831086023474c856711b5023611a842b06761dd43bb87790eaa39dc386922904d6091c0fc404786da0b64315838f20523eac1b28839106e196c11a833107921da43f08773064e3dec08c8e828083006c1b680ab02d609b416c862b10a2213c0208e8311b20e3c1b28235066204641e4404182d6201c6dd842e803705ac00d80ed1269006e05f8041234239bc41c88350ed21f843be80a30036216c02388f88037468430a82d90d3e156c00d84a11cde20e43b487e1106a1df4053849b038a071c31186bb088e18541ae809d011a09c48fe82431e32409a0e3d1a10c2a0b6434f855b0036128473788390ed21f8441a877d014e188c36986ce814f23a442380468147010413086d30146029a0e2c849008e23aa053c6f7014d0106055816b04da03b43158581038a409c0f98e83128218ac1c9869f236620e43b78e8d01ae1da413788370f8210ac13a822d0082159c25981c706d23a6473b877706761fec3ce41c78966159c34f91b3106e1f048458e99066d071619280a38d3e185416c81c51286028c2b3801a838b02ac0e680ed085a0f62051c32504ae02ac0e683a904c2250c1ab815f01461154221922d121502fe0b5878b1b7640f418440ab82d618ac1ca80ab0f1636ec05f40ab872a05ac15880ab126e09b42ec80c90626248473f843a81570e5434f81c50652071c1b6831301560c2a0e3c2b101da256a0e2c2b104da03b447283950c561b7441a86fd10721fcc3b4861505b21a7c2ba801b08560db47f583c91ef607140e3823506761ddc3f485e31ced0c4e1b6831286170e5431586dd10721da4136861505b21a7c2ba801b085603b41b689ab07923dec32c865b038a071c11a830b1086384a185c6dd106e1dcc34f83a7064e1c2a158c0ed072a18ac0b580c91c7220e43f088570ed220d43be8047072d05ae07682b1039a0e541858e53107220d441e87690fe61f843be87930b8e011c0b5895b072f23dc8cd83d882d718ac15881cd072a0c2c72988390fc23a0c3f985c70ed209b42ee85df02d603b416c86c106da37547bd80ab038a071c3df845323190c2e0b5826d0bb203b418543658c561e343c586fd1b76195478140ab872a02aa158c16b04da176407682b10617246c7b18950856318ac12688390fc220f43c988350efa1fcc3b7876902d603b42e38047123623dc47183d90616466c81380c323064632122c38f11c505ae07682610c561ad40b5902705ca0e4c1228839207a238a122c2450c2a0b643b787e105623a0c2398479156e20920b5c0ed0c2a0b640b581cd1e0e20e43f08e6d045e0c941ec890912921a444a083a301da0b6413086d30de21b6c00083b5221e168a0b5c16b064b03b431588f7239e238a0b5c26d0bb203b493583d9233646040b5836523190c2646c91c511b509b630a82d924e6201c6dd824da07a03b447141f3900e36ec81391b30d3e10ba076c61505b21a5c0f9824d01da0e3c1c98309204d07ce1cb8333064a176434b861505b218ac71981f30892064471c88390ed209b412488d088930c948cd840c872f0d7455a8325872e0ccc192439784c207fc1998191024e2392192c397064a10321cbc38311ca0db4093432584c21b4c37880a704ae176c2ec86150c560d5c852835d11ca237c09387630c324894416926b02d61f8446d8325072d0c264fe88e511a2185416c869701da0e0c90d840a8233038408c4091832614c407b807501ba0242006c03f04620c247e781130e321cb4006925483072b8c565818315e910fe32187fe887724042a08930885f40f446c442d86e6444a066c0cd20ae4202213cf8520f2168a210c78b01150d162b48344883304f479f865d2029105e25c82ff0cf5104e50a840d87c20cd41ec4409a33622fa200c4e70a2207246768f3f1835) (ReplayFast.packedGroup 6 0x10a027c4c10f9235cc6658593234101360bc92aa8087132c6b4403d9996007c62481871af100ee49b853b1261009e6b9804f1af216140268c850a62007c624819301f6009c26084d51ad2108c22c8162804f010c01e8159003e312455d8ce120f2148449180270d1a00ec0db8858809f082c2cc91a0809b00f40218159003e35e42c2804d009e07a42cc89a703ae039c8d8404f807a01348b58b111af23f4400f8c4909aa35a42118301051a2df2026cd790b0a03fc01e8fd123d6007c62491a10352069c2cc8b7d09aa35a4211830102ea2c42021c03d0086013402791eb00ea3f42027c0431ad201346ba8425003e31246428d79009e131440a404f8416013602684d70d9a010c01e851901663fcc234404d9576148401e8fd1190a010c6b484e7003e312427d8d791ada064c1e68d7305e211d43d287e3107d010e273803d003e312402184d5017e321407d804f0b0235cc6bc819300b213ec6b68475107e1f8c3f287a50e6e1ef4420812d079601348ac8453219901660218abb09aa1482027c03d0086135421a81590a5d010e2cc801f053e35e46ba84e7007a312436690891622010c642805b1fa1010e0c98130807b332c6bc85870b3e468201dc43101864822016c01f18923774140401f809e00b401d8059003e332c0ab80c7209a04e45ec80f3016241aa01dc01f199635e42c380ad1aea1304829801f199602c40568d75018e055c2608059007a35e46b680431ae610748268bcb027201dc5ec8c85004e073c3a8802f00761d243a78453066e2df43d087bd22b208942578d69079a116c1ff8b110bbe4adc21c8d7a818f016400f8ccb1af205e40c090b5190902c60708d72815b007c285859d2341016600f8ccb1af235cc2c691a109ce00f400f8ccb0b0235cc2d080e109fa14646b68043083a02c45ec802f029202b43df805908a61eac06340ad803e332c0588bd90292168427e8d6d0a3e14640ab8d730b02139c6bc8225015a46d467f8233000102b620e803d003e332c6bc80ad0ea21d2422987a1018f1dfc8808d6907964562058c01f0b42146427f8abb0a4101de00f814f199500f600f803d08e235e46b985a108ea040a027c01f0b3a00f68d0802d803e332c2c38d78803f03f401e815f1af214c400f8d75009e2f6432e9057035a359c8fb802c80eb1a44777404f8a6204442639081124500f67bf8f67190a007c6ba8d7902f206ac5be8077209a32145ec80f7187a14c4201401f9af235cc00f8f67190a14c401e8179035606b45be8d6700ee035c23c869d009e02c201ecf3f003f35e46b984fd1ada11d403a801f034a06ac01e8fd91909007e27c84ff15763c94013801f02a6031a03ac4fd1ada01d428f851909ce35cc2c081551af206b47eb865d1c0e2f640a580c701b63dd401a80d11909036e8648b1081a30894032865d17b200bc6bc84750e4a43246b48b1101a2038c06b8d33211e2df2068c41d00861c143df87a108a644348ac40c79af204141608c8480eb0084642807509fa35b42738d791ae6107423a80c702f206ac5be83fd0fca20fa063cd7900ea13f46b68d7308ea1074010804309fe139c0aa8abb1ce219740838bd9005e031c08b800101c603446b4841b0f5603b40a5805881a310d47ef852e818f35e46b68d7308ea32146b391f706aa06644c680c72146122a063c0c713420e6c4c5407582aa04e479f8f67190a03bc588807501e635e40bc81ab16fa034406d4103a10e35b206dd1a1019615642a880da81df03ac0aa81de81db08ac1198235046203bc6898d331af633ec0768d6881fb008464240ef846233ec11a85af1af503b607683791aea03bc11e815901fa03fc01c8c49190a40cc6b68d7305760ae42768b7d03160fda076c3791aea054421280f3003e009c1ee8bd9073e132482582831622117c1f2879f0e620452072c42b085235ec1bc8d74819b018c08e81231bc903263558e6281871ab429540bf89aa3f42056c0e102ed02765b5819d1a75016e1f880b280a73eec0039006802338a400886f68093014c024805b011202b404e862d0c2615044a0867f0d2e011c046877111863b7c47840ad92be250c309862d12b61a5c90988390fc2192c2ec801b113623947a7832911990276873808988a6022402d80b281130274260805b0092014c04480ad12b61a6405f83f507f624dc1da83c4815b02b40bc80530092016c04e80890982030c06489350d560ed425a83e6819310f431685730d460fec072847d0bb2238c3d788070652186c0ad40c38c26176c34c80bf22ca0fd41fd880b0fbe086428583c5019502b60e680530092016c04e80890b02130405690272262184c2d29207100e1f4c3d788090dfa202c3ef8e2d039a1b4c21e862d0d660e747f58dc30186176c34c834d100a17142a0821907f20aa40a884810a2615ec3ae87c4818723dc44c83e3119502b6029804900b6027404484531026465c34a80cb07f602fc056895a817f184c2ed834d0fd64592056c3d52319022604480ad12a6150449e40ad8d5218f42528f5905ce0e0c81381cd015a10f431682d7240e201c3b587af055a3bdc23f4089887a0fbc04490270c8a02fc354881307d20734065857303c61f44416834522620d8c6e08940817f254419988de811318b40448951051e254a044c6bd0d5218f4252838305ae092c35c843d0c5a)) (q (ReplayFast.packedGroup 6 0x16a01ac0a9123a150447e400f875a145451b859707561b8437786bd001e1a4417b8d27006a00e425b8083187e0114100831902b20b7c28640838d7a1a4c07380c519e6021418c82fb09ba48342d78796806b0eb43488d27146e1af47fa8f2d06e202640ca84690a91003e1d686e30dde00d400781d501ce0a52007c0350dc61bbc14a83ab00c600d41d686ef018a003c2a4403587560eb405785150b2e1b8c37786bd1cc200d40318a07011e03143da881f01060d643108380811f3aec61f848f224e182c22783770d1e05fc94080b11a0100d61d680af0b2e145451b86e10dc61bbc0ea9105006a039c61f848f0c16113c3478f3502fe023c1a080b194de0e02057c6e10d7a056483c868f1dc1004e17b8371044e004c2cd40ad880a381a003c007111d02a64818049127d028e2ac80a2814b0dfc00640a182f60e3c0c8409ba04e0eec1c688e681230b1403dc19b204d00f60b680b880671974798402b8b12054401e870a8027094400183590cde40b435f91430cea203c07581d502ba398489482ff1a02152404d83748007000c88b802a8007004c0d4902d005639240ec80eb03aa057409f916b1e5a28dc88f862708a641f412890d50d7e44bc03d8e5f087e1b8c3708d2d226a009c04785ad053e1e5c01b80330006350c45f4033964e2cf45c68b8316ca2e14191832e80070354048802f0066000c14b89ad17c63c045ef409181aa0a642c081430f76024405082bd08ee11e468d40a1806e3472048c2a5204d01661f58922806f2fb411f856d049d00ae81680130352076407581d502ba1662009d02d01d6094435f8f83225e435415b829b204e066c78b86790cde40b47c18037002648e426f4013a05a3e0c35f912f01d6094486a82b700f6447c78b82ff02de409c824802b07320a6c3378021002610fc31e805909b2042c1e140598cf219d47f9901100961054095401382f219d433780131fe6012c03081b302fa05a41e08b70802703ac145859709b2012c009848b047604041c98eb880a70b8c2c28587199900de18a91ea80230bdc2688f2c800f225c01b91a10022227403a83f10b2a399422580531f76001c0318de908d1014e29d889a800f0fc4347861f208e16547dd8053000e07d201bc091002222747b4889b1db2224401b889507aa226201bc68f0022227400283f109b612e401b81ef0b2a11c431e805903ca024e19c8e64802301d4008856b01233b5c4464011912e004444d88991cfe17642ca83f10d2e471c33f88370fbe1ac4727850b0972399423484dd06720334100811e80233eec369889901221a0c1f08011200d024644b8899238e20dc3ef86971cfe17647dd86b10a16401c1334075927e01dc4a280751286188c807805300ea250c7148077128a08544a08893127e01e449885110d16188c8078fbb000e07bc1f086831bce24f42ca81e70d5218f4825805880f3188c8078fbb000e1a2c1f88eee80eb24fc4a0889300ea19fc80e903480eb24fc4a0867f00ee2514449862f0c5218b4813893d12261aa405b81cd1eb201d446d4077927e006c449407586ce23c2039c0b7039901be29c91a080b7242c024895680b3175c84b85d480a30b94000804da04e02a40e540478ada01ca021c0a1024100fe35e8092807b107c1d940398d7e105a016c27f0149009e1298288803f059c16a401d803a2f041918b9e803b0c8418f8b9880270f3c009400f80f204da006c00f001a082a007c00d1aea009c5ec800f098e00346ba801f1892009c5ec80f5029a10a46b9400f801a007c0f4400d803e31240138bd90282010c2c0800d199602c4007801d039e1d243a587330e52424c1958112803b00746b9800f0086003466580b10b02007c624802717b2050420e842b1ada35ec0e787490e66200484984e7005900760078043001a332c0588581003e31240138bd9028200bc01f8336801f00f4006c0430b02007c624802717b20504017803f157605746b98d79001e46c40c9819f01ce32146b39045225e1f2c92382c3162211c40008d1301ba117411487bf083a10ac6b68d7b007233ec131800c801f010c6bc8d73003e31240138bd9001e1c9c399880109de35b421881cd1af2007c624802717b21c9c39990930e7e0e84112801d190a14c4057816516fa0e140d78d66803b1c9c74f872d003e31240138bd9028200bc01f81a703522df46b380d7016a39dc15380e51a65003e00f8c49004e2f6407a8141022a057402181cd03a6009c5ec84cb1ad210d40378d791ae6007c6248113001e069c5be870116221ea41028eb4801f057402181d3004e2f642658d69086a01bc11284c11af235cc00f8c4901ea0504642853101222c440078d6d22160f3c6fa846508c6250c00e82c91e0a2aa4023893e803b250c49f801d008e2aa2007c41d0e8611d4277800f00a2377a021c01f1892009c5ec80f50282010c08a8d731af2007c624804d190a064c02d88770b1a332c0ae802717b21c9c39980591001016e00f8c491af201346428193008635cc0138bd900b6332c0ae92a900b3139c2778d6d086214b2026c02717b2007c6248d7300b2010c6bc805b1996069c5be80d712d635b4218815d0099016e0bc80f501c2163483540599af235cc00f8c4900b2332c0c3858d10ed01668518d791ae6007c8d8858510ed013e0e491a08087009c5ec804f086a) (ReplayFast.packedGroup 6 0xad413e9013036a208410d8025025d018e47188f703e2246a02ec00f00730f6c1d683ab03b200ac172803880b3003c8d085370a7224344978fbb00b223ec02dc34b0825016600791a10a72243429b892f1f760d741ed889d0966154478d82490f02376427287e10f1617cc4ac91550b263a0a02bc00f03b205c40158c6c80ab003c8d083e1066a0172027c5372341012e00786f6808b080c12f401784920d8435c862d09360b647418615101220443be876723761e4c78d833f21a610f4220844507920bd41798017220d010e8d78e9d011500b601680b68073013465e403780ee2512007c00f1c2900ce486801b1115003e875800f01562552017c0491211003e55a800f14f600bc036400f83c20a14362802f001e22bc133400f805e2344194800f139100be00d917c8057013c0e64029954e29c44da8a9f143a036454740278de2002437c4021946e14542f3401d83fe029200ac0211ff21672008c0430001003e53d83e0801345f400483330012015c37788e500121bbc007802b00220054348801d06c6184453e8827039a236c1c483630052032a008d173028e0ccc47288d50c2206ec81383af232e129406583d511bd0026007802b0dde256c00481471236238c1c289410022409c1d7919710261294065866904aa25442b28d7c80131bbc015895b06c6002433e9233104e37644a0836311c60e147a0816103990026004800f0056005435e801d083225044718935039a0584013402b801200ac47b40278252009a015c0092529003e3699133001223b4053800f0da644cc37786bd005623844c18a530c2219fc1b186c305c2209c4f88dd90c8a248c1b18389008e05847428a431e36150412189d5026a23fa015c333014d003e053800f232e00ac37781470da644cc20383470666290c52683d51495003e01586d322660024377802f001e068c1a8400f86662934529800f13e100be1998a3a80571b4c3778009226618f435484a5075e00bc1a3802b11d900be4aa8a69062e07dc509402b8666293c0fb89f0804f15a40b88c04803b00cc06440158a320012009c363071200a425991ab104e17ba008c95501a6246a007c2d703b9002600786ef0012004c00a840d1e220bdc00e8c631faa00443558291004e46b2008c0090022166a00ec039081a1a444d884f90b350056377800f002600242068e69028e06f47e38f1105ee0b941ad81850c06181c15f8f29019602a42b2849e8027003c0048013002a03a40e64015881a003c00980090056440c00e8081005e1ed42cd90a109820052017c2f7008a016200ec643094a007412b802e8057003c252802b1dc63b5476982570c8a0b1c03282dc8057003c252802b04ae1914017c2cf010a424491f402b8012004c007801d9e22012a009c009001e004c6e480670a5201a40318ed31fc20ba400e8f11039a013402d401d806e127a009c65d001e1bbc35e801306b619bc33c82f700aa137c16540138012003c35e86070dda19a402a859a8013003c004802100263c9404c8f7e8027003c004802104b6165c37781d3081a01fc0414009801e002420682f7003a0d5485281a7002500760078009081a3c440e986ef028e00743e582f8803b003c004840d1e220704009834f0c8a0b3c11c80848027003c00486ef028e0614369913322fa051c2529027081a0f0c16b86911e22032412a82e5019607b42b280750151002600785970dde002451b8515081a3c4488780af011e2d4400983bf11aa0ccc1c68955133e273404e8c3080271bbc0078597001200747e884c119e6033c2528e49146e1034788910f015e023c28a8b510442104428185e715861604015802f11c20b5c009402f968a09cc175833302e6083c4d9402b8a060994017833310ba25dc50c8573005500be47089fb13f227d41ea89f2803b003c377859700121034788910f015e14545a890270b021bbc00781c30b2e00242528a370a2a179c724840d1e22443c3d480af011e2d44208822115860074281804d03da004c1518b448027238400784a50dde14547248a37081a3c4488780af16a2088404784110f52179c93e81ed0026480c8c683050bb615b42b289a8803b0efc00e8981148e274c524867f01e10076132801d168a00bc0a58259059a1efc0248756815f0bdc822828d008a0c62004c4a50a2a10343488f111e960024301860704ba1bb488d897f021e0c4485e4099820e1aac90b835a811f12948818c00810b191471840838d223c447a5800904ba3c2c4bf817f0a9101fe82690570d560aaa033d1030a51016e033805b034206345a6405b96e2062465e40599c6a0c62025c1cd05ca01342d94045801e3c4412b8201040e12943228c37043e1f0a01ccbcb0b3500d628c8027a0121522007c6d3032e003c260859b002b0ed4008c00522f9003e20683ab001e36541d68a370b2e1b8437186bd0d220bdc693803f00223fd4796831906e20d2c1a48343004e013400a4027a2363e0430f807e802b1bbc00a8027047500561eb8549081e0054100804a804f140c0f680138da644cc02c4011875a1b8469382f70756003c6ca8515146e165c37186ef0d7a1a4c25b840f004e0d2c84889851c0e0044776815908d2179c8828013231a013401a9275175a240435781cd0ae61622013c3ad0dc2349c1a986e3228600e47c09251004d00e6901918d01f2))) (q (q (ReplayFast.packedGroup 6 0x238a011c53b00710076013801c803f0f84013802900ae003200ac3ad00230024753800923ee1ba400a8e9300de0044065891911ea409c1e3894e802300248fb80051d2601bc35e80110dd21674334801503a2409c065929707a222846c58d8709d213ac2878d7f18a60f0c77a821c8023073400491f7000a01bc0bc80431d2600f400890dd2256088c0484011801247dc002806f02f2010c0b8802c800700ac004859f002a0eac008834b075a00ac004912b0002000c0264011802200541d681cc802300541d686ab1efe0eac015800900221aa48be8005003e04a40178569192a0b440c78b9101ce031401180de805f296c1ef9143066a289200fcc5f0ad20f7c8a1824e802b00ac0048e190d5200dc6f0802b005e0024355803b04d200542ce801f037100f61d2803c807700dc017912a806f00bc01580090cea01bc03486a900f64374111402f805e409c0158009060e07ec0d386eb0bfa1aa433490c3033500be01580090fda1aa4334843705c900b601e8f7f031500ae8d0806b006e00ac1d68f11018100ae008802d0a221aac0ec81cd005e3cfc015902e805b00ec0164037806e00b201dc53b128100de0318064805b004435486ab0076017402a80050a2200bc016805b1e660112017c6ab0cd207342ae81291b66316c370803f0a5206c46484011805e00444a486ab06662952008c0091c32409c3558011006e295c02583d2806f1aac3548287066600dc470406f8012437a034c0691dc60d6a008c2610d5600441d580271d4d00be355802e8023009c008404b9dbe279a007c04b001e0032034c2571e25018e8d080630a7601d202bc06906d6015a02cc01b00b1003e007827880d7003c0f54069801e0d7a033c00f2261019600780b280c7003c11b4061801e427202ec00f12b5016e007894280b3003c44d4057801e23e202ac00f12a50116007891c8077003c4ab4035801e257a014c00f06f9005e00b80090b31005e00780091052005c9278034802f146428f800910521aac35e83a1075a00ec00b801d0052128c022402980121464761805500ae00a41494057801e299c50d8a70805300247618e3d00aa25546ca8f0500522a2c035833507be0c747908a32805300247618e3d00aa25546ca8241001e002428c851f105217f47828e3d1d8600a41d0837d06fe1a44101806b08662982014c00f038605149278029201206ec30b899480ab003c00485191e0a3b0c1ae81c30706015402b912c80ab0d740e1838300aa015e81391ff0f1a1bf404b8217246501560078a1f14e62aac05e8a5e80a70bbc3598837106a205c37e85ea809f0024782404b801e0e02021cf7d0b4500ee2138ce10d223832013c00f004d00de00782a105ae009c00082e51fda2a0c7a7402f801e00ea00ec00f003900960078146802f003c1f0837d001a0d7c2be400f801e4684012801707b614dc29c8006804b005c1ed8892802f0f6c025802f081223b4027892f12460094490800f234224a4426884b006e073405b9197121e005c813402f808600bc02a83e1066a00944aa80791269010e01783e1066a013c4ae402f809e439c01280cb001e46841ed821105da45f494c804300f2073405b8089005e0ccc469404f8da6003c546404b801e013c01c4017870e005a008c2e5002100de1b0855703b61082012c05300b2015c0258025001e46841ed895512822264259861505b2016c05b891b045e110c4048e4d0a6a057c209803680b7003c0ec802b1979016600791a109ce0f6c03080a30aba01ca02bc61d00a6015c2fd802480af014c007833507c24684288802509ce015c1b9805900b60f6c05b84e7001e4684288833311b9016e00781d9005633aa02cc00511ea0e144704057866a3f8c1f0405380a60092025c0250096014e1c1809b0142014c19a921b07c1014e122895c8097139c1ed800f1b72012c2968e1105ca00941c191a1081a463c01b851100a602dc0e68171027604ca029c00f07b636e470891a1077a0ccc67188e109362352025c3db1b3d00de94788f6804b012c01283db006d009602583db1126009400791a109ce24fc00282d91282144402b8d388097009400791a109ce012c80980528097003c02584e7004a016c02c8955234215442888d8480b3003c8d083db000a016408482d900ba163c69b405d87b6003c6dc8e11013d016600791a107b6015c69c82d900b1015e00791a107b636e4708807c8097012c02b405b801e01ba02bc025001e46842a88d8a804b003c8d080570a720f6c01280598a6e001a012c00f004a1b4c8d080570a72006c48386230d9e0d7434f855b0db220d43be805d00b617e400d805911e9017601286d3001e468402b86650dfe14e400d89070c461b3c1ae869f0ab61b6441a877d207e057c20988f50492016674488e0800f001c4454057804a0f6c03b4025804a00e68b98940804b0094873800f2342154427386bb007201643708057075e07640e6802b02c24994468813d205d015e00791a109ce0f6c172804d00ae45f40028d5900ba042428881c320c2238a02ec00f0176468202bc4e711ea015c47b40598072003c8d083db00a20ebc0ec81cd02c22344094840111ed00e600791a10aa200e202bc00505a5009602c800f2342154402e8057075e003c8d0855100ba139c1ed9027076205e405b80630a220b940268d5918f2) (ReplayFast.packedGroup 4 0x1c5c04a818315fa2b2c895827a8027004c1b7401180420732005c2a1000638f4018801d0022005c01181cd004a002c16d8018804b13e4693840c803b0a848d0803103b2000c35f833d00a2103494c869306e2450c056805e802b005400e4023802e1672004c009106500860019210803f1654100801f024a12e4049401f8b2a080408d8092803b000c1d68060802f005c008401380020dac1f0836d1dbe01b2000c067252e007c012801f004e438c00e801f0cfe000494b8ec3201a032c0e6833311aa004c46d401d803e000401191a1003a4a5c1b1802b004e0034014869121c63b0c806804f01960ccc470915d000a07f4010803f07e500ae00f9297004b0d8c1c5812722f5007e00e9297004a257400f8955008220d437e8087125637447ee40258002008c8d08009201a073400e9297003e2554012804f03fa00847a7402592aa246c02389408003008c8d09297204e00ac0048001004a38f44aa891b0c2200b2012c0010046468401580091e0a004481383b1004a0f42000c01d004646840158009252e0d8c00680290d223c14813833306c6003421b800105ae2382016c1bb128100ae8739027005645d433f92971f261a5c1c3821300a60f8494b83630ef60ee494b83630ef6184400e8dd1125100ae94b8363204e4a5c12586391c46)) (q (ReplayFast.packedGroup 2 0x7c4974007803614fc0034005800a0002004c001000600d402c80059dbe1032001c0271c32409c01380150012000c005917d000a076402f4009a342000e8be800b000a0a8400186bf067a008400480430022103418186911a4e0bdc09e8051009209841b89143001a043417e84bf02de261403880130f0e) (ReplayFast.packedGroup 0 0x45f400480010006009c002800f011a150401980070a7e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28109 : (runProg 6 (evenMask 217) (s28109,get4 s28109 0) p28109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h28 h32 h46 h64 h78 h91 h96 h104 h109 h111 h114 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s28109 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u114 Z899 114),Z5249,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1789,(R Z7182 u104 104),Z1789,Z1789⟩,(R u117 Z2740 117)⟩,⟨⟨(R u65 Z212 65),(R (R Z4750 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1113,(R Z5680 u109 109),Z1113,Z1113⟩,⟨Z2001,(R Z7359 u111 111),Z2001,Z2001⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z4840 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u91 91),Z6820,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2236 u111 111),(R Z7560 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3339⟩,⟨⟨Z709,(R Z4955 u91 91),Z709,Z709⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z7008 u64 64),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2454,(R (R Z7784 u104 104) u111 111),Z2454,Z2454⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u91 91),(R Z5316 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1828 4),(R Z7209 u104 104),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4769 u14 14) u78 78) u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1129,(R Z5786 u124 124),Z1129,Z1129⟩,⟨Z2044,(R Z7410 u64 64),Z2044,Z2044⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z488 u78 78),(R (R Z4859 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u28 Z1347 28),Z6892,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2275,(R Z7626 u64 64),Z2275,Z2275⟩,Z3385⟩,⟨⟨Z725,Z5011,Z725,Z725⟩,⟨Z1569,(R Z7047 u104 104),Z1569,Z1569⟩,⟨(R (R Z2505 u104 104) u111 111),Z7825,(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3975 u14 14) u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5453 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1883 53),(R Z7251 u104 104),(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u117 Z2845 117)⟩,⟨⟨Z323,(R (R Z4790 u14 14) u78 78),Z323,Z323⟩,⟨Z1169,(R (R Z6708 u64 64) u111 111),Z1169,Z1169⟩,⟨Z2136,(R Z7433 u64 64),Z2136,Z2136⟩,Z3158⟩,⟨⟨(R u4 Z548 4),(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1470,Z6917,Z1470,Z1470⟩,⟨(R u46 Z2356 46),(R Z7661 u104 104),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3443⟩,⟨⟨(R Z757 u111 111),Z5066,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z7098,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,Z2623,Z3719⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4357 u91 91) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1076,(R (R Z5507 u91 91) u124 124),Z1076,Z1076⟩,⟨Z1947,(R Z7292 u64 64),Z1947,Z1947⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z352 4),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1211,Z6762,Z1211,Z1211⟩,⟨Z2186,(R Z7473 u64 64),Z2186,Z2186⟩,Z3244⟩,⟨⟨Z615,Z4904,Z615,Z615⟩,⟨(R u32 Z1502 32),Z6962,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2410,(R Z7687 u64 64),Z2410,Z2410⟩,Z3503⟩,⟨⟨Z811,(R Z5153 u120 120),Z811,Z811⟩,⟨(R Z1735 u50 50),(R Z7146 u104 104),(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2683,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3827,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u114 Z908 114),Z5259,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1803,(R Z7187 u64 64),Z1803,Z1803⟩,(R u117 Z2749 117)⟩,⟨⟨(R u65 Z219 65),(R (R Z4754 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1117,(R Z5725 u109 109),Z1117,Z1117⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z7367 u111 111),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4846 u14 14) u78 78) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1302 28),(R Z6826 u111 111),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2241 u111 111),(R Z7575 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3353⟩,⟨⟨Z713,(R Z4965 u91 91),Z713,Z713⟩,⟨(R u32 Z1556 32),(R (R Z7024 u104 104) u111 111),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2459,(R Z7794 u111 111),Z2459,Z2459⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),Z5352,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),Z7220,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2807 53)⟩,⟨⟨Z281,(R (R Z4774 u14 14) u78 78),Z281,Z281⟩,⟨Z1141,(R Z5837 u109 109),Z1141,Z1141⟩,⟨Z2051,(R Z7417 u104 104),Z2051,Z2051⟩,(R u121 Z3036 121)⟩,⟨⟨Z512,(R (R (R Z4864 u14 14) u78 78) u120 120),Z512,Z512⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6899,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2291 u124 124),Z7645,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3413⟩,⟨⟨Z734,Z5024,Z734,Z734⟩,⟨Z1593,(R Z7062 u104 104),Z1593,Z1593⟩,⟨(R u114 Z2599 114),(R Z7835 u104 104),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4007 u14 14) u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5462 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),(R Z7256 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2878⟩,⟨⟨Z330,(R (R (R Z4795 u14 14) u78 78) u120 120),Z330,Z330⟩,⟨Z1178,(R Z6725 u104 104),Z1178,Z1178⟩,⟨Z2151,Z7451,Z2151,Z2151⟩,(R Z3205 u110 110)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4886 u14 14) u78 78) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1475,Z6930,Z1475,Z1475⟩,⟨(R u46 Z2365 46),(R Z7667 u104 104),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3469⟩,⟨⟨(R u32 Z768 32),Z5074,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R (R u32 Z1630 32) u64 64),Z7111,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,Z2645,Z3729⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1093,(R Z5548 u124 124),Z1093,Z1093⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7301 u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z366 68),(R (R Z4814 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z6781,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2194,(R (R Z7478 u64 64) u104 104),Z2194,Z2194⟩,(R Z3260 u111 111)⟩,⟨⟨Z637,(R Z4918 u124 124),Z637,Z637⟩,⟨(R u32 Z1511 32),Z6972,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2414,(R Z7747 u64 64),Z2414,Z2414⟩,Z3531⟩,⟨⟨(R u65 Z845 65),(R (R Z5168 u109 109) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u114 Z1744 114),Z7156,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u53 Z2721 53),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3832,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R Z5273 u120 120),Z938,Z938⟩,⟨Z1814,Z7194,Z1814,Z1814⟩,(R u53 Z2755 53)⟩,⟨⟨(R Z250 u14 14),(R (R Z4759 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1121,(R Z5758 u124 124),Z1121,Z1121⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7389 u111 111),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z440,(R (R Z4850 u14 14) u78 78),Z440,Z440⟩,⟨Z1331,(R Z6847 u64 64),Z1331,Z1331⟩,⟨Z2248,(R Z7594 u111 111),Z2248,Z2248⟩,Z3372⟩,⟨⟨Z717,Z4991,Z717,Z717⟩,⟨(R u32 Z1561 32),(R (R Z7035 u64 64) u111 111),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u46 Z2467 46),(R Z7803 u104 104),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3617⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u28 (R u4 Z984 4) 28),(R Z5387 u124 124),(R u28 (R u4 Z984 4) 28),(R u28 (R u4 Z984 4) 28)⟩,⟨(R u68 Z1853 68),Z7229,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2817 53)⟩,⟨⟨Z303,(R (R (R Z4781 u14 14) u78 78) u124 124),Z303,Z303⟩,⟨Z1153,(R Z6232 u64 64),Z1153,Z1153⟩,⟨(R u57 Z2089 57),Z7424,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3073 u64 64)⟩,⟨⟨Z526,(R (R (R Z4868 u14 14) u78 78) u109 109),Z526,Z526⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6904,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u46 Z2299 46),Z7650,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3420⟩,⟨⟨Z742,Z5041,Z742,Z742⟩,⟨(R (R Z1600 u91 91) u96 96),Z7072,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u114 Z2605 114),(R (R Z7842 u64 64) u104 104),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4015 u14 14) u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),(R (R Z5470 u91 91) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1919 u109 109),Z7263,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R Z2884 u64 64)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1182,Z6736,Z1182,Z1182⟩,⟨Z2171,(R Z7458 u111 111),Z2171,Z2171⟩,(R Z3209 u110 110)⟩,⟨⟨(R u28 (R u4 Z566 4) 28),(R (R (R Z4895 u14 14) u78 78) u124 124),(R u28 (R u4 Z566 4) 28),(R u28 (R u4 Z566 4) 28)⟩,⟨Z1484,Z6937,Z1484,Z1484⟩,⟨Z2402,(R Z7673 u104 104),Z2402,Z2402⟩,Z3475⟩,⟨⟨Z791,(R Z5090 u91 91),Z791,Z791⟩,⟨(R u65 Z1692 65),(R Z7117 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2658,Z3738⟩⟩,⟨⟨⟨Z175,(R (R Z4741 u14 14) u78 78),Z175,Z175⟩,⟨Z1100,(R Z5582 u120 120),Z1100,Z1100⟩,⟨Z1977,(R Z7306 u64 64),Z1977,Z1977⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z384 u104 104),(R (R (R Z4818 u14 14) u78 78) u109 109),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u57 Z1248 57),(R Z6790 u111 111),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R (R Z7487 u64 64) u111 111),Z2210,Z2210⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4926,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1531,(R Z6979 u111 111),Z1531,Z1531⟩,⟨Z2418,(R Z7757 u104 104),Z2418,Z2418⟩,Z3543⟩,⟨⟨(R Z859 u113 113),(R Z5212 u91 91),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u114 Z1755 114),(R Z7170 u111 111),(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u53 Z2726 53),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,(R Z5282 u124 124),Z956,Z956⟩,⟨Z1818,Z7200,Z1818,Z1818⟩,(R u53 Z2762 53)⟩,⟨⟨Z257,(R (R (R Z4765 u14 14) u78 78) u124 124),Z257,Z257⟩,⟨Z1125,Z5772,Z1125,Z1125⟩,⟨Z2036,Z7399,Z2036,Z2036⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z466 u14 14),(R (R (R Z4855 u14 14) u78 78) u120 120),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1338 u92 92),(R Z6883 u64 64),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2269,(R Z7604 u64 64),Z2269,Z2269⟩,Z3378⟩,⟨⟨Z721,Z5002,Z721,Z721⟩,⟨Z1565,Z7040,Z1565,Z1565⟩,⟨(R (R (R Z2501 u104 104) u110 110) u111 111),(R (R Z7820 u104 104) u111 111),(R (R (R Z2501 u104 104) u110 110) u111 111),(R (R (R Z2501 u104 104) u110 110) u111 111)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3884,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5419 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z7236,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2821 53)⟩,⟨⟨Z311,(R (R Z4785 u14 14) u78 78),Z311,Z311⟩,⟨Z1160,(R Z6492 u64 64),Z1160,Z1160⟩,⟨(R u121 Z2119 121),(R Z7428 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z543 u91 91),(R (R Z4875 u14 14) u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z6910,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u46 Z2350 46),Z7655,(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3427⟩,⟨⟨(R Z753 u111 111),Z5061,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u32 (R u28 Z1607 28) 32),(R Z7079 u111 111),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,(R u114 (R Z2609 u113 113) 114),Z3690⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),(R (R Z5483 u91 91) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u46 Z1935 46),(R (R Z7282 u64 64) u104 104),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1197 32),Z6749,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2182,(R Z7465 u111 111),Z2182,Z2182⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1498,Z6944,Z1498,Z1498⟩,⟨Z2406,(R Z7679 u111 111),Z2406,Z2406⟩,Z3493⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5130 u109 109),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u65 Z1703 65),(R Z7136 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2666,Z3743⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4746 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1105,Z5661,Z1105,Z1105⟩,⟨Z1986,(R Z7340 u111 111),Z1986,Z1986⟩,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z396 1),(R (R Z4824 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1270 121),Z6804,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,(R Z7511 u64 64),Z2219,Z2219⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨Z705,Z4940,Z705,Z705⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6998 u111 111),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2423,(R (R Z7767 u64 64) u111 111),Z2423,Z2423⟩,Z3586⟩,⟨⟨(R Z888 u50 50),(R (R Z5219 u91 91) u124 124),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1771,Z7174,Z1771,Z1771⟩,(R u53 Z2735 53),Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3808,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z901,(R Z5255 u124 124),Z901,Z901⟩,⟨Z1790,Z7183,Z1790,Z1790⟩,(R u117 Z2741 117)⟩,⟨⟨(R u65 Z213 65),(R (R Z4751 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1114,(R Z5685 u109 109),Z1114,Z1114⟩,⟨Z2003,Z7360,Z2003,Z2003⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4841 u14 14) u78 78) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,Z6821,Z1288,Z1288⟩,⟨(R Z2237 u111 111),Z7568,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3341⟩,⟨⟨Z710,(R Z4956 u91 91),Z710,Z710⟩,⟨Z1553,(R Z7013 u111 111),Z1553,Z1553⟩,⟨(R u46 Z2455 46),(R (R Z7786 u64 64) u104 104),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u91 91),(R Z5318 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1831 4),Z7213,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2787 117)⟩,⟨⟨Z277,(R (R Z4770 u14 14) u78 78),Z277,Z277⟩,⟨Z1134,(R Z5821 u109 109),Z1134,Z1134⟩,⟨Z2046,Z7411,Z2046,Z2046⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4860 u14 14) u78 78) u109 109),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u28 Z1349 28),Z6893,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2279,(R (R Z7631 u64 64) u111 111),Z2279,Z2279⟩,Z3386⟩,⟨⟨Z729,Z5012,Z729,Z729⟩,⟨Z1570,(R Z7050 u111 111),Z1570,Z1570⟩,⟨(R (R Z2506 u104 104) u110 110),(R (R Z7831 u64 64) u111 111),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R Z5454 u91 91),Z1023,Z1023⟩,⟨(R u53 Z1885 53),Z7252,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2846 117)⟩,⟨⟨Z327,(R (R (R Z4791 u14 14) u78 78) u109 109),Z327,Z327⟩,⟨Z1172,Z6713,Z1172,Z1172⟩,⟨(R u46 Z2143 46),Z7446,(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4881 u14 14) u78 78) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1471,Z6920,Z1471,Z1471⟩,⟨(R u46 Z2359 46),(R Z7664 u111 111),(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3445⟩,⟨⟨Z758,(R Z5070 u124 124),Z758,Z758⟩,⟨(R u32 (R u28 Z1618 28) 32),Z7108,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,Z2634,Z3722⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4359 u91 91) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1087,Z5521,Z1087,Z1087⟩,⟨Z1957,Z7295,Z1957,Z1957⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z353 4),(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1229 u96 96),(R Z6763 u64 64),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2187 u110 110),(R Z7474 u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3246⟩,⟨⟨(R Z621 u14 14),Z4907,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u32 Z1504 32),Z6964,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2411,Z7734,Z2411,Z2411⟩,Z3505⟩,⟨⟨(R u1 Z814 1),(R Z5154 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u50 50),Z7147,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R Z2690 u50 50),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z911,(R Z5260 u109 109),Z911,Z911⟩,⟨Z1805,Z7190,Z1805,Z1805⟩,(R u117 Z2751 117)⟩,⟨⟨Z225,(R (R Z4756 u14 14) u78 78),Z225,Z225⟩,⟨Z1118,(R (R Z5728 u109 109) u120 120),Z1118,Z1118⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7369 u64 64),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4847 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1319,(R Z6828 u64 64),Z1319,Z1319⟩,⟨Z2242,Z7576,Z2242,Z2242⟩,Z3355⟩,⟨⟨Z714,Z4968,Z714,Z714⟩,⟨(R u32 Z1557 32),(R (R Z7026 u64 64) u104 104),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2461,(R (R Z7795 u64 64) u111 111),Z2461,Z2461⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 (R u4 Z978 4) 28),Z5356,(R u28 (R u4 Z978 4) 28),(R u28 (R u4 Z978 4) 28)⟩,⟨(R u4 Z1837 4),(R Z7221 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2808 53)⟩,⟨⟨Z290,(R (R (R Z4776 u14 14) u78 78) u109 109),Z290,Z290⟩,⟨Z1146,(R Z5866 u124 124),Z1146,Z1146⟩,⟨Z2052,(R Z7420 u111 111),Z2052,Z2052⟩,(R u121 Z3037 121)⟩,⟨⟨Z514,(R (R (R Z4865 u14 14) u78 78) u124 124),Z514,Z514⟩,⟨(R u28 Z1396 28),Z6901,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2292 u124 124),(R Z7646 u104 104),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3415⟩,⟨⟨Z736,(R Z5029 u109 109),Z736,Z736⟩,⟨Z1594,Z7066,Z1594,Z1594⟩,⟨(R u114 Z2600 114),(R (R Z7836 u64 64) u104 104),(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4009 u14 14) u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5464 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),(R Z7259 u104 104),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R Z2880 u64 64)⟩,⟨⟨Z332,(R (R (R Z4796 u14 14) u78 78) u124 124),Z332,Z332⟩,⟨Z1179,(R Z6730 u64 64),Z1179,Z1179⟩,⟨(R u46 Z2154 46),(R Z7452 u64 64),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3206⟩,⟨⟨(R u28 (R u4 Z560 4) 28),(R (R Z4887 u14 14) u78 78),(R u28 (R u4 Z560 4) 28),(R u28 (R u4 Z560 4) 28)⟩,⟨Z1476,(R Z6931 u64 64),Z1476,Z1476⟩,⟨(R u46 (R Z2370 u14 14) 46),(R Z7670 u111 111),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,Z3470⟩,⟨⟨(R u32 Z777 32),Z5076,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1659,(R Z7112 u104 104),Z1659,Z1659⟩,Z2647,Z3732⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4737 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1097,(R (R Z5562 u109 109) u120 120),Z1097,Z1097⟩,⟨(R (R Z1974 u104 104) u110 110),Z7302,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z371 68),(R (R Z4815 u14 14) u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1234 u96 96) u120 120),Z6783,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2196,(R Z7480 u111 111),Z2196,Z2196⟩,(R Z3261 u111 111)⟩,⟨⟨Z639,Z4919,Z639,Z639⟩,⟨(R u32 Z1513 32),Z6973,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2415,(R Z7748 u104 104),Z2415,Z2415⟩,Z3536⟩,⟨⟨(R u65 Z849 65),(R Z5188 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u114 Z1746 114),(R (R Z7160 u104 104) u111 111),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u53 Z2722 53),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R Z5274 u124 124),Z940,Z940⟩,⟨Z1815,(R Z7196 u104 104),Z1815,Z1815⟩,(R u53 Z2756 53)⟩,⟨⟨Z251,(R (R (R Z4760 u14 14) u78 78) u109 109),Z251,Z251⟩,⟨Z1122,(R Z5761 u109 109),Z1122,Z1122⟩,⟨(R Z2029 u111 111),(R Z7395 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4851 u14 14) u78 78) u109 109),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1335 u92 92),(R Z6862 u64 64),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2264,(R Z7596 u64 64),Z2264,Z2264⟩,Z3373⟩,⟨⟨Z718,Z4995,Z718,Z718⟩,⟨(R u32 Z1562 32),(R Z7036 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 Z2469 46),(R Z7806 u104 104),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u28 (R u4 Z987 4) 28),(R (R Z5393 u109 109) u120 120),(R u28 (R u4 Z987 4) 28),(R u28 (R u4 Z987 4) 28)⟩,⟨(R u68 Z1854 68),Z7230,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2818 53)⟩,⟨⟨Z304,(R (R Z4782 u14 14) u78 78),Z304,Z304⟩,⟨Z1154,(R Z6348 u64 64),Z1154,Z1154⟩,⟨(R u57 Z2095 57),Z7425,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z532,(R (R Z4869 u14 14) u78 78),Z532,Z532⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6905,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u46 Z2304 46),(R Z7651 u64 64),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3422⟩,⟨⟨Z743,(R Z5048 u124 124),Z743,Z743⟩,⟨(R (R Z1601 u91 91) u96 96),Z7074,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u114 Z2606 114),(R (R Z7847 u64 64) u111 111),(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4029 u14 14) u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1059 117),(R Z5471 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,(R Z7264 u64 64),Z1924,Z1924⟩,(R Z2885 u64 64)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1184 32),Z6740,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2176,Z7459,Z2176,Z2176⟩,Z3211⟩,⟨⟨(R u68 Z574 68),(R (R Z4896 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1495,Z6938,Z1495,Z1495⟩,⟨Z2403,(R (R Z7675 u104 104) u111 111),Z2403,Z2403⟩,Z3488⟩,⟨⟨Z793,(R Z5091 u91 91),Z793,Z793⟩,⟨(R u65 Z1694 65),Z7128,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2660 u113 113),Z3739⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4742 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1102,(R Z5584 u124 124),Z1102,Z1102⟩,⟨Z1981,Z7333,Z1981,Z1981⟩,(R u121 Z2937 121)⟩,⟨⟨Z387,(R (R Z4821 u14 14) u78 78),Z387,Z387⟩,⟨(R u57 Z1253 57),Z6791,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2212,(R Z7488 u64 64),Z2212,Z2212⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4927,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1533,Z6980,Z1533,Z1533⟩,⟨Z2419,(R (R Z7758 u64 64) u104 104),Z2419,Z2419⟩,Z3575⟩,⟨⟨Z864,(R Z5213 u91 91),Z864,Z864⟩,⟨Z1760,(R (R Z7171 u64 64) u111 111),Z1760,Z1760⟩,(R u53 Z2728 53),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u91 91),(R (R Z5288 u109 109) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1822 4),(R Z7201 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2763 53)⟩,⟨⟨Z264,(R (R Z4766 u14 14) u78 78),Z264,Z264⟩,⟨Z1126,(R Z5779 u120 120),Z1126,Z1126⟩,⟨Z2038,Z7401,Z2038,Z2038⟩,(R u57 Z3002 57)⟩,⟨⟨Z476,(R (R (R Z4856 u14 14) u78 78) u124 124),Z476,Z476⟩,⟨Z1339,Z6884,Z1339,Z1339⟩,⟨Z2270,(R Z7615 u111 111),Z2270,Z2270⟩,Z3380⟩,⟨⟨Z722,(R Z5004 u109 109),Z722,Z722⟩,⟨Z1566,Z7041,Z1566,Z1566⟩,⟨(R (R (R Z2502 u104 104) u110 110) u111 111),(R Z7821 u104 104),(R (R (R Z2502 u104 104) u110 110) u111 111),(R (R (R Z2502 u104 104) u110 110) u111 111)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3885,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5421 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R Z7237 u64 64),Z1871,Z1871⟩,(R u53 Z2822 53)⟩,⟨⟨Z315,(R (R Z4787 u14 14) u78 78),Z315,Z315⟩,⟨Z1161,(R Z6568 u64 64),Z1161,Z1161⟩,⟨(R u121 Z2123 121),Z7429,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4876 u14 14) u78 78) u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u28 Z1418 28),(R Z6911 u104 104),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u46 Z2351 46),(R Z7657 u111 111),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3428⟩,⟨⟨(R Z754 u111 111),Z5062,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7080,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u114 (R Z2610 u113 113) 114),Z3691⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4043 u14 14) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,(R Z7284 u111 111),Z1937,Z1937⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z346 4),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1200 32),Z6750,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2183 u110 110),Z7466,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4901 u14 14) u78 78) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1499,(R Z6945 u64 64),Z1499,Z1499⟩,⟨Z2407,(R Z7681 u64 64),Z2407,Z2407⟩,Z3495⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5134 u120 120),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R Z1706 u113 113),(R Z7139 u104 104),(R Z1706 u113 113),(R Z1706 u113 113)⟩,Z2671,Z3745⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z4747 u14 14) u78 78) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1107,(R Z5664 u109 109),Z1107,Z1107⟩,⟨Z1995,Z7341,Z1995,Z1995⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4825 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R Z6805 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,(R Z7530 u64 64),Z2223,Z2223⟩,Z3317⟩,⟨⟨Z706,Z4941,Z706,Z706⟩,⟨(R Z1548 u96 96),Z6999,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2424,(R Z7768 u64 64),Z2424,Z2424⟩,Z3589⟩,⟨⟨(R Z890 u50 50),(R Z5220 u91 91),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1782,Z7176,Z1782,Z1782⟩,(R u53 Z2736 53),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u114 Z903 114),Z5257,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1797,(R Z7185 u111 111),Z1797,Z1797⟩,(R u117 Z2744 117)⟩,⟨⟨(R u65 Z214 65),(R (R Z4752 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1115,Z5691,Z1115,Z1115⟩,⟨Z2016,(R Z7361 u64 64),Z2016,Z2016⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4842 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1299 28),Z6822,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2238 u111 111),Z7571,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3351⟩,⟨⟨Z711,(R Z4961 u91 91),Z711,Z711⟩,⟨(R u32 Z1554 32),(R Z7019 u111 111),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 Z2456 46),(R Z7788 u111 111),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R (R Z5319 u91 91) u109 109),Z970,Z970⟩,⟨(R u4 Z1833 4),Z7215,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2788 117)⟩,⟨⟨(R Z279 u78 78),(R (R Z4772 u14 14) u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1135,(R Z5822 u109 109),Z1135,Z1135⟩,⟨Z2047,Z7413,Z2047,Z2047⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z492 u78 78),(R (R Z4861 u14 14) u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1358,(R Z6895 u104 104),Z1358,Z1358⟩,⟨Z2281,Z7643,Z2281,Z2281⟩,Z3390⟩,⟨⟨Z732,(R Z5018 u124 124),Z732,Z732⟩,⟨Z1571,Z7051,Z1571,Z1571⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7832 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5460 u91 91) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1887 53),(R Z7254 u111 111),(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u117 Z2847 117)⟩,⟨⟨Z328,(R (R Z4792 u14 14) u78 78),Z328,Z328⟩,⟨Z1176,Z6716,Z1176,Z1176⟩,⟨(R u46 Z2147 46),(R Z7447 u104 104),(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3197⟩,⟨⟨(R u28 (R u4 Z554 4) 28),(R (R (R Z4882 u14 14) u78 78) u109 109),(R u28 (R u4 Z554 4) 28),(R u28 (R u4 Z554 4) 28)⟩,⟨Z1473,Z6923,Z1473,Z1473⟩,⟨(R u46 Z2360 46),Z7665,(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3446⟩,⟨⟨(R u32 Z764 32),Z5071,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u32 Z1620 32),Z7109,(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2635,Z3725⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4733 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1088,Z5531,Z1088,Z1088⟩,⟨Z1969,Z7297,Z1969,Z1969⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1230 u96 96) u120 120),Z6767,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2188 u110 110),(R (R Z7476 u104 104) u111 111),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R Z3258 u111 111)⟩,⟨⟨(R Z622 u14 14),Z4916,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1507,(R Z6968 u111 111),Z1507,Z1507⟩,⟨Z2412,(R Z7735 u104 104),Z2412,Z2412⟩,Z3527⟩,⟨⟨(R u65 Z840 65),(R Z5161 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1738 u50 50),(R Z7149 u111 111),(R Z1738 u50 50),(R Z1738 u50 50)⟩,(R u114 Z2696 114),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,Z5263,Z917,Z917⟩,⟨Z1808,Z7192,Z1808,Z1808⟩,(R u117 (R Z2752 u113 113) 117)⟩,⟨⟨Z228,(R (R Z4757 u14 14) u78 78),Z228,Z228⟩,⟨Z1119,Z5737,Z1119,Z1119⟩,⟨(R Z2026 u104 104),(R (R Z7385 u104 104) u111 111),(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z4848 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1320,Z6839,Z1320,Z1320⟩,⟨Z2243,(R Z7577 u64 64),Z2243,Z2243⟩,Z3357⟩,⟨⟨Z715,Z4972,Z715,Z715⟩,⟨(R u32 Z1558 32),(R Z7028 u111 111),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2463,(R Z7797 u104 104),Z2463,Z2463⟩,Z3615⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3877,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R Z5370 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),(R Z7226 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2809 53)⟩,⟨⟨Z301,(R (R Z4777 u14 14) u78 78),Z301,Z301⟩,⟨Z1150,(R Z6028 u64 64),Z1150,Z1150⟩,⟨Z2054,Z7421,Z2054,Z2054⟩,(R u121 Z3039 121)⟩,⟨⟨Z515,(R (R Z4866 u14 14) u78 78),Z515,Z515⟩,⟨(R u28 Z1398 28),Z6902,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2293 u124 124),Z7647,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3417⟩,⟨⟨Z737,(R (R Z5033 u109 109) u124 124),Z737,Z737⟩,⟨Z1595,Z7068,Z1595,Z1595⟩,⟨(R u114 Z2601 114),(R (R Z7840 u104 104) u111 111),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3672⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4011 u14 14) u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1053 117),(R Z5468 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1909 117),Z7260,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R Z2881 u64 64)⟩,⟨⟨Z333,(R (R Z4797 u14 14) u78 78),Z333,Z333⟩,⟨Z1180,Z6733,Z1180,Z1180⟩,⟨Z2164,(R Z7455 u104 104),Z2164,Z2164⟩,(R Z3207 u110 110)⟩,⟨⟨(R u4 Z561 4),(R (R Z4888 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1479,Z6934,Z1479,Z1479⟩,⟨(R u46 (R Z2372 u14 14) 46),Z7671,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,Z3471⟩,⟨⟨(R u32 Z778 32),Z5077,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u1 Z1663 1),(R Z7115 u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2648,Z3733⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4739 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1098,(R Z5564 u109 109),Z1098,Z1098⟩,⟨(R Z1975 u110 110),(R Z7304 u111 111),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z372 68),(R (R Z4816 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1235,Z6785,Z1235,Z1235⟩,⟨Z2198,(R Z7482 u64 64),Z2198,Z2198⟩,(R Z3263 u111 111)⟩,⟨⟨(R Z646 u78 78),Z4921,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1515 32),Z6975,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2416,(R Z7753 u64 64),Z2416,Z2416⟩,Z3538⟩,⟨⟨(R u65 Z851 65),(R Z5210 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u114 Z1750 114),(R Z7161 u104 104),(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u53 Z2723 53),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,(R Z5277 u109 109),Z942,Z942⟩,⟨Z1816,Z7197,Z1816,Z1816⟩,(R u53 Z2757 53)⟩,⟨⟨(R Z253 u14 14),(R (R Z4763 u14 14) u78 78),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1123,(R (R Z5765 u109 109) u124 124),Z1123,Z1123⟩,⟨Z2032,(R (R Z7396 u64 64) u111 111),Z2032,Z2032⟩,Z2999⟩,⟨⟨(R Z462 u14 14),(R (R Z4852 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1336 u92 92),(R (R Z6873 u64 64) u104 104),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2266,(R Z7599 u104 104),Z2266,Z2266⟩,Z3375⟩,⟨⟨Z719,(R Z4998 u120 120),Z719,Z719⟩,⟨(R u32 Z1563 32),Z7038,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2472,(R (R Z7807 u64 64) u104 104),Z2472,Z2472⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3882,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u28 (R u4 Z990 4) 28),(R (R Z5394 u109 109) u124 124),(R u28 (R u4 Z990 4) 28),(R u28 (R u4 Z990 4) 28)⟩,⟨(R u68 Z1859 68),(R Z7232 u104 104),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2819 53)⟩,⟨⟨Z306,(R (R Z4783 u14 14) u78 78),Z306,Z306⟩,⟨Z1157,Z6456,Z1157,Z1157⟩,⟨(R u121 Z2112 121),Z7426,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4873 u14 14) u78 78) u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6907,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2321,Z7652,Z2321,Z2321⟩,Z3424⟩,⟨⟨Z745,(R Z5052 u120 120),Z745,Z745⟩,⟨(R (R Z1602 u91 91) u96 96),Z7075,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7848 u64 64),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4038 u14 14) u78 78) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),(R Z5474 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u46 Z1926 46),(R (R Z7280 u104 104) u111 111),(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1186,(R Z6745 u111 111),Z1186,Z1186⟩,⟨Z2177,(R Z7460 u64 64),Z2177,Z2177⟩,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z577 68),(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1496,(R Z6940 u104 104),Z1496,Z1496⟩,⟨Z2404,(R Z7676 u104 104),Z2404,Z2404⟩,Z3489⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5092 u91 91),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1698 65),(R Z7131 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2661 u113 113),Z3741⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4743 u14 14) u78 78) u109 109),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1103,Z5656,Z1103,Z1103⟩,⟨Z1982,Z7335,Z1982,Z1982⟩,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),(R Z6792 u64 64),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2215,Z7502,Z2215,Z2215⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4933 u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1535,(R Z6981 u64 64),Z1535,Z1535⟩,⟨Z2420,(R Z7762 u64 64),Z2420,Z2420⟩,Z3582⟩,⟨⟨Z885,(R Z5217 u91 91),Z885,Z885⟩,⟨Z1765,(R Z7172 u64 64),Z1765,Z1765⟩,(R u53 Z2729 53),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,(R Z5308 u120 120),Z966,Z966⟩,⟨(R u4 Z1825 4),Z7203,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨Z270,(R (R Z4767 u14 14) u78 78),Z270,Z270⟩,⟨Z1127,(R Z5780 u124 124),Z1127,Z1127⟩,⟨Z2040,(R Z7405 u104 104),Z2040,Z2040⟩,(R u57 Z3010 57)⟩,⟨⟨Z482,(R (R Z4857 u14 14) u78 78),Z482,Z482⟩,⟨(R Z1340 u92 92),Z6886,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2272,(R (R Z7620 u104 104) u111 111),Z2272,Z2272⟩,Z3382⟩,⟨⟨Z723,Z5005,Z723,Z723⟩,⟨Z1567,Z7043,Z1567,Z1567⟩,⟨(R (R Z2503 u110 110) u111 111),(R (R Z7822 u64 64) u104 104),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3886,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5423 u91 91) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),Z7249,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2843 117)⟩,⟨⟨Z316,(R (R Z4788 u14 14) u78 78),Z316,Z316⟩,⟨Z1163,(R Z6600 u64 64),Z1163,Z1163⟩,⟨(R u121 Z2125 121),(R Z7431 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4878 u14 14) u78 78) u109 109),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1447,(R Z6914 u111 111),Z1447,Z1447⟩,⟨(R u46 Z2353 46),Z7658,(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3430⟩,⟨⟨(R Z755 u111 111),Z5064,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7083,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u114 (R Z2611 u113 113) 114),Z3692⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4241 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),(R (R Z5500 u91 91) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u46 Z1939 46),(R Z7290 u111 111),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1202 32),Z6752,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2184 u110 110),(R Z7468 u104 104),(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3237⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4902 u14 14) u78 78) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,Z6957,Z1500,Z1500⟩,⟨Z2408,(R Z7685 u111 111),Z2408,Z2408⟩,Z3498⟩,⟨⟨(R Z809 u96 96),(R Z5135 u124 124),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1712,Z7143,Z1712,Z1712⟩,Z2672,Z3746⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z4748 u14 14) u78 78) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1108,Z5665,Z1108,Z1108⟩,⟨Z1998,(R Z7342 u64 64),Z1998,Z1998⟩,Z2946⟩,⟨⟨(R u65 Z415 65),(R (R Z4838 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z6817 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z7544,Z2224,Z2224⟩,Z3331⟩,⟨⟨Z707,(R Z4944 u109 109),Z707,Z707⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z7000 u64 64),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2425,(R Z7779 u111 111),Z2425,Z2425⟩,Z3591⟩,⟨⟨(R u114 Z894 114),Z5223,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨Z1787,Z7178,Z1787,Z1787⟩,(R u117 Z2737 117),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3826,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u114 Z905 114),Z5258,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1802,Z7186,Z1802,Z1802⟩,(R u117 Z2745 117)⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1116,Z5708,Z1116,Z1116⟩,⟨Z2022,Z7365,Z2022,Z2022⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4845 u14 14) u78 78) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1300 28),(R Z6823 u104 104),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2240 u111 111),(R Z7572 u104 104),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3352⟩,⟨⟨Z712,(R (R Z4963 u91 91) u124 124),Z712,Z712⟩,⟨(R u32 Z1555 32),(R Z7021 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 Z2458 46),(R Z7790 u64 64),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R Z5326 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),Z7217,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2789 117)⟩,⟨⟨(R Z280 u78 78),(R (R Z4773 u14 14) u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1137,(R (R Z5833 u109 109) u120 120),Z1137,Z1137⟩,⟨Z2050,Z7416,Z2050,Z2050⟩,(R u57 Z3015 57)⟩,⟨⟨Z493,(R (R Z4863 u14 14) u78 78),Z493,Z493⟩,⟨Z1367,(R Z6898 u111 111),Z1367,Z1367⟩,⟨(R Z2289 u124 124),Z7644,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3412⟩,⟨⟨Z733,Z5022,Z733,Z733⟩,⟨Z1572,Z7056,Z1572,Z1572⟩,⟨(R u114 Z2598 114),(R (R Z7834 u104 104) u111 111),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4003 u14 14) u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1030 53),(R (R Z5461 u91 91) u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1900 117),Z7255,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2848 117)⟩,⟨⟨Z329,(R (R Z4794 u14 14) u78 78),Z329,Z329⟩,⟨Z1177,Z6719,Z1177,Z1177⟩,⟨(R u46 Z2149 46),(R Z7450 u111 111),(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3199⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4885 u14 14) u78 78) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1474,(R Z6929 u111 111),Z1474,Z1474⟩,⟨(R u46 Z2362 46),(R Z7666 u64 64),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3462⟩,⟨⟨(R u32 Z766 32),(R Z5073 u91 91),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7110,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2639,Z3726⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4735 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1090,(R Z5547 u120 120),Z1090,Z1090⟩,⟨(R (R Z1971 u104 104) u110 110),Z7298,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6776 u111 111),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2189,(R Z7477 u104 104),Z2189,Z2189⟩,Z3259⟩,⟨⟨(R Z623 u14 14),(R Z4917 u120 120),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1509,(R Z6970 u64 64),Z1509,Z1509⟩,⟨Z2413,(R Z7740 u64 64),Z2413,Z2413⟩,Z3528⟩,⟨⟨(R u65 Z843 65),(R Z5162 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R Z7152 u104 104),Z1743,Z1743⟩,(R (R Z2717 u120 120) u124 124),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R Z5265 u124 124),Z935,Z935⟩,⟨Z1813,Z7193,Z1813,Z1813⟩,Z2753⟩,⟨⟨(R Z249 u14 14),(R (R Z4758 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1120,(R Z5748 u120 120),Z1120,Z1120⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z7387 u64 64) u104 104),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z436,(R (R Z4849 u14 14) u78 78),Z436,Z436⟩,⟨Z1322,(R Z6842 u104 104),Z1322,Z1322⟩,⟨Z2245,Z7589,Z2245,Z2245⟩,Z3359⟩,⟨⟨Z716,Z4977,Z716,Z716⟩,⟨(R u32 Z1560 32),(R Z7034 u111 111),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 Z2465 46),Z7801,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3616⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3879,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R Z5378 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),Z7228,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2810 53)⟩,⟨⟨Z302,(R (R (R Z4780 u14 14) u78 78) u120 120),Z302,Z302⟩,⟨Z1151,Z6196,Z1151,Z1151⟩,⟨Z2055,(R Z7422 u64 64),Z2055,Z2055⟩,(R u28 Z3072 28)⟩,⟨⟨Z517,(R (R Z4867 u14 14) u78 78),Z517,Z517⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6903,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R Z2294 u124 124),(R Z7649 u111 111),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3418⟩,⟨⟨Z739,(R Z5035 u109 109),Z739,Z739⟩,⟨Z1599,Z7070,Z1599,Z1599⟩,⟨(R u114 Z2602 114),(R (R (R Z7841 u64 64) u104 104) u111 111),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3680⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4013 u14 14) u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),(R (R Z5469 u91 91) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),(R Z7262 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R Z2883 u64 64)⟩,⟨⟨Z334,(R (R Z4798 u14 14) u78 78),Z334,Z334⟩,⟨Z1181,Z6734,Z1181,Z1181⟩,⟨Z2166,Z7456,Z2166,Z2166⟩,(R Z3208 u110 110)⟩,⟨⟨(R u28 (R u4 Z563 4) 28),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u28 (R u4 Z563 4) 28),(R u28 (R u4 Z563 4) 28)⟩,⟨Z1481,Z6936,Z1481,Z1481⟩,⟨(R u46 (R Z2374 u14 14) 46),(R Z7672 u64 64),(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩,Z3472⟩,⟨⟨(R Z780 u14 14),(R Z5085 u124 124),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1689 65),Z7116,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2649,Z3735⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4740 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1099,Z5571,Z1099,Z1099⟩,⟨(R (R Z1976 u104 104) u110 110),Z7305,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z377 68),(R (R Z4817 u14 14) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),(R Z6787 u104 104),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R Z7486 u111 111),Z2207,Z2207⟩,Z3293⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4925,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1525 u14 14),(R Z6976 u104 104),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2417,(R (R Z7756 u104 104) u111 111),Z2417,Z2417⟩,Z3540⟩,⟨⟨(R u65 Z854 65),(R Z5211 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u114 Z1752 114),(R (R Z7162 u64 64) u104 104),(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R u53 Z2725 53),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z950,(R Z5281 u120 120),Z950,Z950⟩,⟨Z1817,(R Z7199 u111 111),Z1817,Z1817⟩,(R u53 Z2761 53)⟩,⟨⟨(R Z254 u14 14),(R (R (R Z4764 u14 14) u78 78) u120 120),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1124,(R Z5766 u109 109),Z1124,Z1124⟩,⟨Z2033,(R Z7397 u64 64),Z2033,Z2033⟩,(R u57 Z3000 57)⟩,⟨⟨Z464,(R (R Z4854 u14 14) u78 78),Z464,Z464⟩,⟨(R Z1337 u92 92),(R (R Z6882 u64 64) u111 111),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2268,(R Z7602 u111 111),Z2268,Z2268⟩,Z3376⟩,⟨⟨Z720,(R Z4999 u124 124),Z720,Z720⟩,⟨Z1564,Z7039,Z1564,Z1564⟩,⟨Z2499,Z7810,Z2499,Z2499⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3883,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R Z5416 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),(R Z7235 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2820 53)⟩,⟨⟨Z309,(R (R (R Z4784 u14 14) u78 78) u91 91),Z309,Z309⟩,⟨Z1158,(R Z6481 u111 111),Z1158,Z1158⟩,⟨(R u121 Z2117 121),Z7427,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z541,(R (R Z4874 u14 14) u78 78),Z541,Z541⟩,⟨(R u28 Z1409 28),Z6908,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u46 Z2349 46),(R Z7654 u104 104),(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3425⟩,⟨⟨Z748,Z5057,Z748,Z748⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7076 u104 104),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R (R Z7852 u64 64) u111 111),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4039 u14 14) u78 78) u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),(R (R Z5478 u91 91) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1928,(R Z7281 u104 104),Z1928,Z1928⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1191 32),Z6746,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2178,(R Z7462 u104 104),Z2178,Z2178⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4899 u14 14) u78 78) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1497,(R Z6943 u111 111),Z1497,Z1497⟩,⟨Z2405,(R (R Z7677 u64 64) u104 104),Z2405,Z2405⟩,Z3491⟩,⟨⟨(R Z806 u78 78),(R Z5097 u91 91),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1700 65),Z7135,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2665 u113 113),Z3742⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4744 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1104,(R Z5660 u124 124),Z1104,Z1104⟩,⟨Z1984,(R Z7337 u104 104),Z1984,Z1984⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4823 u14 14) u78 78) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R Z6803 u111 111),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,(R Z7506 u104 104),Z2217,Z2217⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨(R Z651 u109 109),(R Z4934 u124 124),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1544,(R Z6995 u104 104),Z1544,Z1544⟩,⟨Z2421,(R Z7766 u111 111),Z2421,Z2421⟩,Z3585⟩,⟨⟨(R Z887 u50 50),(R (R Z5218 u91 91) u120 120),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1770,Z7173,Z1770,Z1770⟩,(R u53 Z2732 53),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),(R Z5310 u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1827 4),Z7205,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R Z275 u78 78),(R (R Z4768 u14 14) u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1128,(R Z5784 u120 120),Z1128,Z1128⟩,⟨Z2042,Z7409,Z2042,Z2042⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z487 u78 78),(R (R Z4858 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u28 Z1346 28),Z6889,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2273,(R (R Z7622 u64 64) u104 104),Z2273,Z2273⟩,Z3384⟩,⟨⟨Z724,(R Z5009 u124 124),Z724,Z724⟩,⟨Z1568,Z7044,Z1568,Z1568⟩,⟨(R (R (R Z2504 u104 104) u110 110) u111 111),(R Z7824 u111 111),(R (R (R Z2504 u104 104) u110 110) u111 111),(R (R (R Z2504 u104 104) u110 110) u111 111)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3973 u14 14) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5451 u91 91) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),Z7250,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2844 117)⟩,⟨⟨Z322,(R (R Z4789 u14 14) u78 78),Z322,Z322⟩,⟨Z1165,(R (R Z6672 u64 64) u104 104),Z1165,Z1165⟩,⟨(R Z2131 u109 109),Z7432,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z546,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),Z546,Z546⟩,⟨Z1469,(R Z6916 u64 64),Z1469,Z1469⟩,⟨(R u46 Z2354 46),(R Z7659 u64 64),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3441⟩,⟨⟨(R Z756 u111 111),(R Z5065 u109 109),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u32 Z1614 32),Z7095,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2613,Z3696⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4254 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1070,(R (R Z5506 u91 91) u124 124),Z1070,Z1070⟩,⟨(R u46 Z1942 46),(R (R Z7291 u64 64) u111 111),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1209,Z6754,Z1209,Z1209⟩,⟨(R Z2185 u110 110),Z7472,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3242⟩,⟨⟨Z599,(R (R Z4903 u14 14) u78 78),Z599,Z599⟩,⟨(R u32 Z1501 32),Z6959,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2409,(R (R Z7686 u64 64) u111 111),Z2409,Z2409⟩,Z3501⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5136,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1734,Z7145,Z1734,Z1734⟩,Z2673,Z3749⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4749 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1110,Z5670,Z1110,Z1110⟩,⟨Z2000,Z7354,Z2000,Z2000⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z4839 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z6819,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,(R (R Z7554 u104 104) u111 111),Z2225,Z2225⟩,Z3337⟩,⟨⟨Z708,(R Z4954 u91 91),Z708,Z708⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7006 u111 111),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2426,(R Z7781 u64 64),Z2426,Z2426⟩,Z3593⟩,⟨⟨(R u114 Z897 114),Z5247,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1788,Z7179,Z1788,Z1788⟩,(R u117 Z2739 117),Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28109 ok28109)
