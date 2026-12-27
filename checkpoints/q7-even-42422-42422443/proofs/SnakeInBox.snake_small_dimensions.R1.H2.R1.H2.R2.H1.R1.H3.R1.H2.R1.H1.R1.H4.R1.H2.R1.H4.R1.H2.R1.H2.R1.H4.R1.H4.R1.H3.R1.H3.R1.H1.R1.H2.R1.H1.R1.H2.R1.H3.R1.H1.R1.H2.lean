import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s30221 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 90117) (lf 90117)) (node (lf 1515689) (lf 17046683676) (lf 1515689) (lf 1515689)) (node (lf 1663051) (lf 963869282075836468) (lf 1663051) (lf 1663051)) (node (lf 2056395) (lf 1022420479841370138) (lf 2056395) (lf 2056395))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 16174686383) (lf 1135039055815114780) (lf 16174686383) (lf 16174686383)) (node (lf 114912858317001) (lf 1144046255204073526) (lf 114912858317001) (lf 114912858317001)) (node (lf 111830139851395718072385586) (lf 1022431477910601798) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013723795) (lf 95666437783598) (lf 12013723795) (lf 12013723795)) (node (lf 11511308765289750364184) (lf 131955086458956) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 66526963769429) (lf 9150666037728258162766) (lf 66526963769429) (lf 66526963769429)) (node (lf 16711884985) (lf 14765113358) (lf 16711884985) (lf 16711884985))) (node (node (lf 33537319477269) (lf 1144026464598868044) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685090977) (lf 927837185984872494) (lf 12685090977) (lf 12685090977)) (node (lf 1892579) (lf 9372081019704308629600) (lf 1892579) (lf 1892579)) (node (lf 3195163) (lf 107762877497376) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335431) (lf 3342687) (lf 1335431) (lf 1335431)) (node (lf 11879669901) (lf 125351036895260) (lf 11879669901) (lf 11879669901)) (node (lf 114912724082885) (lf 9371972909123995729972) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 10738229280) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887580933094851559428) (lf 125353386082332) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3959840787) (lf 136351119769646) (lf 3959840787) (lf 3959840787)) (node (lf 8855378520966094717072) (lf 1144016568389894202) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007157) (lf 5903597691702104670220) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 927840488210939956) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 15033172052) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008925627905540248) (lf 1135030259721961556) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054703836) (lf 96766955749396) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1335331) (lf 139647037456468) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 9371783754641110941742) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 138003474382860) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227943) (lf 108862791794726) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1351813) (lf 3539307) (lf 1351813) (lf 1351813)) (node (lf 1433647) (lf 963883575726948380) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1008919572671742006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 11140882470) (lf 16175194343) (lf 16175194343))) (node (node (lf 927837190414786694) (lf 12483338298) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 101716973740197) (lf 12482723894) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308436063486623812) (lf 8486529196882861523002) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443547829) (lf 87970325725196) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825475609) (lf 8926167094) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504349) (lf 15301640282) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510305359) (lf 1080981565830021206) (lf 6510305359) (lf 6510305359)) (node (lf 3482023) (lf 91269531746326) (lf 3482023) (lf 3482023))) (node (node (lf 12148088997) (lf 1035953267547095140) (lf 12148088997) (lf 12148088997)) (node (lf 1630279) (lf 9371909855430677545006) (lf 1630279) (lf 1630279)) (node (lf 16175112361) (lf 1022401787740766228) (lf 16175112361) (lf 16175112361)) (node (lf 3277113) (lf 114361557975096) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79791760605869320014184452) (lf 3424633) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015105904807) (lf 1144031961552699420) (lf 105015105904807) (lf 105015105904807)) (node (lf 936862535504150670) (lf 125351037190198) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175194321) (lf 1022431476971077688) (lf 16175194321) (lf 16175194321))) (node (node (lf 14026940559) (lf 16107233392) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930803) (lf 117660227125306) (lf 34638441930803) (lf 34638441930803)) (node (lf 119311441649815) (lf 9372081008709192351820) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 84671925010446) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738707979) (lf 1008908577555300357) (lf 50031738707979) (lf 50031738707979)) (node (lf 69823216705591) (lf 131956831289446) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401054597152) (lf 1144037459110920282) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260687) (lf 96767358402586) (lf 3260687) (lf 3260687))) (node (node (lf 1384489) (lf 1144052852743716988) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 9372080992216517935150) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 1130500273559961622) (lf 909355) (lf 909355)) (node (lf 3342661) (lf 107764890763326) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548871) (lf 3211609) (lf 548871) (lf 548871)) (node (lf 3959775243) (lf 1135002771930857500) (lf 3959775243) (lf 3959775243)) (node (lf 6107521091) (lf 1080962874132299828) (lf 6107521091) (lf 6107521091)) (node (lf 1941613) (lf 10335576090) (lf 1941613) (lf 1941613))) (node (node (lf 5033287691) (lf 229383) (lf 5033287691) (lf 5033287691)) (node (lf 1450153) (lf 98967723868206) (lf 1450153) (lf 1450153)) (node (lf 123709085573321) (lf 8265060181606887161914) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007251) (lf 16845946950) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 1026916381478387758) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 13825114190) (lf 12416622761) (lf 12416622761)) (node (lf 103971162662587912732344344) (lf 117653784674388) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007707) (lf 5903651739295679725588) (lf 1007707) (lf 1007707))) (node (node (lf 10478020865789331144716) (lf 1144027564110495822) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 104466222612656) (lf 1026916379263418414) (lf 104466222612656) (lf 104466222612656)) (node (lf 13134604257418382426180) (lf 9372081021903331885156) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490077) (lf 14765260832) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3391845) (lf 1597579) (lf 1597579)) (node (lf 15906250917) (lf 1026922976333217820) (lf 15906250917) (lf 15906250917)) (node (lf 121510062301381) (lf 9372062981116543303732) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941709) (lf 1022418281489170468) (lf 1941709) (lf 1941709))) (node (node (lf 13758472331) (lf 138547391594524) (lf 13758472331) (lf 13758472331)) (node (lf 12550824099) (lf 102266661453876) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 9298122885732774887482) (lf 1728595) (lf 1728595)) (node (lf 8121131061) (lf 5682263784414951669772) (lf 8121131061) (lf 8121131061))) (node (node (lf 118207768879251) (lf 98964972716084) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178115550791936065562) (lf 16643981396) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454455960) (lf 1144039658134208596) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 9335178535360133824700) (lf 103364025614356) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2886000675) (lf 1117010364258517078) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 8265069182209072152622) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781927) (lf 1022405085873045518) (lf 16577781927) (lf 16577781927)) (node (lf 3440943) (lf 103365904662576) (lf 3440943) (lf 3440943)))) (node (node (node (lf 319495) (lf 3441009) (lf 319495) (lf 319495)) (node (lf 34637904994343) (lf 117653516222492) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436465223) (lf 6040485942) (lf 5436465223) (lf 5436465223)) (node (lf 17114718439) (lf 1022424879364341808) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731791) (lf 14362001413) (lf 2214731791) (lf 2214731791)) (node (lf 103916265447573) (lf 14362001462) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308436063486509076) (lf 9372026955618059157562) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147495) (lf 104463000387596) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780631) (lf 131950321729590) (lf 10805780631) (lf 10805780631)) (node (lf 1423205656064065564) (lf 16912449626) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 8523620431) (lf 8412724221582542372950) (lf 8523620431) (lf 8523620431)) (node (lf 3211529) (lf 7010609507207108591638) (lf 3211529) (lf 3211529))) (node (node (lf 8412526037914533249156) (lf 1144039658738401380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 8855446057362144362542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712081577) (lf 1022413882368851988) (lf 16712081577) (lf 16712081577)) (node (lf 3440955) (lf 7231979464182001549372) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646727) (lf 3219847) (lf 1646727) (lf 1646727)) (node (lf 7010555477762724118670) (lf 131948912263196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071970524325265550) (lf 1035951066443415606) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16174948529) (lf 1022421581634715708) (lf 16174948529) (lf 16174948529))) (node (node (lf 11879587985) (lf 16912539772) (lf 11879587985) (lf 11879587985)) (node (lf 31339772698647) (lf 126456320278586) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004270019068102) (lf 963883575995449422) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 66528440164409) (lf 91268994875406) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10403070090) (lf 1035930177802911802) (lf 10403070090) (lf 10403070090)) (node (lf 12819325103) (lf 136355548954736) (lf 12819325103) (lf 12819325103)) (node (lf 123709622460577) (lf 1144040757645852762) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195157) (lf 107762474844186) (lf 3195157) (lf 3195157))) (node (node (lf 3288670245) (lf 12482723868) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 1144013269854765108) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 1130512368188047382) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3260743) (lf 14765506622) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 1400971) (lf 1026919677798285340) (lf 1400971) (lf 1400971)) (node (lf 13758980235) (lf 8486466143189543338036) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 1022413883174158368) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624254603) (lf 98965106622492) (lf 13624254603) (lf 13624254603)) (node (lf 16174686377) (lf 113261375242286) (lf 16174686377) (lf 16174686377)) (node (lf 123709085556937) (lf 8412643141396086767674) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023635) (lf 16846028880) (lf 2023635) (lf 2023635))) (node (node (lf 83418980732527781374738436) (lf 1116988374160179246) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136901614280857) (lf 125358150811726) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709622509769) (lf 123151745499220) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056379) (lf 990876590349172756) (lf 2056379) (lf 2056379))) (node (node (lf 10625756950164750401552) (lf 126452897726548) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 103366442483872) (lf 1144009971319881774) (lf 103366442483872) (lf 103366442483872)) (node (lf 16443547845) (lf 9372081023002843512934) (lf 16443547845) (lf 16443547845)) (node (lf 3244321) (lf 14765293604) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12684927117) (lf 963882476215304220) (lf 12684927117) (lf 12684927117)) (node (lf 121510062301325) (lf 1026922976333217846) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211023) (lf 1022431475628900388) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961448974183116652550) (lf 11678031918) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638579237) (lf 117659824472116) (lf 31339638579237) (lf 31339638579237)) (node (lf 6107586627) (lf 1080966172667232314) (lf 6107586627) (lf 6107586627)) (node (lf 7852564565) (lf 990873291277369356) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253401) (lf 1116991672560844852) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 123159664394326) (lf 105015911276699) (lf 105015911276699)) (node (lf 139103322218701) (lf 1135039055815114836) (lf 139103322218701) (lf 139103322218701)) (node (lf 1148555360443678910) (lf 108861583835156) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 11476983971) (lf 136348368306266) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115943860034904068) (lf 9371873826633658515502) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16711999717) (lf 1022420479036063758) (lf 16711999717) (lf 16711999717)) (node (lf 3309873) (lf 990906279042613296) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 91277957943850287122169894) (lf 131948912214044) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 43435743043599) (lf 117653784674358) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718383) (lf 1022435874480783408) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 1089626) (lf 3288473613) (lf 3288473613)) (node (lf 103915996881045) (lf 15435874358) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401623) (lf 1144026463994544204) (lf 5973401623) (lf 5973401623)) (node (lf 8523800663) (lf 118756651761676) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393365) (lf 139646903238710) (lf 12416393365) (lf 12416393365)) (node (lf 12685107381) (lf 131956428636256) (lf 12685107381) (lf 12685107381)) (node (lf 8523538511) (lf 9298194958719975735382) (lf 8523538511) (lf 8523538511)) (node (lf 3326217) (lf 104463671476246) (lf 3326217) (lf 3326217))) (node (node (lf 56628540203047) (lf 1135033558861054054) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 8855464071760653877294) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117019166727536808) (lf 124809334915092) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3277117) (lf 990896384243122236) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1646725) (lf 3441021) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715618958) (lf 1117015860944044060) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192783) (lf 1035953265466703926) (lf 62128917192783) (lf 62128917192783)) (node (lf 958547) (lf 124809335242812) (lf 958547) (lf 958547))) (node (node (lf 1543675923) (lf 17046757502) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 139650460008506) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108004270018969750) (lf 1008919572671840334) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 13872496543863466033208) (lf 103363622961166) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102264984453258) (lf 1135009369000722437) (lf 102264984453258) (lf 102264984453258)) (node (lf 139650796044462) (lf 139654620758136) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709823778976) (lf 1135043453861691482) (lf 123709823778976) (lf 123709823778976)) (node (lf 3326229) (lf 14765211674) (lf 3326229) (lf 3326229))) (node (node (lf 11879653543) (lf 14362001436) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 9371783757939645825076) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 10067140630) (lf 1941707) (lf 1941707)) (node (lf 3178833) (lf 114362497499206) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 12550758563) (lf 1144013269854748700) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 1144013269855060020) (lf 1679437) (lf 1679437)) (node (lf 16980517101) (lf 1022425977802244128) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476885643) (lf 8926167068) (lf 11476885643) (lf 11476885643)) (node (lf 3959857203) (lf 123156980039726) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353737) (lf 102260621869114) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859795) (lf 16846094424) (lf 1859795) (lf 1859795))) (node (node (lf 83572884127876) (lf 98959670804485) (lf 83572884127876) (lf 83572884127876)) (node (lf 1531963) (lf 138552290541646) (lf 1531963) (lf 1531963)) (node (lf 136903762043033) (lf 138546787336276) (lf 136903762043033) (lf 136903762043033)) (node (lf 1711436586065756220) (lf 87970862596116) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10625756950164750401552) (lf 138547391594580) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13624713411) (lf 8264979110216524578862) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 1022405085738827788) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195173) (lf 7010609516003201613862) (lf 3195173) (lf 3195173)))) (node (node (node (lf 303109) (lf 3359083) (lf 303109) (lf 303109)) (node (lf 1062946280492531852) (lf 1080976068271767580) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8707854109071898132676) (lf 1117004865827602486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927727) (lf 1022425978204897318) (lf 7449927727) (lf 7449927727))) (node (node (lf 113811198697611) (lf 442373) (lf 113811198697611) (lf 113811198697611)) (node (lf 33538661720085) (lf 131953475846196) (lf 33538661720085) (lf 33538661720085)) (node (lf 117661905731730) (lf 8855446063959214129210) (lf 117661905731730) (lf 117661905731730)) (node (lf 16712114405) (lf 990876589812301836) (lf 16712114405) (lf 16712114405))) (node (node (lf 5972893719) (lf 102258474139653) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150619963546) (lf 136353804124246) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553499295948) (lf 1144052852273938516) (lf 138553499295948) (lf 138553499295948)) (node (lf 3162371) (lf 84672461881366) (lf 3162371) (lf 3162371))) (node (node (lf 55528894308389) (lf 139647037456474) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 1116988373153251374) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711999689) (lf 1022435872199081998) (lf 16711999689) (lf 16711999689)) (node (lf 3522869) (lf 7010609525898806263864) (lf 3522869) (lf 3522869)))) (node (node (node (lf 204817) (lf 3539315) (lf 204817) (lf 204817)) (node (lf 97318524477583) (lf 117653784674332) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967751) (lf 1117010363385823286) (lf 131405666967751) (lf 131405666967751)) (node (lf 1657386792662171728) (lf 11812167728) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5436219409) (lf 15301927012) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759956) (lf 17046683702) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7986667543) (lf 9371981929517390020684) (lf 7986667543) (lf 7986667543)) (node (lf 7986667575) (lf 81373390077966) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139161) (lf 927843786745823290) (lf 14564139161) (lf 14564139161)) (node (lf 16980091061) (lf 131956697071716) (lf 16980091061) (lf 16980091061)) (node (lf 6510288977) (lf 1026943867054456922) (lf 6510288977) (lf 6510288977)) (node (lf 3326221) (lf 6936696432321592819738) (lf 3326221) (lf 3326221))) (node (node (lf 8486285992611741450374) (lf 1144046255673950320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 9371981913024715604014) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 1022405086409916438) (lf 893027) (lf 893027)) (node (lf 3547567) (lf 108864268189756) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384601) (lf 3359103) (lf 1384601) (lf 1384601)) (node (lf 1369121227842846736) (lf 1135032458745249820) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 62128917192777) (lf 1135033558256894006) (lf 62128917192777) (lf 62128917192777)) (node (lf 974899) (lf 120959030550590) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 837765197128482862) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 13690945612) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882133) (lf 9150593980134220103758) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775325369) (lf 108861181181966) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15944730714125) (lf 1144016568389681159) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819308721) (lf 810743596075876398) (lf 12819308721) (lf 12819308721)) (node (lf 843875) (lf 9298194964217533874272) (lf 843875) (lf 843875)) (node (lf 3277079) (lf 6789194540624220913696) (lf 3277079) (lf 3277079))) (node (node (lf 12416524453) (lf 15435874332) (lf 12416524453) (lf 12416524453)) (node (lf 1646789) (lf 8855355988668131672116) (lf 1646789) (lf 1646789)) (node (lf 1958091) (lf 1022407285701640218) (lf 1958091) (lf 1958091)) (node (lf 3293521) (lf 14765654096) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 95663149137948) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 98962086985780) (lf 5302231115) (lf 5302231115)) (node (lf 2056363) (lf 1022431474957811738) (lf 2056363) (lf 2056363))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 11879702697) (lf 1144046255204073500) (lf 11879702697) (lf 11879702697)) (node (lf 123709085573325) (lf 1135043453861691446) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023669) (lf 1022435875957178438) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 95666572001326) (lf 14161207443) (lf 14161207443)) (node (lf 94300641405253634983526424) (lf 136353133035596) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426865737) (lf 9298276019115222040654) (lf 66526426865737) (lf 66526426865737)) (node (lf 1121531563521802424) (lf 5903633724897170210836) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 33537319477261) (lf 963883579015348302) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685025441) (lf 95663149203502) (lf 12685025441) (lf 12685025441)) (node (lf 1859779) (lf 9371981942711529554020) (lf 1859779) (lf 1859779)) (node (lf 3244315) (lf 108862389141536) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 11476967565) (lf 131948911968284) (lf 11476967565) (lf 11476967565)) (node (lf 121510062301387) (lf 9371981916323250487348) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941733) (lf 15235022880) (lf 1941733) (lf 1941733))) (node (node (lf 81000833945388945089052676) (lf 126452897726492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550840499) (lf 138550143057966) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906966672) (lf 963872580879171642) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8389599349) (lf 6493893502061884063756) (lf 8389599349) (lf 8389599349))) (node (node (lf 10256632912558071889926) (lf 98964972666932) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178124558541550665770) (lf 15301640276) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454570648) (lf 1144037459110920276) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1139548161054703804) (lf 101165002326036) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2617548835) (lf 117656804606038) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 8265060175009817395246) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 15234859020) (lf 16040911047) (lf 16040911047)) (node (lf 3260711) (lf 114360350015526) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (node (lf 26941189349415) (lf 113255738097692) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898083468) (lf 1026933971449659446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114734831) (lf 15235072038) (lf 17114734831) (lf 17114734831))) (node (node (lf 927837190347636870) (lf 12483354682) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 101716973740181) (lf 13690830902) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544182333624451366932) (lf 8855464078357723643962) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1135043461982748852) (lf 96766418878476) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5972959257) (lf 8926216246) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860085) (lf 15435874394) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523620443) (lf 1117010363385856086) (lf 8523620443) (lf 8523620443)) (node (lf 3514795) (lf 96767089967126) (lf 3514795) (lf 3514795))) (node (node (lf 15369314469) (lf 1117018060839911524) (lf 15369314469) (lf 15369314469)) (node (lf 56630151028807) (lf 1116988373153300526) (lf 56630151028807) (lf 56630151028807)) (node (lf 16711983305) (lf 1022405086275698708) (lf 16711983305) (lf 16711983305)) (node (lf 3309881) (lf 990910677626060856) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1187975) (lf 3449251) (lf 1187975) (lf 1187975)) (node (lf 96218744414351) (lf 123151745499164) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781587041621250719886) (lf 131948912263222) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507191877809) (lf 12348842040) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805715085) (lf 16644087928) (lf 10805715085) (lf 10805715085)) (node (lf 31339772796967) (lf 12482986042) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 963883575726997582) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 6493974567954688507918) (lf 17114783959) (lf 17114783959))) (node (node (lf 10404224881745549475850) (lf 1008908577555300359) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 69823216705583) (lf 136354877866086) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961617) (lf 1035953265466703962) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293455) (lf 101165404979226) (lf 3293455) (lf 3293455))) (node (node (lf 2751782949) (lf 11677319196) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 98961684086836) (lf 5436416071) (lf 5436416071)) (node (lf 811083) (lf 1022418280549646358) (lf 811083) (lf 811083)) (node (lf 3162439) (lf 108864402407486) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3227993) (lf 155659) (lf 155659)) (node (lf 1433771) (lf 1144009971319816220) (lf 1433771) (lf 1433771)) (node (lf 6107521035) (lf 1116991671688134708) (lf 6107521035) (lf 6107521035)) (node (lf 7584194661) (lf 15234973722) (lf 7584194661) (lf 7584194661))) (node (node (lf 9597722763) (lf 1105948) (lf 9597722763) (lf 9597722763)) (node (lf 1450129) (lf 11677384750) (lf 1450129) (lf 1450129)) (node (lf 132506252353743) (lf 8412634134196832010298) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007219) (lf 1022435876628267088) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 1035923580733145134) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 117661569302606) (lf 12416622745) (lf 12416622745)) (node (lf 103972048106303450790821912) (lf 1008923970718318676) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1007675) (lf 6493947549655459119124) (lf 1007675) (lf 1007675))) (node (node (lf 10478020867438799912972) (lf 117656804573268) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 104466222612640) (lf 1080959575597170734) (lf 104466222612640) (lf 104466222612640)) (node (lf 13134604257418382426148) (lf 9150666050922397696102) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522845) (lf 96768029491236) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (node (lf 12685025421) (lf 1080966172666970140) (lf 12685025421) (lf 12685025421)) (node (lf 130306155323589) (lf 9372080995515052818484) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 1022420480512458788) (lf 1957999) (lf 1957999))) (node (node (lf 13758505101) (lf 138546786828295) (lf 13758505101) (lf 13758505101)) (node (lf 12550824083) (lf 112162266251316) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 9371909862027747311674) (lf 5839167571) (lf 5839167571)) (node (lf 8389566565) (lf 5903624713299868942348) (lf 8389566565) (lf 8389566565))) (node (node (lf 83573018345606) (lf 1026919680013271092) (lf 83573018345606) (lf 83573018345606)) (node (lf 94905178124557991190806554) (lf 16912449620) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6107586587) (lf 1135033558256894036) (lf 6107586587) (lf 6107586587)) (node (lf 2089087) (lf 104463537258516) (lf 2089087) (lf 2089087))) (node (node (lf 11208532131) (lf 1144031962157006934) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 8412643134799017001006) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 1022408384407977998) (lf 15503777959) (lf 15503777959)) (node (lf 3457327) (lf 104465416306736) (lf 3457327) (lf 3457327)))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (node (lf 26941189316623) (lf 6040485916) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 131948912214070) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 1022425978875985968) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473615) (lf 14362386518) (lf 3288473615) (lf 3288473615)) (node (lf 101716973625493) (lf 737334) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 9372062984415078187066) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 108861046964236) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393367) (lf 136348368306230) (lf 12416393367) (lf 12416393367)) (node (lf 12685107381) (lf 17046683738) (lf 12685107381) (lf 12685107381)) (node (lf 6107619407) (lf 8855446079352376918102) (lf 6107619407) (lf 6107619407)) (node (lf 3227913) (lf 7305757412386998288406) (lf 3227913) (lf 3227913))) (node (node (lf 1368103) (lf 1080990363332509798) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 9150593962542034059310) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1117024664420122824) (lf 1022418280415428628) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3473723) (lf 7305766440476973973564) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1187973) (lf 3375485) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651750) (lf 139646433181724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 1080987063388209206) (lf 1712209) (lf 1712209)) (node (lf 1085498367919390896) (lf 1022425979681292348) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14027071633) (lf 17046683653) (lf 14027071633) (lf 14027071633)) (node (lf 34638307680295) (lf 131953878499386) (lf 34638307680295) (lf 34638307680295)) (node (lf 972895731106496662) (lf 8265105228598277226574) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1693419988264583256) (lf 96766553096206) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12483518610) (lf 1080966172666970117) (lf 12483518610) (lf 12483518610)) (node (lf 17114325179) (lf 138554572243056) (lf 17114325179) (lf 17114325179)) (node (lf 123709823844560) (lf 1117024657037197402) (lf 123709823844560) (lf 123709823844560)) (node (lf 3227925) (lf 990906277566218266) (lf 3227925) (lf 3227925))) (node (node (lf 3825541157) (lf 13690830876) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 837768492375031860) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 1022431474689376278) (lf 1958125) (lf 1958125)) (node (lf 3342663) (lf 990900782826569796) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3391835) (lf 548883) (lf 548883)) (node (lf 11745452195) (lf 1035926877187244060) (lf 11745452195) (lf 11745452195)) (node (lf 13893198019) (lf 1008905279020679220) (lf 13893198019) (lf 13893198019)) (node (lf 7315693645) (lf 1022418281220735008) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403045515) (lf 8925921308) (lf 10403045515) (lf 10403045515)) (node (lf 16174686353) (lf 11677630510) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353741) (lf 9150512904345811009594) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023603) (lf 124809335472216) (lf 2023603) (lf 2023603))) (node (node (lf 83418980840614172431630340) (lf 1135002772535476270) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16711622825) (lf 126457662455886) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930391) (lf 125351037190228) (lf 136904298930391) (lf 136904298930391)) (node (lf 2072701) (lf 84672327663636) (lf 2072701) (lf 2072701))) (node (node (lf 1297089471455658008) (lf 131950321729620) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1597507) (lf 7600896323561772761134) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 9372081028500401651824) (lf 16443547813) (lf 16443547813)) (node (lf 3277089) (lf 96768163708966) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3408231) (lf 1089541) (lf 1089541)) (node (lf 15906152589) (lf 112156226453532) (lf 15906152589) (lf 15906152589)) (node (lf 130306155323533) (lf 1080966172666970166) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 15235055652) (lf 7584210991) (lf 7584210991))) (node (node (lf 9961593089371192508422) (lf 11678048302) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538930286629) (lf 12080332852) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107586579) (lf 1116994970223067194) (lf 6107586579) (lf 6107586579)) (node (lf 7852564533) (lf 81373255860236) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677910037) (lf 1135006070465789957) (lf 1677910037) (lf 1677910037)) (node (lf 102816351084699) (lf 125358687682646) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553499295948) (lf 1144046255204073556) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204511772862) (lf 990906277163565076) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 12013854883) (lf 138546787336197) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 1008901980485746734) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023753) (lf 1022425976594284558) (lf 15504023753) (lf 15504023753)) (node (lf 3375413) (lf 114361021104176) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (node (lf 91277957943849737030778894) (lf 136347495596060) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5302181903) (lf 1008923970718318646) (lf 5302181903) (lf 5302181903)) (node (lf 16040714415) (lf 124809335144496) (lf 16040714415) (lf 16040714415))) (node (node (lf 5435957261) (lf 1106010) (lf 5435957261) (lf 5435957261)) (node (lf 134702322458773) (lf 16107044918) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 8412724216084984234060) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 14765096972) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877013) (lf 139646432886791) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021045) (lf 136354475212896) (lf 139100906021045) (lf 139100906021045)) (node (lf 1576329145255411790) (lf 9372026971011221946454) (lf 1576329145255411790) (lf 1576329145255411790)) (node (lf 3195149) (lf 990900779739562006) (lf 3195149) (lf 3195149))) (node (node (lf 88858040197222780681601030) (lf 1144040758115811430) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023109831) (lf 9150611976940543574062) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664419893416) (lf 15234924564) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3277119) (lf 104466221613116) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1253521) (lf 3473789) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 1135030259721961500) (lf 1450033) (lf 1450033)) (node (lf 62127843434513) (lf 1080989262411497526) (lf 62127843434513) (lf 62127843434513)) (node (lf 958515) (lf 138003474776124) (lf 958515) (lf 958515))) (node (node (lf 1812111379) (lf 810743599364210734) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 113263388508236) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 1135020364117262414) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1693419988264353848) (lf 104463134605326) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 18143888236565) (lf 1135009369605242938) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819341497) (lf 139654889193596) (lf 12819341497) (lf 12819341497)) (node (lf 123709555343520) (lf 1144050653250650202) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162391) (lf 6493992592248802672672) (lf 3162391) (lf 3162391))) (node (node (lf 12416524455) (lf 737308) (lf 12416524455) (lf 12416524455)) (node (lf 1646791) (lf 918833285667848244) (lf 1646791) (lf 1646791)) (node (lf 1941675) (lf 15234940950) (lf 1941675) (lf 1941675)) (node (lf 3211601) (lf 118760544075846) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1335429) (lf 1335429)) (node (lf 12550758539) (lf 102258474139676) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 8412724202890844700724) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177933) (lf 1022431475360464928) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624369291) (lf 5637373959) (lf 13624369291) (lf 13624369291)) (node (lf 3959873587) (lf 125356003328046) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353681) (lf 1026922976333430842) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859763) (lf 1802339) (lf 1859763) (lf 1859763))) (node (node (lf 810731505810817156) (lf 98964972421172) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638710399003) (lf 139651802185806) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930377) (lf 139646433181780) (lf 136904298930377) (lf 136904298930377)) (node (lf 1711436586065690684) (lf 6789140490831622602772) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 15100813465) (lf 138546787287047) (lf 15100813465) (lf 15100813465)) (node (lf 14161584323) (lf 8412553062806469427246) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 1022420478901846028) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 990895283255083046) (lf 3260709) (lf 3260709)))) (node (node (node (lf 565253) (lf 3391851) (lf 565253) (lf 565253)) (node (lf 1062952877965000844) (lf 1135019264605519900) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8117504253868195217548) (lf 1135019264605519926) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735119) (lf 1130512369261789222) (lf 8523735119) (lf 8523735119))) (node (node (lf 783705509597364358) (lf 1089590) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 136351522422836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369477) (lf 9150593969139103825978) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712114357) (lf 84671790792716) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214797333) (lf 102263507337270) (lf 2214797333) (lf 2214797333)) (node (lf 9224218816401005428890) (lf 138552827412566) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16913244364) (lf 1008923970718351446) (lf 16913244364) (lf 16913244364)) (node (lf 3195139) (lf 6789122477532624715798) (lf 3195139) (lf 3195139))) (node (node (lf 10773132748219717271556) (lf 1026943869269082208) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1026930679425286276) (lf 1135002771931168814) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16711999657) (lf 124809334865934) (lf 16711999657) (lf 16711999657)) (node (lf 3424567) (lf 103366441533496) (lf 3424567) (lf 3424567)))) (node (node (node (lf 335889) (lf 3252619) (lf 335889) (lf 335889)) (node (lf 131403519221927) (lf 1026938369496236060) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858267791) (lf 1135024762163740726) (lf 114912858267791) (lf 114912858267791)) (node (lf 1657386792662171696) (lf 16845766704) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 9731956877) (lf 15435874311) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 112162668904506) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 9372026965513663807564) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114800375) (lf 6124994650483552600078) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269787) (lf 102263507550266) (lf 1269787) (lf 1269787)) (node (lf 2072765) (lf 136354743648356) (lf 2072765) (lf 2072765)) (node (lf 6510288929) (lf 1080987063388209242) (lf 6510288929) (lf 6510288929)) (node (lf 3162383) (lf 87971265249306) (lf 3162383) (lf 3162383))) (node (node (lf 1035920284480454790) (lf 1144046255204073479) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466157489772093574) (lf 9298239972726016966702) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 893003) (lf 1022408384944848918) (lf 893003) (lf 893003)) (node (lf 3195205) (lf 114361826410556) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646745) (lf 3383707) (lf 1646745) (lf 1646745)) (node (lf 1369155862660448272) (lf 1144039658134208540) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 62128917192721) (lf 1144040757645852726) (lf 62128917192721) (lf 62128917192721)) (node (lf 811091) (lf 12751495230) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 918829990421299246) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 123158993305676) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287348809) (lf 9298167932724164952142) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712114393) (lf 990906276760911886) (lf 16712114393) (lf 16712114393))) (node (node (lf 33537051025429) (lf 112159112200268) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819308705) (lf 8264952088618760306734) (lf 12819308705) (lf 12819308705)) (node (lf 811075) (lf 9371981940512506298464) (lf 811075) (lf 811075)) (node (lf 3293463) (lf 96767761055776) (lf 3293463) (lf 3293463))) (node (node (lf 1384613) (lf 16107044892) (lf 1384613) (lf 1384613)) (node (lf 14564335817) (lf 9371864822732938641460) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 1022408385213284378) (lf 1958059) (lf 1958059)) (node (lf 3342673) (lf 14765719640) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 90119) (lf 3490133) (lf 90119) (lf 90119)) (node (lf 3959808043) (lf 95663551791132) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 1008905279020630068) (lf 6107537483) (lf 6107537483)) (node (lf 1663147) (lf 124809334964250) (lf 1663147) (lf 1663147))) (node (node (lf 1812045835) (lf 8926167047) (lf 1812045835) (lf 1812045835)) (node (lf 11879702673) (lf 1144050653250650140) (lf 11879702673) (lf 11879702673)) (node (lf 132505178595533) (lf 1144050653250650166) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056437) (lf 124809335324742) (lf 2056437) (lf 2056437))) (node (node (lf 12013756563) (lf 963865986829303854) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289750265880) (lf 138552156323916) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526426865689) (lf 9372062995410194464846) (lf 66526426865689) (lf 66526426865689)) (node (lf 1024123) (lf 6789077440436839301140) (lf 1024123) (lf 1024123))) (node (node (lf 33537050976269) (lf 1080977169192976462) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416589985) (lf 963865983540707374) (lf 12416589985) (lf 12416589985)) (node (lf 1859747) (lf 9372026978707803340900) (lf 1859747) (lf 1859747)) (node (lf 3375389) (lf 114359947362336) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 12684976269) (lf 136347495350300) (lf 12684976269) (lf 12684976269)) (node (lf 114912724082829) (lf 9298239976024551850036) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484301) (lf 16845635616) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887797105876965343236) (lf 136348368306204) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12148170915) (lf 139649654702126) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906933904) (lf 8855401027962940342330) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121131109) (lf 990869992742436876) (lf 8121131109) (lf 8121131109))) (node (node (lf 10256777027746147745798) (lf 98961684070407) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124558541550665754) (lf 15435874388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117012018962432152) (lf 1080989262411497556) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1139548161054572732) (lf 7010609506107596963860) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2885984291) (lf 1008923973335646294) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021443) (lf 9371864819434403758126) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040911015) (lf 1022399588314824718) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 14765309990) (lf 3309863) (lf 3309863)))) (node (node (node (lf 122887) (lf 3375473) (lf 122887) (lf 122887)) (node (lf 34637904994347) (lf 1008919572671741980) (lf 34637904994347) (lf 34637904994347)) (node (lf 1695823) (lf 1117005965339246646) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 16845684774) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 13691314252) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 13825065014) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308436063486623764) (lf 9371972912422530613306) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023543) (lf 101164465455116) (lf 2023543) (lf 2023543))) (node (node (lf 5973155865) (lf 125353251864630) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860061) (lf 16107044954) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510272591) (lf 1135024762163773526) (lf 6510272591) (lf 6510272591)) (node (lf 3383707) (lf 6936804516513626652694) (lf 3383707) (lf 3383707))) (node (node (lf 125906229469349) (lf 1135032459349426276) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687948871) (lf 1144009971320176686) (lf 56630687948871) (lf 56630687948871)) (node (lf 16711983273) (lf 1022407285298987028) (lf 16711983273) (lf 16711983273)) (node (lf 3359035) (lf 118759604551736) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253511) (lf 3473785) (lf 1253511) (lf 1253511)) (node (lf 105015105904783) (lf 125351037190172) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071971074416656526) (lf 136347495645238) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16175177937) (lf 15235219512) (lf 16175177937) (lf 16175177937))) (node (node (lf 11879456909) (lf 16644104312) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930791) (lf 123157785346106) (lf 34638441930791) (lf 34638441930791)) (node (lf 118211661586583) (lf 1135020364117213262) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 87970459942926) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404368996933625331722) (lf 1026922976333217797) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 69823216672815) (lf 138553901154406) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709890961569) (lf 1080989262411497562) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326223) (lf 103364428267546) (lf 3326223) (lf 3326223))) (node (node (lf 3288670247) (lf 12080021532) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 1008905279020384308) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 1022420479572934678) (lf 811051) (lf 811051)) (node (lf 3211591) (lf 114361960628286) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286731) (lf 3277145) (lf 286731) (lf 286731)) (node (lf 1400995) (lf 918833285130780700) (lf 1400995) (lf 1400995)) (node (lf 13893214411) (lf 1135006070466052148) (lf 13893214411) (lf 13893214411)) (node (lf 8389533805) (lf 16845586458) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403029131) (lf 95666437472284) (lf 10403029131) (lf 10403029131)) (node (lf 1974449) (lf 102266258800686) (lf 1974449) (lf 1974449)) (node (lf 123709085573265) (lf 9298077849736501100602) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056439) (lf 124809335406672) (lf 2056439) (lf 2056439))) (node (node (lf 46732801187861) (lf 1080959577006932014) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 13825163342) (lf 16711622837) (lf 16711622837)) (node (lf 103972048137830297584074776) (lf 1135024762163740756) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072827) (lf 6936669407425293664276) (lf 2072827) (lf 2072827))) (node (node (lf 1318945) (lf 125353251864660) (lf 1318945) (lf 1318945)) (node (lf 104466222547104) (lf 1116988373153005614) (lf 104466222547104) (lf 104466222547104)) (node (lf 107598678076771388835266596) (lf 9372026979807314968678) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178785) (lf 103365099356196) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (node (lf 15906349233) (lf 1144016568389681180) (lf 15906349233) (lf 15906349233)) (node (lf 114912724033677) (lf 102260219002934) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 1022424878559035428) (lf 7584211047) (lf 7584211047))) (node (node (lf 918813498284261508) (lf 139646903238684) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 837768498751226002) (lf 113261777895476) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107603027) (lf 1008908577555562554) (lf 6107603027) (lf 6107603027)) (node (lf 8389566549) (lf 6936642381429482881036) (lf 8389566549) (lf 8389566549))) (node (node (lf 963853893275631750) (lf 1035926879268028468) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559963) (lf 17046683732) (lf 105016045559963) (lf 105016045559963)) (node (lf 6107521051) (lf 1144040757645852756) (lf 6107521051) (lf 6107521051)) (node (lf 14093884496544902529086) (lf 990899680093700116) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476967587) (lf 126452763508826) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 8486430111093989425198) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 1130494775464869902) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211569) (lf 107763951239216) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1171591) (lf 3482023) (lf 1171591) (lf 1171591)) (node (lf 34637904994319) (lf 123151745450012) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465167) (lf 136347495596086) (lf 5436465167) (lf 5436465167)) (node (lf 16040911023) (lf 1130512369932877872) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957263) (lf 14362001415) (lf 5435957263) (lf 5435957263)) (node (lf 134702591025317) (lf 15033172022) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587207) (lf 9372080998813587701818) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 990906276626694156) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563877015) (lf 138547391594550) (lf 14563877015) (lf 14563877015)) (node (lf 1548475) (lf 125359358771296) (lf 1548475) (lf 1548475)) (node (lf 8523571287) (lf 9298167937122211463254) (lf 8523571287) (lf 8523571287)) (node (lf 3260681) (lf 7969840199041750106134) (lf 3260681) (lf 3260681))) (node (node (lf 56628540153895) (lf 1117019160351539302) (lf 56628540153895) (lf 56628540153895)) (node (lf 118211393151171) (lf 9298167915131978907694) (lf 118211393151171) (lf 118211393151171)) (node (lf 1117024664420122792) (lf 1022420479438716948) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3506491) (lf 7674701321951836094524) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253509) (lf 3391869) (lf 1253509) (lf 1253509)) (node (lf 8781442908838841073806) (lf 1026943867054456860) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412365) (lf 1135030259721961526) (lf 53331750412365) (lf 53331750412365)) (node (lf 974965) (lf 1022431477239513148) (lf 974965) (lf 974965))) (node (node (lf 14027202705) (lf 17046741118) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 136351925076026) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068054) (lf 9298122896727891165262) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1693419988264583224) (lf 101164599672846) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12483518602) (lf 1080966174076698682) (lf 12483518602) (lf 12483518602)) (node (lf 17114325167) (lf 139654083887216) (lf 17114325167) (lf 17114325167)) (node (lf 1013430876934635680) (lf 1135039055815114842) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3277077) (lf 114359544709146) (lf 3277077) (lf 3277077))) (node (node (lf 3825606697) (lf 13825064988) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 8264979113515059462196) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 1022435872735952918) (lf 1941731) (lf 1941731)) (node (lf 3457357) (lf 14765555780) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 1080962874132037660) (lf 12550791339) (lf 12550791339)) (node (lf 13893197963) (lf 1026919677798596660) (lf 13893197963) (lf 13893197963)) (node (lf 8389501005) (lf 1022420480244023328) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476787339) (lf 102258473926661) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 117659421818926) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 9371873833230728282170) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056403) (lf 14496325720) (lf 2056403) (lf 2056403))) (node (node (lf 99516071190675) (lf 1144009971790233646) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622809) (lf 131955220676686) (lf 16711622809) (lf 16711622809)) (node (lf 123709622509721) (lf 131948912263252) (lf 123709622509721) (lf 123709622509721)) (node (lf 1711436586065756268) (lf 6789122476433113088020) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1297089471455658000) (lf 136348368306260) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 4765294659) (lf 837765193840148526) (lf 4765294659) (lf 4765294659)) (node (lf 15369543845) (lf 1022398488668962828) (lf 15369543845) (lf 15369543845)) (node (lf 3326241) (lf 6936804525309719674918) (lf 3326241) (lf 3326241)))) (node (node (node (lf 106501) (lf 3424615) (lf 106501) (lf 106501)) (node (lf 846773498378748044) (lf 1008918473160097820) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 121509793800333) (lf 1116994970222805046) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 1022420480646676518) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961593105863934074886) (lf 12080685108) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 33538930286613) (lf 123157382692916) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134467) (lf 1135009369000984634) (lf 14430134467) (lf 14430134467)) (node (lf 7852433461) (lf 5903651734897633214476) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214797335) (lf 1135006071070359604) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029098) (lf 126458199326806) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15034196172) (lf 1135043453861691476) (lf 15034196172) (lf 15034196172)) (node (lf 140204511707326) (lf 114359142055956) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 8338730055520019054755) (lf 138547525812314) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 1026916379263664174) (lf 125907840344261) (lf 125907840344261)) (node (lf 16712081639) (lf 1130512367651176462) (lf 16712081639) (lf 16712081639)) (node (lf 3391797) (lf 118759067680816) (lf 3391797) (lf 3391797)))) (node (node (node (lf 204807) (lf 3473779) (lf 204807) (lf 204807)) (node (lf 105015240155307) (lf 138546787287068) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858300615) (lf 1035945568885194806) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372026984762097385646) (lf 11811971120) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3288604689) (lf 15033475168) (lf 3288604689) (lf 3288604689)) (node (lf 6936804533563976614036) (lf 16643981366) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839151127) (lf 9298167931624653324364) (lf 5839151127) (lf 5839151127)) (node (lf 7986798679) (lf 5682263785514463297550) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458905) (lf 139647037456438) (lf 12416458905) (lf 12416458905)) (node (lf 16980091067) (lf 138553498501216) (lf 16980091067) (lf 16980091067)) (node (lf 1576329145255379022) (lf 9298276023513268551766) (lf 1576329145255379022) (lf 1576329145255379022)) (node (lf 3244301) (lf 114359276273686) (lf 3244301) (lf 3244301))) (node (node (lf 127005338427555) (lf 1144040758250029158) (lf 127005338427555) (lf 127005338427555)) (node (lf 7896134315035445444742) (lf 9371972905825460846638) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664285675688) (lf 16845537300) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3309887) (lf 107764756545596) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1384593) (lf 3506557) (lf 1384593) (lf 1384593)) (node (lf 62125695688745) (lf 1144037459110920220) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750395977) (lf 1144039658134208566) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 16845865020) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 95666437537838) (lf 1812127763) (lf 1812127763)) (node (lf 31339772813353) (lf 13690896460) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 1144027563506221134) (lf 1777753) (lf 1777753)) (node (lf 1693419988130136120) (lf 107761669537806) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 18143888236557) (lf 1144016568389681157) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819341489) (lf 810743594062610478) (lf 12819341489) (lf 12819341489)) (node (lf 1013430876934635680) (lf 9298185957018279116896) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211543) (lf 6789140497428692369440) (lf 3211543) (lf 3211543))) (node (node (lf 1384615) (lf 15033171996) (lf 1384615) (lf 1384615)) (node (lf 14027399365) (lf 8265060178308352278580) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 16845553686) (lf 1958115) (lf 1958115)) (node (lf 3244369) (lf 14765572166) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3162463) (lf 1138823) (lf 1138823)) (node (lf 11879669925) (lf 6040240156) (lf 11879669925) (lf 11879669925)) (node (lf 12249124497688531386436) (lf 9298167918430513791028) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1974509) (lf 1022435873407041568) (lf 1974509) (lf 1974509))) (node (node (lf 1155085) (lf 9060384796) (lf 1155085) (lf 1155085)) (node (lf 3691405347) (lf 126455514972206) (lf 3691405347) (lf 3691405347)) (node (lf 8855446076609906966728) (lf 1080966172667183162) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1728691) (lf 1859804) (lf 1728691) (lf 1728691))) (node (node (lf 98966046916740) (lf 837768490630152197) (lf 98966046916740) (lf 98966046916740)) (node (lf 33539064487963) (lf 14362001492) (lf 33539064487963) (lf 33539064487963)) (node (lf 136904298930329) (lf 1026943867054456916) (lf 136904298930329) (lf 136904298930329)) (node (lf 14020088513050675347516) (lf 91269397528596) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15100813457) (lf 138547525812308) (lf 15100813457) (lf 15100813457)) (node (lf 13624729795) (lf 8855274920576303972398) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219142) (lf 1022431474018287628) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3309861) (lf 103365233573926) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155205) (lf 3457387) (lf 1155205) (lf 1155205)) (node (lf 1062952877562298508) (lf 1144026463994478620) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8707800064226900869260) (lf 1144026463994478646) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735087) (lf 1022431475763118118) (lf 8523735087) (lf 8523735087))) (node (node (lf 927820697673220230) (lf 442375) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93091568007182266614972436) (lf 138550545711156) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48933972369429) (lf 9298167921729048674362) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980549861) (lf 6493974566855176880140) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410069) (lf 112159112134710) (lf 3825410069) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 139652339056726) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553499295948) (lf 1026938369496268886) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260675) (lf 87970996813846) (lf 3260675) (lf 3260675))) (node (node (lf 10773348927599102173188) (lf 1026943869403299936) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1026932878448541828) (lf 1144009971320127534) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712081637) (lf 15234875406) (lf 16712081637) (lf 16712081637)) (node (lf 3473719) (lf 104465953177656) (lf 3473719) (lf 3473719)))) (node (node (node (lf 598033) (lf 3375481) (lf 598033) (lf 598033)) (node (lf 105015240155279) (lf 1035945568885194780) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405666967695) (lf 1144031961552699446) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510795824) (lf 1022420481854636088) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715087) (lf 15436144742) (lf 10805715087) (lf 10805715087)) (node (lf 9002857884217955877012) (lf 113262180548666) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 9298276018015710412876) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 82472901722126) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738724379) (lf 963872580610506759) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 138553766936676) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 1117015860944044122) (lf 6510223393) (lf 6510223393)) (node (lf 3211535) (lf 6789140494130157486106) (lf 3211535) (lf 3211535))) (node (node (lf 1035923583082487942) (lf 1144046255808168048) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466157489704943750) (lf 9372026949020989390894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892971) (lf 1130494776001740822) (lf 892971) (lf 892971)) (node (lf 3227973) (lf 118759872987196) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646761) (lf 3408255) (lf 1646761) (lf 1646761)) (node (lf 1450159) (lf 1135033558256893980) (lf 1450159) (lf 1450159)) (node (lf 101553310987325458780586000) (lf 1117024657037197366) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 15235268670) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 927837189676056622) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119913) (lf 125358016593996) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769431) (lf 9371954909019137376334) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114361) (lf 114358739402766) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537051025421) (lf 1008918475777507404) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819243169) (lf 9297969756748374245422) (lf 12819243169) (lf 12819243169)) (node (lf 811043) (lf 9298240000213807661152) (lf 811043) (lf 811043)) (node (lf 3326231) (lf 101165807632416) (lf 3326231) (lf 3326231))) (node (node (lf 12416589993) (lf 16643981340) (lf 12416589993) (lf 12416589993)) (node (lf 1712329) (lf 927840485325258804) (lf 1712329) (lf 1712329)) (node (lf 1859787) (lf 1022413882771505178) (lf 1859787) (lf 1859787)) (lf 3375445))))) (node (node (node (node (node (lf 155655) (lf 3178841) (lf 155655) (lf 155655)) (node (lf 3959775267) (lf 1026916379263352860) (lf 3959775267) (lf 3959775267)) (node (lf 6107553867) (lf 1026919677798547508) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023323630321834) (lf 138003474497562) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812062219) (lf 138547391594503) (lf 1812062219) (lf 1812062219)) (node (lf 16174686383) (lf 1144052852273938460) (lf 16174686383) (lf 16174686383)) (node (lf 114912858316945) (lf 1144052852273938486) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007267) (lf 15235334214) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 95666437832750) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289616048152) (lf 139651667968076) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769417) (lf 9372081009808703979598) (lf 66526963769417) (lf 66526963769417)) (node (lf 1040507) (lf 82473304375316) (lf 1040507) (lf 1040507))) (node (node (lf 10478020867438799962132) (lf 1117005966212005966) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 855787295642878112) (lf 95663551856686) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1876069) (lf 9372063007504822370404) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 118757993938976) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3375461) (lf 1335435) (lf 1335435)) (node (lf 11879620749) (lf 139646432886812) (lf 11879620749) (lf 11879620749)) (node (lf 121509793849485) (lf 9372026952319524274228) (lf 121509793849485) (lf 121509793849485)) (node (lf 2072813) (lf 1022408385884373028) (lf 2072813) (lf 2072813))) (node (node (lf 9887797112474236461060) (lf 138546786828293) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12148170899) (lf 12080037940) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609772716176) (lf 9150548933142830039098) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121131093) (lf 78074720927756) (lf 8121131093) (lf 8121131093))) (node (node (lf 84023517546404981246148614) (lf 98962086723589) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550600218) (lf 16107044948) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150593986187843141784) (lf 1135032458745249876) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1139548160517701820) (lf 990895282047123476) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3422855203) (lf 1080981567239487574) (lf 3422855203) (lf 3422855203)) (node (lf 46734412161093) (lf 927837186387722286) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781959) (lf 1130485979371716622) (lf 16577781959) (lf 16577781959)) (node (lf 3408175) (lf 101166881374256) (lf 3408175) (lf 3408175)))) (node (node (node (lf 188423) (lf 3408241) (lf 188423) (lf 188423)) (node (lf 26941189349391) (lf 1144027563506122780) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523139655) (lf 1144027563506122806) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194287) (lf 1022420481317765168) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973581) (lf 13825531982) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447589) (lf 688182) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308434414017740820) (lf 9298239979323086733370) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523817079) (lf 103363488743436) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893333) (lf 126452763508790) (lf 10268893333) (lf 10268893333)) (node (lf 68723570810909) (lf 16643981402) (lf 68723570810909) (lf 68723570810909)) (node (lf 8523620439) (lf 1144031961552732246) (lf 8523620439) (lf 8523620439)) (node (lf 3178761) (lf 101165136543766) (lf 3178761) (lf 3178761))) (node (node (lf 15369412773) (lf 1144039658604183652) (lf 15369412773) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 8412724199592309817390) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081609) (lf 1022408384810631188) (lf 16712081609) (lf 16712081609)) (node (lf 3391803) (lf 14765457464) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384583) (lf 3187075) (lf 1384583) (lf 1384583)) (node (lf 105015105872015) (lf 126450683035676) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071971074416623758) (lf 139646433181750) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507057660081) (lf 16845832248) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940557) (lf 16912523388) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930775) (lf 125356808634426) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116066455) (lf 1144027563506171982) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 90169483231246) (lf 2039929) (lf 2039929))) (node (node (lf 102264984453258) (lf 1026922978548154426) (lf 102264984453258) (lf 102264984453258)) (node (lf 1432179320012849198) (lf 139653412798566) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 123709890896033) (lf 1144039658134208602) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178773) (lf 104463939911706) (lf 3178773) (lf 3178773))) (node (node (lf 3825541159) (lf 442396) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 1080962874132054068) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 1022425977131155478) (lf 614443) (lf 614443)) (node (lf 3227975) (lf 118760007204926) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548875) (lf 3342681) (lf 548875) (lf 548875)) (node (lf 1532075) (lf 98961684070428) (lf 1532075) (lf 1532075)) (node (lf 13758980291) (lf 1144013269855010868) (lf 13758980291) (lf 13758980291)) (node (lf 7584194637) (lf 1022408385615937568) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476770955) (lf 98959536390149) (lf 11476770955) (lf 11476770955)) (node (lf 16174686353) (lf 112161863598126) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595473) (lf 9371864826031473524794) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023651) (lf 15235416144) (lf 2023651) (lf 2023651))) (node (node (lf 83417800140907063963435012) (lf 1116988374025961518) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136901614280873) (lf 123159127523406) (lf 136901614280873) (lf 136901614280873)) (node (lf 103972048137830297449857048) (lf 1144031961552699476) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2089211) (lf 7674539170375017906196) (lf 2089211) (lf 2089211))) (node (node (lf 1297054836503805968) (lf 126452763508820) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 104465954111648) (lf 1135002771930923054) (lf 104465954111648) (lf 104465954111648)) (node (lf 15906676933) (lf 9372063008604333998182) (lf 15906676933) (lf 15906676933)) (node (lf 3211553) (lf 104464611000356) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3506533) (lf 1597603) (lf 1597603)) (node (lf 15906250893) (lf 112155823800348) (lf 15906250893) (lf 15906250893)) (node (lf 130306960662733) (lf 963872580610506806) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523751535) (lf 1022425978070679588) (lf 8523751535) (lf 8523751535))) (node (node (lf 43433863553039) (lf 139647037456412) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 12080283700) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 1026922976333479994) (lf 6107619411) (lf 6107619411)) (node (lf 8389566517) (lf 7231790286609372577804) (lf 8389566517) (lf 8389566517))) (node (node (lf 117657945956486) (lf 1080962875541815348) (lf 117657945956486) (lf 117657945956486)) (node (lf 103916399648923) (lf 14362034262) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388194831515674) (lf 1117024657037197396) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 140204511772910) (lf 107762072190996) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 12013838499) (lf 131950321729626) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115941660810297348) (lf 9150512897748741242926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175128805) (lf 1022413881966198798) (lf 16175128805) (lf 16175128805)) (node (lf 3260721) (lf 108863462883376) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 34637770711055) (lf 125351037141020) (lf 34637770711055) (lf 34637770711055)) (node (lf 5302214727) (lf 139646433132598) (lf 5302214727) (lf 5302214727)) (node (lf 17114718415) (lf 1022431476434206768) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731789) (lf 14362402902) (lf 2214731789) (lf 2214731789)) (node (lf 134702591025301) (lf 15301640246) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401671) (lf 1135019264605585484) (lf 5973401671) (lf 5973401671)) (node (lf 8523800679) (lf 114358605185036) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780629) (lf 139646432886789) (lf 10805780629) (lf 10805780629)) (node (lf 16980091067) (lf 126458870415456) (lf 16980091067) (lf 16980091067)) (node (lf 8523571279) (lf 9371954913417183887446) (lf 8523571279) (lf 8523571279)) (node (lf 3293449) (lf 103364159832086) (lf 3293449) (lf 3293449))) (node (node (lf 56628540137507) (lf 1117019160485757030) (lf 56628540137507) (lf 56628540137507)) (node (lf 127007486173379) (lf 9371954891426951331886) (lf 127007486173379) (lf 127007486173379)) (node (lf 1080990369708572840) (lf 1022431474555158548) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3522875) (lf 7969849227131725791292) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384581) (lf 3416479) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651726) (lf 1080987063388209180) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434573) (lf 1144037459110920246) (lf 62127843434573) (lf 62127843434573)) (node (lf 958563) (lf 1022435875286089788) (lf 958563) (lf 958563))) (node (node (lf 1204243) (lf 17046683655) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 138550948364346) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 9371909873022863589454) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466033208) (lf 990895281644470286) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102264984453258) (lf 1116994971095728186) (lf 102264984453258) (lf 102264984453258)) (node (lf 140200551866543) (lf 138555109113976) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709823844512) (lf 1144046255204073562) (lf 123709823844512) (lf 123709823844512)) (node (lf 3293461) (lf 118757591285786) (lf 3293461) (lf 3293461))) (node (node (lf 11342766245) (lf 688156) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 8855274923874838855732) (lf 14027399367) (lf 14027399367)) (node (lf 2056429) (lf 124809334931478) (lf 2056429) (lf 2056429)) (node (lf 3490125) (lf 990906280519008326) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 1135006070465789980) (lf 11745452171) (lf 11745452171)) (node (lf 927853687049044106) (lf 1080962874132348980) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177957) (lf 1022424878290599968) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624270987) (lf 112159246352412) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 11677679662) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579089) (lf 963872580610719802) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056371) (lf 15235481688) (lf 2056371) (lf 2056371))) (node (node (lf 810731505810817156) (lf 1144009971924451374) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1116994424494424216) (lf 136353267253326) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762043081) (lf 136347495645268) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020088513050675347516) (lf 6936696429023057936404) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1297089471455625232) (lf 138546787287045) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13356277955) (lf 837765194242801710) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 1022401787203895308) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178789) (lf 101166210285606) (lf 3178789) (lf 3178789)))) (node (node (node (lf 172037) (lf 3457383) (lf 172037) (lf 172037)) (node (lf 1062952877965000868) (lf 1026932871938015260) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 130306960629901) (lf 1144016568389681206) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927759) (lf 1022421580158320678) (lf 7449927759) (lf 7449927759))) (node (node (lf 113811198713999) (lf 12080701492) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339638464533) (lf 126455917625396) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 8412724206189379584058) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 6936669403027247153164) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825410071) (lf 1144013270325116980) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029082) (lf 131955757547606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16913268957) (lf 1144050653250650196) (lf 16913268957) (lf 16913268957)) (node (lf 1148555360443678910) (lf 14765162516) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1351717) (lf 139646903238746) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 1080959575597416494) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175128745) (lf 1022431474152505358) (lf 16175128745) (lf 16175128745)) (node (lf 3424565) (lf 14765391920) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598023) (lf 3506547) (lf 598023) (lf 598023)) (node (lf 97318524510351) (lf 139646433132572) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300559) (lf 1080981565829988406) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 15235153968) (lf 1974385) (lf 1974385))) (node (node (lf 5436088337) (lf 15033491552) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424759972) (lf 16912449590) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839052823) (lf 9371972922318135263308) (lf 5839052823) (lf 5839052823)) (node (lf 7986798647) (lf 990873291411587086) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563942553) (lf 918836587491065914) (lf 14563942553) (lf 14563942553)) (node (lf 1548469) (lf 139653010145376) (lf 1548469) (lf 1548469)) (node (lf 1843297) (lf 9372062999808240975958) (lf 1843297) (lf 1843297)) (node (lf 3260685) (lf 14765178902) (lf 3260685) (lf 3260685))) (node (node (lf 783718705347707014) (lf 1135039056419192944) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486430125394151096454) (lf 9298194936729743179822) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 1022401787874983958) (lf 909421) (lf 909421)) (node (lf 3350935) (lf 7969885255928744820796) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646737) (lf 3539325) (lf 1646737) (lf 1646737)) (node (lf 62125695688721) (lf 1080989262411497500) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192781) (lf 1117019159478976566) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 1022431477373730878) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 95666571755566) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 117661435084876) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348821) (lf 8412724217184495861838) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130777) (lf 990900779202691086) (lf 16712130777) (lf 16712130777))) (node (node (lf 33537319477275) (lf 1144016568860000314) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819341473) (lf 6862999539014284247086) (lf 12819341473) (lf 12819341473)) (node (lf 827491) (lf 9371972933313251541088) (lf 827491) (lf 827491)) (node (lf 3227927) (lf 90170691190816) (lf 3227927) (lf 3227927))) (node (node (lf 11879653541) (lf 15301640220) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 8412634130898297126964) (lf 14564270277) (lf 14564270277)) (node (lf 2056431) (lf 1022405086678351898) (lf 2056431) (lf 2056431)) (node (lf 3260753) (lf 118761215164496) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 12685025451) (lf 123151745204252) (lf 12685025451) (lf 12685025451)) (node (lf 12249124496039062568972) (lf 9371954894725486215220) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484325) (lf 124809335013408) (lf 16980484325) (lf 16980484325))) (node (node (lf 42333143965709) (lf 117656804573212) (lf 42333143965709) (lf 42333143965709)) (node (lf 3959840803) (lf 131953073193006) (lf 3959840803) (lf 3959840803)) (node (lf 8265082710607389065360) (lf 1116994970223018042) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9224480056518695862450) (lf 2056412) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 98966248267908) (lf 837768495663366196) (lf 98966248267908) (lf 98966248267908)) (node (lf 33539064422427) (lf 737364) (lf 33539064422427) (lf 33539064422427)) (node (lf 1117015867454570696) (lf 1117015860944044116) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1711436585663037500) (lf 990888684977258516) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 123156108083344) (lf 139646903238740) (lf 123156108083344) (lf 123156108083344)) (node (lf 14161600707) (lf 9297996778346138517550) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 124809334849548) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162407) (lf 104464745218086) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1220741) (lf 3506539) (lf 1220741) (lf 1220741)) (node (lf 1062952877964951692) (lf 113255335444508) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 8707854109071898132620) (lf 963883575726948406) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449731119) (lf 1022435873809694758) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 1105974) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025196665124454420) (lf 139650057355316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972254741) (lf 9371954898024021098554) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549813) (lf 6936696424625011425292) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972893717) (lf 113258623778870) (lf 5972893717) (lf 5972893717)) (node (lf 1548349) (lf 15033172058) (lf 1548349) (lf 1548349)) (node (lf 6510305367) (lf 1035945568885227606) (lf 6510305367) (lf 6510305367)) (node (lf 3416479) (lf 6936723451720333836310) (lf 3416479) (lf 3416479))) (node (node (lf 12148056227) (lf 1144037459715145824) (lf 12148056227) (lf 12148056227)) (node (lf 1026932878649892996) (lf 9298122879135705120814) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16175112393) (lf 16845488142) (lf 16175112393) (lf 16175112393)) (node (lf 3227961) (lf 107764488110136) (lf 3227961) (lf 3227961)))) (node (node (node (lf 598057) (lf 3408249) (lf 598057) (lf 598057)) (node (lf 131403519221903) (lf 1080981565829988380) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416656582) (lf 123151745499190) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13577312605488510795824) (lf 1130512370469748792) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456911) (lf 16107217008) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424645268) (lf 12482936890) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 9372062994310682837068) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 990876589946519566) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738707987) (lf 102263507599418) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576148527) (lf 139653278580836) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287299617) (lf 1135030259721961562) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244303) (lf 90170288537626) (lf 3244303) (lf 3244303))) (node (node (lf 1035923583015338118) (lf 1135043454465704056) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 9372062977818008420398) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 1022413882503069718) (lf 909411) (lf 909411)) (node (lf 3260741) (lf 14765490236) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7379454317793767374980) (lf 3441023) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702673) (lf 1144040757645852700) (lf 11879702673) (lf 11879702673)) (node (lf 101553901350691461298454544) (lf 1135039055815114806) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 679987) (lf 15235317828) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 927837189810274350) (lf 10403111059) (lf 10403111059)) (node (lf 11511025036863824265240) (lf 126457528238156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287332425) (lf 9371972923417646891086) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905641107641) (lf 118756785979406) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 18143888187405) (lf 1117004866700378188) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685090993) (lf 9371756733043346669614) (lf 12685090993) (lf 12685090993)) (node (lf 1876195) (lf 9372063005305799114848) (lf 1876195) (lf 1876195)) (node (lf 3162395) (lf 103364830920736) (lf 3162395) (lf 3162395))) (node (node (lf 1450153) (lf 16912449564) (lf 1450153) (lf 1450153)) (node (lf 1777865) (lf 9371873829932193398836) (lf 1777865) (lf 1777865)) (node (lf 1859755) (lf 1022418280818081818) (lf 1859755) (lf 1859755)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p30221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143e25f850e9d13136c34f4e678e1608141af832293a3274472fc03d00820a04105823893a3244c01f804113a224d4726c30d06ae0b524e8c5b513a218e42de89c50aee00f4020828d047208fc101820f067e25cc3858299129a1b5c0e8835f0b3e43541914e458bf619aa71dc7ab0f9537d681286809bbb043445447318c861cc2346c68d007a01043018ddd0cd208e2416c84d105937762fb8ddc9bd31e4c0cb4de18c6a16723a5c85b0e9601823cac7fb03221f5c3ca468d8bee1a346eec28d0cd51e660308799037536d6415886310e136b60a5807e91ef434447b8702920b201c3b9c8670ee523fe28e807e91ef0554867485190de2144340468d8b8e23fc346868511ee1c0c33489052055369e0c88d459a8a1dda482ce991cb61a5434686030bee013c026805100a637d46df8e4504da3a24277824b09a62412287c50f022233a6404876990d21da2287c3e90a1d06663c8819891ef23dc47fc49b092e43223b1c7b1103e1d8a47bc7010cd2172430185f719d21474245851321ba4114027804d00a209b46d688f71bc2369c6f4824b08a623fa47bc04d11ee37746da48f79b5a23dc6eec4d71bb923de02885f70c0601341368e4d11ee397a6eec70f130626ac4d1c54f134536b6028804d009e36b46ee8e3b09ae114c4c14ce9a192121467485f7009a180c028826d009e399c72d8df51b7e391447bc2e9049623da6a7c0f1024933a603f85190e1e33a469dcd3b0a7e15042a18cee9a7734ec67e854b1a9d34ee2a6854f19d533a63878ce91ac233c667885511a7533a63878ce91a8e151467a4ce98a8e152467450df829a04aa82ec18f0ea741743a950dd8a3a436e24d807e8f77218c3dd50d98d66214e43188530d011ed643787b49017216c40550d78f1a1d6e433875a9a8b216c3c84ceda1ae33b46a250d78a9a154467950d5a16e1f2a869c8690ea543460ab90cf81d201fa866c0eb00fd432e1468390a19314cc74f49bd8ffa13124ddc9bb137a01fa3ccc7990e91431e287874d80c21d3440650c59016216c3fa49c9938e272403f50c381c201fa0b6c15900fd05ae0b6802502d533b62a78cec85230a4c148807ea1830a04323826e8f9f1f3c3ec881aa17f1c3c37086490e6140be385815d205d42f63ec87cea17709f413550b984fa09ba3dec7bd216f213441b506f8e160d84837487990f21f14396c7070e5a19e419150b5a03a21aa859c3c51d0d41ce2bc9072a1630f142ce47238c321c8a857c48508c542b62068438a1570fe403f477f90ce1dfa854c74d00c11efe3c8885b0f7d1f0e40f87c2a14f16ac2e850a58c8e19aa41ec83d0bd1428e321872e98171b8c397486d8d5a302a39fc73f10d94286388821506d20ce21b7c711042a0dbc328909f866a1a4c39b481190f6204284ec07700f6067a411c6430e691d0e3a188228a470bcc13983868a3f147c03d8522a1371c441b58734a1331c44371836b0e65425e388836b0e6d13c61b2909089d713c434884eaa12b18f438386d306ca1cb2849c415082600c2848c7070e2a1d04847c7070d9e18d439645a18af2168241cc5810c960f4c37285ac8e3f1ab438f41d98b0216140ec47458e8a20e42f4508d8e3a17a4435887b107120663a18818902721bc40944118822103c018508b805a05a2844c3550c4e08da843c83510fd42162c1858500611fb642687eca10714c43128726a103196c83fc86d10de211a83ec5cd1089414e3149052a0f718bc83cc7070e591f1e10a826e8f4f15fc31190528e8341a443c44518af21f1c3e5873f0e821e9c419883d04a6168422885e88f531ea441ac863106941de1028250907720ec2f4507586b640b2839c3c50b4141c62f48817109a20f2837c29b064541b6102829b065541ae408906990f621aa3d5c84d0f55419e0eb864d03b5419602881d70c9a40e2831c30500c21f043a6c8430e9916961cb83d684b701442d2825b03b10b7e02081ef0356072216ac2d50d160b7a830c13b01e6043c0c9905f8ed24176434878e81fb033c0c740fb81fa03ec34f505b85460cd282cc6930d3a13a282bc03f02a201fa823c5ab07e6411a82ac2d905aa1aec36081fb0ba1414e388820f0c0d4146325904f881a181a823c051208d413602881f300fd045e07c8116a09707b417f504981f2054408b47ad8f5a09e2823c1db005e0f62822c05307e601fa821c3791ef5410607c82cb022d40fe056903d8c5208da81dc37b070a3eaa3d6c7ad0f3321a43cc503983de01440d581da800b01440f881dc8003003c002800100c20f1c3a387e390ce1f8a81bc70f0db640c281ac49100fd40ce3a2886b0e3940c6328836d0e6140be194867f0a5d40b6386861f0d7a1c8a815c313062a01fa814c3fd00fd409e813871d10d61d143e2884f0646179434050278bb217743408323204b214c43187c8a04703dc08e502180e6148241fc7ef0bd21d0c41f501f8ca611a280ec87b0f89128e383829b0da60cac805872c893b127403b84a2a0371c44107834d06714066313835b0475405e2569015821a1312809c6250a69404615182dca01f1ddc42d875ea01b0c3416c47258e1a1c92805c87d201321bc3e3500785320c8a802c70d0e45400e1fc85d2a00308dc1bc82d68fe31d6c43387f0907721bc41d4fff8d46185438b4ffd85360ca22e6c87b10f1172e2e5807d0b99) (ReplayFast.packedGroup 6 0x442a13fc27f2205353e2bf90c890f71014817486f82e64182434c03d207d219e36a90b090c71c3c84f44a386c2128a430c69121e5216e0c08eb690b31c2c8034857808e353a42ac5791bc1213e30e90f6909b1874874484b86be41b2421c151208120c61bd9042864f1c2c19345898aee1622087c037021d16762bc859c837700e40dd43ad80760eb21d7c03b075d029601a80a4814300d405040a3806a028a053c035014d049e0238126824b011c0924123808e048a089c037022502c602280b08167011405940b5808a02d20e9c04903a50ec601d83b0837b00e40de4111806e0442414c70b1ff90f2602583c8878f012c1e343cb80960f2a3ffc86f0ffd209643788288e9f21ec3a747f790f620c200ac84300291f7e42187de8f47210c3d1479b90861e6a3abc8430ead1ebe42187ae8ec3210c3b047e990861fda3f3c8430fd11f7642d87dc8f43216c3d0477790b61dda3b5c85b0ed51f6642d87e68f731f643dc478b8fb21e2a402c82510091fbe41287ee8f1320943c4483d909a20f2415c84d1095208643188608f6f218c3db480190c6200240fc86310551f5e3eb88208fc31f5c3f0480f8fae203a3fdc7d70ff51fae3eb87ea8fab207c3ea47b1903e1ec23d2c81f0f491e7640f879c8e7721a439d47db90d21f6a3c0c8690f011ce64338738903b219c40e479f90ce1e7a340c8590d01210642b86808ea32154340474f909e1a022f4c8410bd101863a880608e931d3c03047478e92018239ec74700c1005639e80148e771cec00a51118756184c358841f013a08f40db858ca21f18b42cfc5790b3d0c8e385832286571c2c19543258e160c92194c70b06511c5638287148e371c1438d4fff8e0a3ffa297c7090a5d162e2bb858a8b1b15dc2c6445580a61152147c61d051d437e02790de8e631c3c3985025890a40924dbc61b136d1a36386868ca183082c86048238e1e208a391c70d0e45428e38790a298171c3c605425b83e2096a832c1ef20c9419e02890668b4b014c2d25089841e4222841c70d2105416e388905aa09300fc824504783ea411a08bc03f022d40c6387903083af01440eb41db80a2076a0efc05103bd0f6602983d887bb014c1ee43d780a60f5a1eac05307a90f6e02983da8e671c3c39947358e1e1cd2397c70f0e5d1cde387873683bb01440ee433d8e220cf2056c03d015906d62c281b48743160c1d0411d807e047208cc03f023102fe02680be8187013406145ad8b0216b2811c03f204504b6027812c825f013c09740c1809a030205dc04d017502f602680bc823700fc08d412b809e04aa08fc03f023d072602081c88773010c1dc43b780860eda1dec04307790eee02183ba877f010c1df43358e220cd219bc711066d0ce6388833886771c4419d45998afe1662394c70d0e511c9e38687268e431c343905101809a440287dc70521f5274602089d09cbf187472f41d980a20762886c36b02d51ce639c8014a21702ec04a80970c0d44262ff821b04321a7c883c4b5096e00c2882cf7f1fb6157c7ee450f827e00ec287510181c2115c880510384160384073826d207208e222ac455073a0f5a880c097017943fe026805104d943ee384870b196943d65aa854316910e7e1cf90f180a613aa864c5850bfe072411c428f851e25a2779cef304963e7a679ccf3219143be7b081751d85439e36f84ed0d121c0a1cfc6df09d613b41cf83d699e715242a18cf2a19333ec2a78d5e91ff146c47f4eb982e605fc75c5033829a052c38150258c8a10342324e998a3213aa4e8c067004207224e3c01d003e05a24dbc645090a19aa4b4c645091e19aa41bce5f106d1f163828e988e3b1c14456871d10d621ec3e28329125b05744db4837807e0104726883692570d8c1af8950921715e431c86d721f520de34689d121de16f487c892d21ce20dc479892b123e24dc30886ab040a242241bc68d125a274487c883692130d8c87a4837a1ce43bc38285bd121624244b389c706c618f42da900713821f2c2bc86cf109a20dc2cf81d11289242e35790e721de00f40208611204a16d44b488f9122a242c146823906c218d41018f5892d343bc4b4835f06ca25da4b4c5b521de00f40208968a04b23d487390ef204a24ec1b18950a04b184435790e721de00f402090c90c7a0a3411c82031eb243bc49d492d93a243bc87c87050b7a0d7487885b5204a23cc495891f125a15dc102829b20660c8a812c9d121f243c42da835d21de1c142de90251212259c4e0900721fb15e4819c1d10dae18e43e5884d106e167a812c2970d5e0d748778705007a0104308903311f20a3411c8203204925a6864828d0472080c31e86110d5e3d644b450fb83a2167a4b4d09112d140ce87786110d5e0d743829033118143e601e8041067e43de146823ea1eb18f47acc7051eb143c687790f0a1e71a2426e8702a1e3246c1ae87050b7a1abc49d894511ea401c3088e98a19316f486489c6a1df010401e90e8a1db1aac875c6110e2f1c1438b50e9851a083c11c50e78db61cc2872cf8d1e520adc7dd50e38c8a122c23347198e0a1c62803c205200d087e10f8606a1c309cc12850dd9e32433e76081791eb541a6322848b0cd53d6638b8879a0d221e275fceb71d7e05e47ac4eb782e605fc75b50c98c221abc3828977122a40ce1028299204b0c8c74cd0330f89)) (q (ReplayFast.packedGroup 6 0x4b9e1a2871aa5cb20ac32d52e38c1a1c52970c6af06861c5a96fc60d0d5e1c5296ecb9517070d845c151098e22442296dc6ad0e294b662e4883700fd4b5e24e84a701c211a296ac4a50b6a0f6a969c10102064912968c0eb0ad2067a922c6fb0dee1a7a094c02b004a04a492252cf81f64aea966c2b703754b2e08181010d3d4b2604580db015a49a405d92a1881a194c95052c78fd61d92962c02b234949fe0a6927ea58712fc960c0f10225110e2f585f9087910ee22185f108754afe21b84270c0d1e5606b879508f94af6154821906754aee0a78118a573052c0f98316a09f0eec1db8621209d4ade3cf81d3048202ea2c7c03501a61cf2215c58f08560ee295ac5f30c0a10fa959c15501ba42aa958d0d301494abe079817302214a7e38083ff0ba21664380929f255b185c2e852ab8ac619aa3f0c6c10b31119e3f5877c88c311842334759875a1f843ac52a98862129a953c0e709490046091801103a54a961f983daa54717ac2fc843ea54318a48f6529f8e02174a94ec0ff21bd4a6e91d81190a521aec07d525f8c1a497a94cc55d1f654a5e2f88605046d4a5635f8728a52708041ff87010ba94a4621680e7005202b2947d0b70ea14a362ca83baa517041434f528981e20442943c5630a414a162c981c8a5071bdc26f8524a50307bc0eb527f89c204b293ec4cb0a4149ee07c8118a4f31c0418b527781e605e40885275811a02b2939c09902d149c61cb902f0b620eea937c0830166028c936d0d30eb949ae0879229024949a604580db01791cb62e6901d0e59499e33a867d24cb41e4805d00b0645498e04780e7015949860fb81c8a4bf420438a525d826a492407a875f0eee0492855c0432155496e2ca83bea4b3208437652578d4a1b1c376886510ba20b42e6858924ab175c83c52539bea2162928c74f10b9493e14d8eb6a49b36d42c4524b81ea048a924c0870165491e8ad8718a48b441c27651758d5e45d2921c6930d3a13b2817c3ed205d4906410887ea47f068c0dd512582ba449291ec1ed21e548ee0a9811ea473083c19c523782ae148403b819ea46b0d3c907820f0d160cea919c2ab067548c63a08718a45f0524097522d81ba0302915c10f24531da43ba5227874200c2912c08d02d1488e3db82baa443043415d521f852e472a90ec6a30e31486e19b83390d2648662fd87368b1b184c2c6441f880a107a25cc107097200a40b452178c4e0d5480252158c2a1c6a909c0ff025948463139004a41f189c906c35b2009482e0db858aa4130ffc2ea5207821a2a0a902c29710a5480e1a18858a4030d348c951ff8d5a1c628fec6bf2009218e1b5834f235e218c80251fb8d92214a8fcc0e9033d47de35f8359200947d62ee8328a3e7177438d51f1841608ea8f7c20b04dd47b610586068b1b0eac2c651eb838e0b72884c2a32212416a8f4c32f0d3d479e8498606a2831b048a051e5847a10d42cc51e3a2120cea8f0c51323a946b639987350d2646b28efc48323bb10348c0c64b2301476e36d8732a3b3022c01851d78dba473a8e3c369238d475636f91cea2d71abc8b551d38e321c548e2833f0c12184460b8d650546083c3609001838e400419a51d18db6473a8dcc29b2371473e35d830d0e05421e843890aa39b1b5c3dec1d112161ef417751cb8af21b5c42951c984360ce28e3c21522fd47161a391c38d5e1c628e0c6a30d5a34ba8dfc74f10d546f63a5875ea3771a8c89551b9852e2fba806c6bb201946de302823aa36b0a6c19251b3829a04ba8d8c07500f2067a431c5eb0be6218a8d7c6830d161cdc8d6c5fb066946ae03984a6a3530a8c16c51a7865a05aa8d2c1490255468e3b48746a343071c8cfc6230b3146760398528a3370dac8c251998bb61c528cbc299065146563298606a327083c19a519185461a7a8c7c87d231b1cfc38a518b8c2246263558714a30f02540615185841e45fa8c1c15500fd46061e9845ea2ff0d2c82d517d8dc21924397514586d245128bdc6b510a51f663ec87f4a2f313d437551778e821c5a8bac10d068e131c38b9173900a21d28b8c3ab098210743f68802a27714c489d516f83ea075a8b6c3c108bd45ae1a38716a2d31ab4895516790ce459637591638fee21728b0c2f305ad457e40c8840a2bb024c05d515b8e7e217a8acc4032119455e07f9155829604aa8a9c48d0ae5454601683d6a29f0674815514d8402173a8a5c6a50dd9452613782710426076a8a3c7b10e91451610a8334a28703ec08d50b18c2642c28a0c1c705ad44fe8358716a27b1dcc39e50c98dbe01e428c90c90e0544ee3128720a273024c05e51378906103422f42858db61cba141c285050601fa89ac36d2267194439a51318b1244be2608805105d44b629a8720a257185438a51298dc640c2892c2052249449e1a7902ca24b0d1438b8327a16a0c9a891c0e1018144863129004a23f193c605511d81d6067a846c705040a0d14846511b83fe173a88cc28b222f0a2403f511590022052889c3d7221700b4095510381fe04aa87bc6a70a021baa879c7490f6209ea874c4eb09d212dc09550c98d72173a858c3ab0b11427e27e86eaa0db0814195506183fe174a821c6db2083193c397503f81be0302230c5f908c140be1cb83d8a04f20ec41950078282418a7fec4f90dd5114631f84509d6f1c148134de1809a) (ReplayFast.packedGroup 6 0x1b8c9dd53f587c60f1a6d3c1351b4e04929f9c20100fd4fc63e1877aa7df17c423453ed8106031c05947bf831e1efc18253eb8116036c05653e989ae0f1a9f3c1fb20894f96807924891e323c4476807ea7c7193c39a53e187f615a429353df811a21a29eec0f92759006600c801f00fd005e00b801d00fd4f6e07d811885830b34160869ea7b30f8c224847ca7af0fec075849ea7ab0e641dc53d390a220cc2d053d1886a0eda9e7c6df0dba0f629e6c2c103914abe10085d08587046c16182cf0d3d024609d92ae811f023c0488606a79716541dc53c9889a02ca946c3f925194f1e12780b0a78b1e440c753c3889602ca9e0c14d24254efe4f689f30a9e28029dec03d01c601fa22bc45708ba181a3edc3e1072a0f1c1d687db0fc94eee327873684af095c12f8606a73f079c9cf53b98b260b7a9dbc049276b1d243e182fea76701dc03a83bb005e07229d8c13501ea369c09153af822233a428453ad82a60462810c07720414eae01380ba99e3035467853a98322417c088502981da40a29d3c03b07d242a292ec3f508520eda754c0870161216e42d8ea902ee3ab2906c6bf0d7a07226cdc6270d0e48326cbcd9b030605dc6cb4e29819249726e5cdc51c52397415c8dcaa74b03246db40a78836034c05353a3856a04f408753a1826603c4091539f85ca0bfa91fc2b9247d4e7606d8e01811602ea6cdce0102ea366a9cdc041007a08f29c7c5ff0d3615fc2c28687047608dc3b8938ea733033c9cbc08501414e562bf858524c14e4e0a98528a72303640658db6a71f0b640e44dcd828e03dc08c4dc5a71e37341598dc4a71f0ad415b8e2a83df0e540f7538d81c2022c716c4310159387601d80391c59386e0d187989b83386c0c081771b81386e6e681731c01367606780d71b3936566ca8d9b02fe37326cac1811b29385e00e80630159338e347869909d217d42fe845f1b86386c70c8e1d1c2e338a9c5c2cb26d54e263439004a70f4d9c08c4dab809201146d540bf811602fa6cac1831b294c0e981865aa70b15742ad8e8aa70705641f88528a7031de4092537f9c3605cc701537d8cd245329bdc17301e6143a671c449099e338a9bcc14f023d4dde3c487cca6eb0494482850883df133c0f7537381f204729b8c0c721514dbe08b80650ee14db63c6877302454dae2bf85850fbd4da680e87b2a6cf00940564df99bfe37e415b8dc0a6cb04d409253638096011c6f353618d1e1a64276535f86524d762f3852ea6b715fc2c2935583f60722898c613075644c295cce7f097e3a5a70bce17097e38726a7c57f0b060eea035c06b00ea039c0768d4ea5533a5c747855f1c451dc601f8770a14f054408f504d87ea039c21684a69dcf15fc2c0806900ce173a6decd9f02fe374269dc0e7255133c63a59356924b0b7c135488581ce127a3efc1f903911f663958d3b19e11dc607c808d21091d362bf85810dfb01ec03c85ce8b230ff433484e581da12921d7c62f0d8e41e2003c047000e3b72156c74d0a1107be1f5855908920f1c3ec847c83671f9c406405783660ab202ac14d09c200261f88524800f13940258ef91b7a001c77a85911b7d001e8538ed91b7a012c77c935509c23bfc26584e500923ba425f8885000e249400483af0b0e0b7c77382b71dda1bf495c4009809e156c2ac8ee51dfa0524075807f209a07bc77682b71dcd001e25f84cb0012001c02a8057055e1afc089876d0ee21f7c40783ad0a1210642ab853d1e01429e6de804b1df213940248ee920461aec36081f5214d36fe1cb83ba9b7b012c1f98ef8875f002402a80570a120ebc3ef880c89cf4b2c09544e580923ba40258ef91b7e36f49aa84e509ce1a7c96581b326b6076c03c812aa6b7012c77c80490b563ba29acc78f0ed2043a9abc791032d4d560248ee90096411c77c535383e6076a9a8c0f7028e04b29a7c2a904320cd29a6d16f0b594d2e0fd8598a69318841d98598a68f18a411e53458d4a162284bc6db212d4d0e07280ed08794d0606e915ca67f0dac411533da6361c5a99dc5c900fd4ce61d592faa66f1b4c83c5335881a12148c053338dca4422998c61117a54cbe30c91fd86a647f2433c57910cd4cb635b8722a657052409653298e2a4c9e8ad86eaa64b1b8c399532387a64c5427985ad21be07d4990c02b03ad4c7e1b590bea63b0f04235845ea2cf18c42bc9166a6371fdc435531990e620ac32c531786d6476a98ac3d30dca13a20ccc74b03314c4e311823aa62311ac32c50518b024142987c87f10421baa441d0bd110641e2986c35705ad4bae975858aa6170d748bf530986b6189c3935307a0f2178419144bd8f6e208442982bb097a1bba982c6ed2607208442453018a2a15ca97fc64318154bf641e8750a5f7162420e87ef8fde20ba97cc3f9077d4bde14b874ea31308dc11e828b0159458624190ac972b18348c48b9497a7220443f882d1042162c37681b722c12e563068bd30e361c541a286ad17294bd634982d6a5e7183438d52f1a5ca22025e9c60d17a60cfc38d50018546404416b815102312f4e3068715238a1a8435186ad15122f4c1519000a5df071c3118236a00340040e38bb4a0030c3416b4bd397a60a8c1078623200120964128846a4b3496443f52ed8b161bb4975c82510bd482e416920aa5d3173483c41bf847e08ec0df82110061))) (q (q (ReplayFast.packedGroup 6 0x4d7aa96c65308bd3ff63658ffcaa5701ec03c85d4aa531f543bd5527a68a20964128658aa4b5444a91c7c92a4314bc2f18852a9af12b40ae94d6aa3f05745a554d7aa2253caa69c20b29ae534c8328236aa3b05e4263551b8daa214aa8cc2510f531ea42cf5517824213ca981c60b260652baa8ac5790d92532aa89c4f90989544638588151036214c85e85e5065512f635384bcaa1f0fdc1db54f9895a101c2974265881a0994a7c550d808200f411a550b8a0a538a0b8c02902e154261cd950787f20edaa82c40d087d05c60168170aa07041c0b851eb8d8247aa902c6cd2409540685b890aa9ff054493d54fd841e0a8c1a8833aa9f70744a6654f989061192a7bcb6515ae074455154f58af21d3aa79c4ad29dd53c60868f26a22320b43f69110a5db182c97654ef880a14baa76c08f015946268c4808d047953ae412865aa9d31d3c413439987320ef2a73c3f70775422e014908aa9cb0e641db54e380c21fec23e54e18d9613e437754df82a6046a1e8c05307a200c2838d0710a5d1fde3fb8844a9bb09ac13486532271536e0a6812ca9b3041c0b454d784764fac13454d5895a14baa69c23b27d647baa68d34d0bf20e82903d207184d533e15494ad06794d2e9a585d2a99b1b24316859f22c61bb2a65c709095a2142801d0030b3117a620285e9107a42f440b887aa9931afc90754898a625222905c6a50c164bc41d782731102482c11b54c7851a531630e866aa5eb1a0c97a414b829604b2a61c2810c3a08dc0db94bea983178483c54bf8c221aac2c55035892a40d2a5ec61d2977083c11b54b9a95a4af292cd259075d52de10085d4a5e318bc30592f1075d52d636d8736a967082c30e8606a9630fcc1ea54af8d66528a930c629268e498411d54ad804e00ac0b454ab8e4e1c942f586830e6d52a690794a78d06428a982d3050cb549061b294a324820eba8bbd17720f1436e24c90daa94b4b8485a9202a9470bdc36686eca7a715e49e952d98b8e4b628f1c71123c552663069498a92f1834a4b51e58c424792a50c68b24014b561fd92d4a75304ec9d44ce9827e33a2161c15105854e3e2f6938ea2cf1b548b348838da6220aa4fc07324f551f61f5947ca0c30fbc8304da781ea369aa0ec135283904a60368128a53f080494f52678bbe499a864c07b219121be01b886ea66f18bc99b548587ca5212866c04f2199512e0fe944aa84f0334a1353c3819a4f0a9e4c0cd279148fe0f1923ea4df031c93752d1829e4b42959c20125654b0e09c92c2a59b07ac966527187f249c2941c3ff2505452e364914aa93b0fdc292541583f65052a41c3f3290510ae1fe842aa8db0fcca36528583f64a129f0c15727c14f360fc93cca4f3080493c53cb87f24f2aa09c1f528254f461fb93d0a7af15a49eb406b8bda01aa9a2c60b26894e660ba939890cf18dc43348578266215a42ac6cf10a9212e385884a908700fc421548781b6521aa4dc14f24f5001e02280069b7f0fb46df40bf81b602fa8d0c6c1234111561f784548d1b17bc3465065835641922d2c3ed0b49220e1b0888320dd52668c79336a8d70a9ca355497a2ee4cda9d7c13f275d525685e88770e31524e36d90a2a923175c2ee9264a91f10c43354c7f87fe14a25edcc7f198e0d7c5ed416d83fa05b2a46c1ff0ba90b3e0a8811f059e4f6aa45c3eb01b21cf2a44c6250e5150561fc9414a90f022c9348653017506ce2678559290a06cc2845485899e11241e354838b560f5aa40c5f108c951fe3298462a4b70fe492d547d8ab2113423e47f18fe211f2a3dc02704b6023aa3cc5fb0c0a11a2830c59107a6418296ac0730a324b52a3bc0e7086249d2132c2650c0d51d62f585fb046d51ce3d78792a05307fc814547181360264303546f81d6129aa36c5a308b20f5a830c66920c150860739420a8d70a94018528183564a02a34c645081a519e30d8606a6d34da415d441d8c2a101420e50cd829243328c8c7112321519615282a72125518e30d840d204a518612b945f81be3782a2ec4030839516e83f865ea8b31adc89d5457a2d60a5c8df54558d121a44381486189d61b7c43084e8a8a7160c2c086990d1e13a4a28c3ef07ad513e59e8b1b0a962d2aa26c70f0ca21cbc3478606a6af03249ab544b83f20e0411a5419a49203d4a0c42718eb61dcc059800b024509a613885fb04d1512632786510c922eb2a23c5790c5a1d12a22c2a306964032a21c6290871510606e9138a87f0d04192543d8c3607fc33490ab087150ee10284a2a7d30f9c1ca844927d14a260999288a87342a4406850ca86f0edc9ff839908bd4a2e9f88122820f041c94554358106031c05154338446181aa18c39527e950be22493f4a85b068c0e9542b80760f9c854542987e201faa13c0872785509637c86ff01f5508e20c847c99d30444674850a87970f2c3f58060a84310b405651bda37a4922a0fc793032138b60738e2ca83b05cc0c8541b82ae14a211fc3ff282d08d611a85f3047d0f2623383c8a833403c091541782ae4ef2a0ac5950ba149e60ac9278a82716ac0ed5359a6b20642a08cd45032d503e0bc93f8a81b0fe41dd540b87e60f62a04c0e3086a02b2a03c1590e0250161ff8524a6db4db40c7540381c602b2a00c10f20be063a9ffc39707da0eda9fec3f70a414fee069841b01454fe604280a2a7ef) (ReplayFast.packedGroup 6 0x214c438959318be043460e55b3a30a06525d4c54f233256cc5d443cdabc243d21d0c3cd074157868cc8a992b6721f45375579832a14dc5319185182653ee17b9578a9d329bc1d78bc8a9570d9454c522382aa067a6c0c6a71b0229d460f82f7052e4714086834718db488c4384c698a5213ba62fd1c517cb462c60d42a193c62f345e38b7b17ca15dc17b834705412f965e6918b178d29be1b29596832b0654572870b14de31b463790bf18d21b2462f8a1f1bea2f941ac91f7202652aa636c19520ea31b2a69c27d2b0547b6a8a885f2a3533f617b94fa98db29bc63686e719fa534c6bb4cfda9d22b945378c6d032a1b9ca6984ad05361a9c38586cd0aee214c40a87c9095a1c3453a815d2a9a212c2978cfd179e100432991eca9d329bc63686e71ac2534e85f85caa4cf189ca694beda9d254c2537cacd0d8e2b940ca86a706c229bc19f8359097a2fb2537c195205a2b9414d926706c20ebcae3887d0c5e1b1c63686a71ab2532c2f284a302ba29ba933cc6d16a112f617b836105361b1c385959124ce12f2a69c27d29a529be5378a6d2b13571c1d74c6d8dce0654635c61923ee0d6c146838d07120554100831685df07443e487bb05dd314e086874f2bc13106329870d23d90c8636688351042550417286ec832b1a9cac48ae5032a56cc6368c5f104631ac306871510e221ac41090bf18d20c847fe8c4127ee314aad9cb552b122b94ad9819505361c2c3538b3f16a212b4306871510e2472c85f8b4eab67208c0cacacd0d4e1b341b08d812b6635820c9c19300b20652ad9d5ed095a0a6c385887110d6214c40885e32b665352aa4d549105157b6ad48a74abd321cc43890b7104257a2af5c2e10dd957a6a8d82e52a8143f687e884aab730d14adc95a8abcf0d14aa7518da31a217aaf2c62f293156b610295acabc740e4135558384164bbaaa5c15d26bb4d7419551fd995a0a6c62f4d4d9b02560c2a693351a99416e353954a86a70d4c82d85f323f957863d982baabbf1a9c85855dd83ea0772aedc1d12a81576617b8fc6863f0c7c41e55d78e0a2144429887d10e24952aeac28d136d559e35384ab2acd574e2c085caaba33ca49b98f64ab9f0234a0155cd85320afa852c28721494dde9bb8188ab970bcc378526586c618f41029264937b1a9c25584f90e9e26f2158c58b05621bb2ae4c7e90f81571e2bb86c70e0e1a9c440887f105a2084ae2d54b10a5570e302826eab831864393545fa8be118aad6c63f08061d12a23c407288d37d6256810d0d4e0a640ae83412b5a14bc2f385e31bea0ca2adfc5fb047556f630e8238ab7721c440084c4a4ab495438a43d187a20ece1d983a0ab7321ac2e6901d260d45e68bc9314ab6f187411d45a18c6a1682adac54d166156ce0ae8a74a333204c39f919929a956c61b19596a9e30d1ca784327864e1c62ad7c299040a0ca2ad6c2990d4e205440d881910021edc85e84c505760ca437485e5108156ae38a95ab0c1a32e2ad5c7150e3218341a28a6eab530d1438c4523aa36148c32d549586865252ad3c0dd01795696371869eab47186439055a187ea117aacfc041007e0b72acec3d30dca192c9a647378d261cda150c4bd10e10a7e150829f0e721e5c0dd559b9e6e3fec25f8fec97db2fb4609829b095a1a02accc1d10b411a063838680aaaf1c2c8049556ab2f18f483c559590d617341d752e9a5d221aaac9ca73231629b2ac8c7c92b211a06933868110a642f4ac8c87f260d563e847951510f9499e2f29266ab1b532c43e558ba1ea3602ac4c5371fd15256a4a8858a46348c483c558796ae2cfc2a78b0eab0b3f747ea84bf1e51560e6798d80ab03020c06380a4a967191ca59557f87ee14a2abec3f309d555ee27684eb096a0f5aa31d463136d084e27684eb0d2a1a6425b84b500a6084aabcc10d1f8e429c79b55779f123cdc0bf8ed2aaeb30749028c6caae72ad49028accaabf1214aaf5557aaae2142109c2130c0d55c630d84852a0955be242840d087955b638a918b0c2a334aab5ccbd231632daa81c4ad10261cfca79852f23323352915c0f1026648aa89ed13d024951c6a3895029d6b061475a556987a24d3297bc6cd25ed559e36592511ff947b63138d9b23d951761fb83be907f20fca2e512f8a021a9ca98912f105a19dc43286eaaacb010c0208598a25f1a9c1d5912f2a61544e2559512a6b305cc9ac55638af218dc203883ca3f715e48fd55618e321ee63dc8876aabf1034322861b08be40946df843d015202ac05d551d90d62044a7984ad10e2200443987ed2a3a107aaa7c29b0d5a553aaaec15d0a5d556e35687052ab312ac10b55578bca19f4191554f8956553a49bc10d126d55560ad94f8aaa704f42625551880620f28acc6150c7e4562a23c63f10790c86408860d0e0a53e42038321288d553e36c8eb6aa9b0574a7c554b8dd612ec9a2554982e61312aa3c05100a616b2aa2c1d30f461de2aa1c62d0cb5493e366924e897b1b3414b84bcaa8318b4364859eaa7f20b4a98553d81e6043a915d22b02454d66079813b26b154ee01b803b098d546e36486ec842f15e4a8d4213842e084c01855398d6220b48585537a16e219a3f7c7ef083d54d62bc863710793ff63538ffca9c31a9ca7055158d4e5452a99c5e7065154c61d5934482df02340b7552f82ba53ca9afc811203a)) (q (ReplayFast.packedGroup 6 0x29dc51c83ab24ad28cea1d90830e561b9c18c8c6b051a35e40cd8a3306e1530635286eaa3fb0d84366829b05ee1aa41a086ef104256426bcc61923ee1c8c1469263072208048fe920d004e08340569018982b1c2c35384ad1af12fe630e926297ef2fe450a94d7182d28465088c1529ae2fda931c28d046a51d493154ab841608da931c23724c6531aa50c821292f1aa4a51543b867e515ca1d835b06ae2af2114c4930451515e3669456a347468c08954578d460f32a1dc6a9067e1b341b0829b26d35644989c82129454bf60ae94eea5d31dcc9b2526787a613ca913c15d2a4129069028a40a37f15445214a4194b2153c52049618d4e0a6c8df43cd85360d84a488717079a2582902c55113d92df61a08b7ca3fb01d403983168453186c852421d843a08a4303505b82fa3b0281ed4c1065528ce105950d0c3a191c852823721fe28ca533c371071128165028ae2946707ec86d4a058d9a2fb4353905b16920a6c1b095b9207a0a3430e9069148618ec83c888110fa42dc39f912b1466124c85294c7140a19044858a66a3cb15e4947890aa20f191ca63506f892615c282dc3610d4e57945a4503dab7229a2809c63d287539e6548959d15390a762be829d0e9d0f46883841107a200c26b0c20f207932f6107931294df29bc16a45238c5a148a5f6c19515992e6683c831d90fa1cfc8cc831d0e312dee353857717d926f641086a70aee57124b0d49122ed178625685de879b21ac2f0901d20dd06560ca83cd12c20dac5ab4961879a1b340ca835d0d4e35841b6896116f6187c8fb89bd13e92dee4fa8ae5167e06541ae86a7095a2d541a2924e92c30654353835d0d9a0f346b0836d12c227d439289bd937a2b92392c3590e4926f614d870b0d9a06541ae86a715322dec17b810d06824da442c47258d7e47dc809872492c30654353835d0d9a0f346b0836d21f627d44de86cd13ea2cfc87d8cbd17321a9c0ca835d0d9a0f346b089f506da258465ec6a7032a0d7436683cd25fe35825cccdf5173232f26b0ccbf14ea3584385829b095a05746bcd5112a46552a67dc28d25dd2ea63538ba8982708146c04b99821a0a5c17b86a7068e0aec3db88712b55258e3088d8092c32d543538d7910be06541ae8c1310e621ac416901d12c20a6c1a28323040a2a624b0c6cd0d4e25844b18cb7173232e49a2863319f6497c37594bf07520a7413a82770a0a1e624dec19506ba2b9454c8b4d166215dc4de4d798e7e2d54609d5a92ad50f361e68627079a39e41a7902d20b639e48fe819506d20d74609887f23ca35e28fec3cd1cf20d3ca5c872323ee083c1469285046d479638386a70cfe19f4ab9505ba3ee0f3273cc3cd0c4e47dc73c4c138d9a53a25bdc29b18262dec256815d2a4a212a73cc19506ba1a9c572829b13ea2ad417b8341021a0aec3d9901d236a357e0ae8b3e995b0cfc81643cd879a2d540ca835d0d4e57945a84a6f9b9a13b21e6c195195a0da41e686a714de357c5aa4a6f8d9a21ac2e68a6f1531357eab6912b0e3228d419f8347041e0a349778bf4995b47946af83cd0d9a06541ae86a71cf221ac2e6901d14c632b48fe905a9cf344ac38c8a35068a32221e6c6cd032a1a9c59f920506d20f340ad872b2b0e0d341078e78a40b2cfc8f2c72b0d9a0654353958b095a0d742ef829b15c91d063a0918aa37f0bdc85cc10d06820aea4dec20505361b3435384ab10a61f24425832302f626f282dc345260d39ee32294629cf31c4419d869b28d136063e283229af306541ae8b512b122d326acc57725f9353637586590cb60bec17c948a8bbf575c2ec85df25d21c5267dc60d0e0a1a9c38a833310e621c4416882120b5317e3179496832b06545664c1f852a4802150c6a72a2506560ca834d054246b40ca4be58ca242e25e4c2f729990d4e2f1881129a90a860ca82a106a6307c80d815b1ac20a5c36686a7179a217ca5145db85460b7407c900085430d4c0ca82a1069e4d3c38886e718d6189c10792012036528414a869d05561ca45f28c5f0a6a189c394815b041e1b3435391e5179206dc2ed86cd0d4e21fc43e87b7179a304c53182f7021a0af262fc6270e524e6c6cd926704fa406405492bf086a109c326934b00d20fcc9134be5832a1b9c6359201052a406c5f2815b0d9a1a9c5e485db0d4e21f4ae38bcd1ab12f265e48d5b14de2f3443e4be5a4020aac80d820f069e4d3c9339261015205a25e6c813095a14bc2f194ca8bb752ac1d74353832a0d4c150c195054246146c043338aee46fc8c542a1aaf20654ad985db05420ccc0ad901a97530bdc14b834724410cce35385330d9a540c43e8a6f16f653ec4f142a18bb656ccabc84ad0e121b3435382a1066614dc7f48e9b06ca2dec4f18bc90c1a515a199c6cd179a0d945378e7b2aea21fa150c6cd2af256cc2ed82a119f615fc0ca86a72402406c388815b066651a45d442a18a6e12b438486cd0d4e317c150836514de39e443f887d240a1cfc5f24cfb8bb656ccabc8c1d179a0a5c1b2958f1a9a35e262fcc1d179a35d414b8a6f0aee56322edd5790d9a0654353853718be3a6c67d857f0c46176a67dc34d0329176e10a84ad0e121c44850914502b60a54429881510e2153c29785db08021c54303865319f5317eabc8537032a56cc25687090d9a1a9c1a68e9b214245149b982951e6e) (q (ReplayFast.packedGroup 6 0x1ce459d87390e160a6c35386cd10a62054392874f0f6627c44b08ab08e4b1b3414d870b0d7e0d6489d902d0e461c9457b952f1a822dec69e47258e4a297a528c62514a1266e38586a710a2266a602c3452a912ff674d885297ef20847fe4bbb895a12ac6a34bb386be2a7a30fc61f2ac9071e14683572342071c9779475109e0844a1094c694fb01cc24f4a5580ee4672528c359252920fe201883e8e731a0497f8738946742d4508473994661ce434086e30d4e40c4605917d0bd629545288b4894ab0d14ad4886b203a284454b4a518d4e47dc5a28a97168633f45594a3393e61ce625686810dc61a9c366829b0e161ce41a9903122fa278c8f289f88e731a0437186cd053645f439787330bd60d7451989ff05361b3451991f713ca27e417b87388d0300543408b4a949718c4238865894630d6c84146818d4e0054366829b0d020d4c5004a2f8a82291a340c681145e065451886190d4e0054366829b23ee292c0ae8bcd1335292e28086a70d9a286417b86ef10be532ca8a857714fe16bc53d4a2f8d9a1a9c3408015053628bc53e4a3986be2dfa517c0150d9a0a6c114861b145e2a1c51c8be0945f12b435380150d9a0a6c3858531210647dc74d833f10a61f245088a0b1bea2dfa340c681032a1b3400a829b145d28e61af8a32945f28040ae84ad1472205429785e3145d1a0625686a7002a1b3414d870b0d020d7c5258a5517c2364c5438ce102ba37d4a978b7b1856205440d8d8910a642f42f28a5110512a0630f91f694fb12b4385831902d62804583815d2a5e38248af4a55802a1b34a648a5520ea1c2c53d8df51841295625686a7002a1b3414d870b0aee532c42f94af184e2dec5fd4a4b802a292c5b94a51867e534a525c6cd0d4e005414d86250a6247dc74d94cb10be528c55f4681895a1a9c00a86cd05361c2c5198a871506292c340861f205a47dc19f8a192aae0bdc42f86ec94971894298908323ee3fa41b995d914310d4e0ae84ad0e1656a4438886b06a6214a51fc6cd2bb6458c87b4a39904243da517c6a7145d28de36682f70686491c3774a31802a28c42bb85791b1216bc6c84a318d9a1a9c14d8a2fa996266a508c29b1ccd280e42f86ea9337217c87b49978aee4944a6048ab81e249aa3e8c20506451ce635391ec8e4b28c45bd8a5a8d0329ec5bd8a3c8afb1b949334325864a35f22bdc20d03ad0ee61cb83b8897b13f468643498c5e1962192c5431ad900561a480150aae0c9487a44a38c2a184451b4349a8ae0d144f9854300290cae42f885d0e7e173492a42098c8a479a0b0c3612bc9057e09c9374802b0d8425e8725002a1a8caf24015864a50ec50180150d4a1a9c51c8a5529a605748098bba802b0c9450182af06c20ebc43e900910fe2084440882b0c5e1b3414d870b002a266c4cb8a5502ba0cac2ee85e50412081c42984b30962496439c8d4c802b0d841d7887d0c5e0c94366829b095a28cca6586811156229c1a485e50af615f43e884a302c2057c00a4a0386c21b3414d8a030d520a6c1b083af0d9a280c989887e940b0574a1f4a03981a28cc50b472586c212f41928319140a1c943518a4b18bd1c961928d188a571854aa844bd945e1c9425e832514220c941b086cd05362cac351852b140528be392832506c21b3414d86a71466178454086a70d9a0d8414d87250bc228ccac784bd064a16bc53e4725897a0c9418c8a051a221c94501c32528760d843668a03145e17ec31586410c8e41e444090b714a2515c1a2834319f6283a392c419064a50ec50186171a32515c1a28343141e071c931452ba256177c295886b0b9a407481e44bd8e4a0c9451c8a03097a2fdc1b086cd0c5619043239079110221f485b873f23162942392ca3f06c21b3414d86a70bc21c9251fca3f064a0c645028a0317662fde5178a1097670d84366862b0c82191c83c8881216e2944a2b8a4b868a292a528cd2b12162eea517c32514a2515c1a28a4d145d29466678a4d8926531a51fc3250632281425ec325147212f4508cd2114222932501cd311422294225ec6130d4a15dc192943b06c21b343858bb328ae0d14528828d0c3a41a451f863b080641e4440882d107a12f410194c314052ece30984191a620a3430e926320d206dc672863b20f22204416858a9473349c5278a11868a515a392c32506c21b3414d8a3313fd11062fc8440897b1c2c31e820510790c9625e8a1117ee1c946038361075e21f4804943b053605742a19013064a0cac5d98341040609f43138c052416560c68e472586c22fdc1d7887f1042284425e943b205a1c9451c4bf7942212f45fe8bf6980f150c5264bfd8a862c825fbca1128760d84366829b1496345430c872323ee1a84601834126d1284625e8a1117da140435386cd06c229de98783ae942312f45f68543287628445f68a692b820a3429a89b70a92290a508c4bd0e4a2fb4280943b06c21b3414d91fd1466305c50885352b8128ce0ae8c1494230a344db854917f912f6a1d902d097a2844a648361075e21fc4108627147228cc50794af149d28ce0ae8a329473344ca578c0294670d841d7887d201218bca1d84a3236a080c1a0920b180d2846a1d908329920d8414d95890d4e0ebc43f8821287640b436694a3142112f65198b272876420ca6486a7287640b41b086cd05362fdc17b84bd0682) (ReplayFast.packedGroup 6 0x131e25683ab098d2bf630e94750cd51d463cd87c085e30bc41e09516863f0c7c2eb86bb15fa2f0c3a8836518c91d4618f86bb0ea2319435d831f1ad6175c35095e495fb0c7c35d8d6b0ea2175c3508afd2bca319257ecafd238e32ca57ec36118c91d4618f86bb0d7e35c2227c4f71aa90c7e2eb86bb063e150c5a9431f95fa175c18e86bb0d7e1a8418f8b99089e34bc5cd8c4d177214b61b295e4889f0c745cc86110d421afc35d85d715fa0c7c2968c3518fa471c3178b8d231621cc85b854d1712316461c91df18ee1b3c848844f221d14b635086bf0d760c742eb8afd063e14b41b28aed238e2a82296c5d717321a8435d95e516d10c7e3838577063e14b469a8c83095a1b4c14d874f104e15346aa91df17a63372296c52d16d10c7e2bb8b6f0c220c7c296c16115a90c7e3838d2f18fa362c25686d306c20a6c31a88530ea23adc3e4881526ba14b418f4afd8bae2bf45d5854f0bae1aec3508d0102c231125d5cafd063a175c35d854f1926471c8c58baf10d6173484a8c4495fb175c35d86bf0a9e340a2ebcbab17322bf435d8b170bae2d1c35d8b29095a2a84327831d0c221c142bb86a10d121a0c96d887310e242dc5e8836b15da2b5414d890b10a62d8c36c932316712f4634193ba97571aec5a386bb17322bf43418bab20622a825d5c6bb16520c743088a29231608144358aed10225554a7e45d78bae2bf25cdd1c7193d2e6635d86bf16dd2e26a9c887295fb1aec5b84a6597a636d438b4a298e0a15dca238a2190e6462a503c0f3027650021e7c3cf26990c7618e86c10d762d6a1e6c6d307990c7618e86c11645175e3419030863b398c70d8c43063a2fb436385d70d420cac87b45d798860d9418e8bed1886150c638431d863a21ac2e68e6718861b042eb8a07212a2882392c6a10d1245e22ebc6c11886399c18e886b0b9a1b1c2eb8a2906ba1c948c28b9a94531b1c83c83af0c5618ec5e894c709162eaa392c6c11cce2e222ebce1b0d8218f443c909520f20d748c28c30863b399c62186c71c360c7436086a115fa175c3928c170e2a32bc306854f1986575464847259452281c532863d06c62e642f045d79c361b04350918529fa0d740ad86290e2a175c306907910fa46643928d6495fb45a457e4cc182b62932621c31d22fa310a645c3f303f61752639c60d25b53186325932298871b045af47258c820a343924a4da9e641ac8b448798c7a08141b1834510f2305a2efc04b00921682227c24924bd0c767318e1b0d420c742ef835d089e1b1c31e907910fa29348cc815b29f929363608c610d82113c731863d0d8e177c1ae9079110242dc4858d62889f1b042278b5e8bbf461418ec44f1cc6386c360831d1ace358c65783631d2a423a18ecc4317da113c7318e1b0d821a8418e8cc5149a0d94618431d8d421b0470d8e63089e177c70483630639177e2568d8319821b1c31e83631732177a621c44f0d82310c63985431c1131ce0ca8c718d823182621ccc50a8632ba18ec6c90bc20c748474a4d998a32bc574854f2122324430686151986322c3228a4c889f1a0c39786c10c8618ac34190411cc6386c350919b18e631c4306871510e642dc38285790d92388492f81d10486310c41e844f0b39457e1b5921922fd456e1a58336a07b456c8b4501386d60d2c8d74e9590fa1cfc60b8a649cc7398c733d1c70d822b9c0ca8ace9cc71b0454d4b89832a2e22638cc71032a2ba2720c6c90c1a4ca2639ccc3032a31ca710c60d2a824c6c38a4e1b8d7e1b045ae4e0998ea06546624bb18c6218cc5d84df187e645426bec45f1af30fc41ec4d6d851a56da6a6c3fd27e5351e14b86b510a134fe353860d231a3ff23d0c1e31c3500463bb87a1002134f604180b09a6310649ff4d2b825e04ac36f92ca9a4f1adc3904d1d9f6a3c8425f8fac822f053c08b4d1985560cf268ac13f01e6468a3f7cbd307561fba689d027121506ce1f281b29a2308548ca4cfd85c647ea67dd4bf1b6a462a667c3e907d6107239dc61b0e4912c6258873a98d715fcae94c178d5a56a260ac219299d3046066947c825301940944c0786ae534a2c6c6b10b19168636785a0980b186cab74bd38d6242c25bdc04d2565297e30c91f6835f06bc9e64a5da08a01fc0268460946f1aac9984a158d4a2f4a509c039276d077618481dc941b09f4a55499baa9e2a52177c29b05de284239cc7330e6a1a0c2f590048e4b124c33545e5902a206c42990bd0bca0ca2340c61b287a19aa1a9c48508bd07760fd82d4832b065425584ad0e722cba0cac7390d9a1b9c14d81dd032a147c2808e951335077639281dd0d021a9c366829b0e162834438886b1002214c8e5901d0bca3a6c1a984f9146e3a542b2917d1c4230145094a0da25656a438c8715068618345068a1514b7124c32194c68e4b077439c86a70d9a0a6c39285790bb21c5443888211ffa0d4e35381dd0d021ce4366829b14b60d4c1a2924f06ba42fc69f4a5ba2fa2972392c6a70e160ccc42988712b521c54306956714b6071c52f41dd8e4a1a0439c86e716f613e474a913522fa501403c8159029a07747318df105d239025bdc7250d022dec2bc87390d9a45f43858d3f182237d452e4b7b8e4a15e4340917d29922d92392c6a70d9a0a6c385885110be1c9487b81948e4b0a6c38595670e4925860fb83908e4b))))) (q (q (q (ReplayFast.packedGroup 6 0x88c35f868320622e3c0ca9013173d1eb60ca8ca8834b069427481a704461a0c8188b87032a457c5cb41a58d420c74305918b10e620b42c5882b0e0a15dc1578a130c62101c92f8659107a07a423987ad0349284e0d38683044613a4820831d231621c425686a10e5e2084382865128922e048fd8e2105c6452a3a2c1a70d06428c54f4741a94e069a392c3451b0113a634181a720622a4c2748683034e410458444e9863a13a430884bb0aee1a8456f8b1f18ca27ba274c6bf165512ee80981a685c3122c2b541a785c2069c59644818d96427a1e5c3f307ad0cce38595ac834f0b8435f8b73063a462c5148223034e1b345098223034e1b3433b84e90e820c7430886a110e620b42c483a9297e00e443888211ffa200451482e10d821aec34183330c5618c42828a6f17da242437a84bb14421d145b3872507a616b40fa85d509020ffc7fb8ff308f60f2a537c72505c229bc3a2c63105c2311a392c2e118b90cce111887310560c7430883330cb6196406c882d297e07a40d386cd0cee1a842c483a9007221c4410886b10021c141708577055e141447787490f3a06943a284070e4906960f481a503750cce11181a70d9a19dc4388821100221cc415882d05c20c7415786a10a0a254c308865b0cb20364a5f81e90b120ea401c8c170e961fd423e850106661bd2282c5052aa61bd2392c2e118cd12ee17089528667184432d865901b252fc0f48bb90b11069e18e86110d4221cc4168589075252fc1118871104220ac38282e1055e1bac37684bb14420ccc0d38bb10e4a29c492f4bb9a8561f046184a718dd6141447787998cb2036401c87988e4b2ec4274887110421c945384bb1945230ea392c223032a3ff41708633176231dc3928bb9238e2f0263bcae9238e2f625d8c6311762471c64a4a7194521a84274822310e2208437589090e823ff41708a130c62311c62e8a6fa3be31ea509c2e1190113a651482e109d218b45b644e98d421c1418e822310e22084439882d0c221b242c486eb09760ccc28284f522960ea47fe882b216e28a417086890d06167c2ce82e30782284c32c84e91aa5284e11186c910e642dc2cf887110421a8418e882d22962884a5f82e1055e284c06c925f19011d0618e86110d4221cc4168589075252fc4388821105642dc60b870514520b8411182af19b61d0466c86c90c5a443c8a586eb137a196c32c82e303c6141406c8a12945331f451482e1063a462c439882d17a62c1a514c2e11696320c302861b05c2088c18e86a1145229bc538849318fa31c41d1843918ee10f2638c611249a462a538cbed0a822c6a537ca29190618142fd8a71090a186c36086870d0a31c43358dbf28bd28a63608a2914de29c4aaf4a298d7e320c1708223063a080c2a08bed16e618445148229154929be1708223063a1afc683918b10e621c44168821297e3ff40db8cef14de1b346234a6f84461a8434486830dd61bb427a82f314dd320e17086870d0a51a458d831d18fa0b84343868528d20d5c3458b4b2316101c435881129aa056c19d8af12a9a4efa63ec6bf05c22dca63bc5fb0c3608aca474c71980a08ac4db4c65880e18fc8464c17982e2f4a626c19518cd31160ca8c4698871eac83b4c3b85c22db261ccc81032a332261acf8703063b425dcccab032a31723a0c2e122fa33441118741191e065461e4741a63e0b84583431f86c62a8a170cbb904461b1c383831d055e1a843a08543095a153c2a68c3923160ccc439887110d620b441588210b9a0b8418f8ac5002a4254169431f9772088c36386a1188609048e3831f0e4a30ec00a8c3515d10c7e5648015063d310e11186c718861c9456490951529310e5dc82230d4230ec84a8c35153930ee111831d15a65754aef8ac29873088c35f86890d062c6456b8b3b002a0b04120909518c22204a808b648e831afc5a48acb063a30e43a08a969873471c5718223002a2b2a61ac6c72bd6423a618ca2105fd0b8630886c70c5e30c49a2865b0cb253041d794bf0dda0ea40f480d90a0a0b8423e95c905fd30c6a988c179b6a45a25e5c5cd21292ee658f822317722e24363854f16122b1c84a888110fe42dc410890b0e4a2c923a0c74121292ee65498223177200545634bb9a38e2b7a5ccd5e519392e2658f854d163929c63438685254128860f594be921314045f64879802a30ea2ebc36513cd0c7e57091c715290b4e56e91c715210b3600a8ad685832bbc8e38aa28447088c2eb85430d762d1a111c6bb17122dc45108223063e124c35d868b0d121a0c1468357298e0b04aea8afd2a1a19040ce819b059a0b4c0e09055208a0ffc2748b170aa2153c6a1422394420c7c35d86870d0a2ee411186bb1732083c65d834514e1088e35d831f17320c743088a2106ae0a3430d86a1044608ec101820f041632ec4848bca84471aec18f8b991442347c1ab88790d0e1a141118bb9a8d233e42a78d5c90f30a3430d8237297a082c65d8a7110f22f2a510ca210d762ca2510c31d17322ee4510449982d649d4107823a85831b0435d86890d0e1a14341828d2a1a0e44160830906162bf4a3a90db0932551c2e84bd18a7615aa5dccbb9105a0c7435090b097870eac308841f2a3a1c5c0be818529e644542634bb98d762c0a5d5c54f162d2e6e25f8f24907f0eac41f4b8d840a511a5c4d4a7063d) (ReplayFast.packedGroup 6 0x30da65fd0ed1b2130de19f85810afe360c3528d9b21d63642613c5810b0a09045efc1df1c852f6657481d117412f3e721914b1cf928e66c78c8503a22f7a4edc5f50bfe0dfc1b9826a93ab11142d249d38b0216149a94019803204624d5c95513aa074448b499f8592429a175c6b1215d0a4e7248e5080d71604175910f0e0215fc149914d07fa01ac1c08572926f374c9bd8e0a85d70bac88787a1861a4d6c1e5c5ff0bda08da175c2931dce3fcc100874d2156443c186935b1c3a15fc2c0914d07e60ff41ef806b0aae1c04373858503b617fc34d85ed0d0e0de41c2837f066a40141e582eb1c7e38f471c8e271c6e383c71a804b0286035c13e87a1133e24dc5f0835f1999267e51c8bf0926f0d0c1a38cc5037206623d0cc8717d20d0c61b42eb8d0e17b4802869b0bfe0cd42bf858100920bac63a8c7b190e2fa461b860b0d560a641a18e2b1cd6078c73742eb8d0e17b4802857f0b021e846c18d891842073430686af05d51e8634385ed200a1e8435986ab18551e8630586870bda40143d081cd05d51e8634d85ff066a16046c88c2315d20d0c734827d06be2f62175c0490d0e17b480285570c5a074436b893705d616747408e831c5e3864419814301ae1cfc0cc916b0f4124de13e8be085d7074434d85ff066a0bac13e8ba106862dfa175c0491cd20bac73743cb8d0e17b4802857f0b0236344ed8d851902309c8dc8d9319921acc1a186111c6a39ac0e68e6e8527443c38085ed0d0e0f2c5e78937062a0a4c8848d7a926f1a3c2fa85fd0d321604027804d00a6275423184ef131242cc4d543cba21e01ac38085810b0a08040ed85ed20d20f2c65f89370b02013c4aa89d5122e4d840e889ab1c7e376c2698e38926f443c1868cbf0b8e01ac2fa85ed0cd6126c2c085850402076c82b902b12a2274c48a899f03a224dc6e34cbf80d617d42f6910f0cd6126c2c085850402076c2ff868721fe09ac18a83731af501ae8a085f500d617fc2c085850402076c85d4bcf8afe16041fe937c80d7443c2c085850402076c2bf9141061a0c545e7911507fa453465f806b22b639f2035c91500d5456e2bf858107fa4534334914b8492395a6bdd00525b132fe2c085850402076c7214bcf8d3616046bd8bcf18de074471b835f240232fa8a0d10f0bfe17b4186837906e642c69ad823691ef0804347857f0b021a1c8a688f721614456887830d26b61c042ff85ed25520e041c2823680d7245c035933aa21f16042bf85cb040239042fa94c69bf305ac6fc51098bea17b41bf866aa18717fc2f6828d046d42c62fa85ed0cd542be3088a64a13f4ae46e9508d8496383a83bc7e3078d41ce34786870e0541ae1ab8390a0ab07b406a827aa02718cc3168bd8a01704fc1564e6f9cda39bc38285571c2a035c0a18717287221c426682169c93372425f8e489fe715fc2c0807700ea173a1e5c5810b060f2a7f8c5810afe172c347868707223d6638183ff22353cb636486a522ca167a74ac3ff0b9d295652a8e6787f61292691cd2316a524de49b88ac9cc7481c6994e4187fa2ee2614ca851852043469b4d3998562a1c0868d389c770694acf91089c37033c09d817f031d348e5f68d229c130fec8614db597da2d4a6c5cf890aba3fe26bfcf891ff6157c7fc4d718bd652026b5c3f9286d31b663687169acb171c99d4d639f1205fc0ba8f3724f63dc26aec6830d1233ba6abc4a10ac6568a6a9c5eb27dd352e77e84531fe1350e3518e409a83193c20684689a5f019403494930a51347e3228053009a10348574d078c921b84aa34d03868e2e1a3dcc347238a1ee415f4d0180824f9a1eac3f124fe138401683d499f333e42a3854d1ab533e66a585431a8133be027805309e5336659b85511629320e13e82388f7718a48b045a18756320a178c6cf03a242541b2888110fe42dc3dd82f10b4132ee056861d011d32ce0299428995f2b541b28aa099572d1c2a18b7099470a8c8ad4c93820a05a2514c63914512e5e31e8b96992347d48b54c538e1212b435a8c5299170d84aa74c83821a3cb263ec0bb22ba472263bc299021a4ddc1944c6587de0f6262bc27304d1288636a8a2085df1b5c1774c51895a45ea02bc5810dca0f4c325857d0d3e16b4965805698770d040ae9196986321ac38d4bc18cf619bc33a867d1d6d2ee62c0857f0ba12ec65e5886a972f3d645cb867320152e5e83c866d1eb12e3e1b09336970f183438b4a718da64c1a537c5ad073a52c2514c35f1422074471d82508d83082c3604a218c6e41ca4aec6b5021a0afa3ccc11d26e648ca3a0c61522d51b0632890ba8d7f0d44a7e82a323d653fc8a046bb811a00c2274c9091afe13dc6ab44bb834a0a8cacf9332863b2b840ca8ac88447322c2d641a5863a088c0d284e90d9613e425d918b10e22084a6044bb8d7e2b5c11184e90d7e065425d8aee86a710341a941a786d64fda0d2c1a5034e1b0435d92ff053b45f42e541a58e8213a411184bb034a288462b41a5844613a418e8a29034a0abc350829d19460654628429d8c6612b48c58c7124be21cc438886b075209d4416882b10022084a5f85051592497c30887050d9a065414e895d0f3128a635f822309d212ec3d647459596150456241a5834a1d12510c19519491d160d3868320621d12509cae3032a2b2a3d6c7ad18b506960d284e9034e)) (q (ReplayFast.packedGroup 6 0x368a50dcda301a63a3c6bd8da301a2031c6d78e3910de055c1fd805d0d1e1a64279852090df0164711405d9b46016402e87970ad2158c70f479781a63a3a02ec68f0d3213b46d1805d01a201642338d7b1c21119e2b38e9c80bb1e5c2ab8da3018e034c70c83a30bea17f42f6843d1bd636dc745845f00ba031423391391c051e5e2c0858328150f262b483c888cf134470c857f01ea057c59983ab15ed0f269b0894e8573053c0cf40599c3a01646bd8d9c84bb119c9b241d98792215a02cce1d01ae01640628e1907461604343803d044e38d46f2822b1c62013404581d91cda421471e80ef0f2e286c701825d14ca38bc7218dcf1cee1dbc15c87c310de4e7c730929f2709286e1138e310ee248fc6e7425d81ae38d46f58e1d1bca076471e804d007a022c842822b1cda031434c85ff0d36380c19d810902ee097450d8e7684bb07fc01e868f0d3216042c1825d1bb6502c822815309d91e5e06b8e351c3a089c7188de503b238f40d1804d007a022c84280ef0456016402d80c50f2e1e6c3b68e431bd64adc71f82e91cee0de47304e439cda00f46238a651b82373c15c810e9c7f016c06282ed256d38e622d8e378b02160ca284e359af63872717c25d017535ee1fe8d7a9c570e541e34e27aa8a048a70ec0d51cad064e04887690f1e064a70cce7f0afe160ca064e0fa01e4e82705c17527f137fe24b8ff29bf708048554df99c0a05cc6e84ded9c0a05dc7384a65809e29926f3c3eb08fa43142844de581ae4e926edc5f50bfa117c05f4dd78afe16148d881c89b8f03d40af4dc5869a45126d8c0e3184d364e0fd82389b23505411c4d8f8c16549a455c133115522466e588909b1b11142a495869b131a3c2bf85810d0e124c2b485cb229a1c0a6bdc57f0b0219a488d4cbf9d26134c6f74c858ad230da638c6ab18e131be63784cf09a2379a637ce8309ae37b2632c1492425311e02780ff0d7530de0758c2782ae067a611c0e3033d2f8622684531d012f7e93680a097bb1a3c34c804f00a613ba5ecc04d23b12f3e218853c96ff054c1fd852694cb03dc8424a1b86360bb450d49558862366c29c494f8b02160c63247518a12242428646bb8b0a160c01e86ba83b307c412c81d88e4b0d5c9ad45898c264bea0a3c0f3028d06ee18187510375051e09d810e80d701ac7328589028e0b942c085850e4a2f7a3e2c65b20fe2e1a392c14706ba01ac2fa85ff0afe1604136826b050e26ac2e545898e4a051c1ae85810b0a16240ef8bcf172116260a3835d0f89051e6cd81470e4a16245bf833f00d61a3c34387030b0231ec2bf8c750bea17b464386110d56253c3358a65187a4cf44aa4a658afe31d464386ab0c222994627495592aa121424b8c4725b2219c28c8c5c929f15fc0a38c750d561844392858916fe0cfc347868700d61c0c1ff86e70b0231ec4a789530bea17f42c18c810b9e07845ec8bdd17c231bc2898c5d28161c5c22f88732a6e311a5f0ce571cca388c74780d5028211e48314bdd8b0231ec316857f18ea1844235931921d92f660a387250b122dfc1bb8e7c96ff1a3c343806b0e060ffc4aa857f0bfe17b42c090050722055c5bf8a670b9d2dfe2fa85ed0cd603ac96c45898e4a17d42ff85ed0b1231ac3358e4114cf07ec11b458998d639f41bb8147190a1c942fa85ed0cae19ac72081e114ce0cfc2bf8c750d4a253c4a9806b1cae39947118e9701aa05046cd8c870c2243b4439882d0b120fa48794a67867e16040a38c7b0d9215fc63a86a509ea1bac42f873f21da366c643472580d61c9414689aa8e4b0a346354147828e1c941ba8e7c93571a3c2bf85810d0e3d62392c1470e4a0d5c55f47258e4a299c4d5836915e1299e3e2872493570abc2ff872500d617b418c935b04da320c4d589171bf1281630686111b0926ae035902326de299c48bd51f14011f162fa85ff04da09aa392cd9b028e0cfc392857f17aa2f84355861106ae0d345bf8ba114161f1414b8725140a2f12136c5810b0a245a0a3c26d00d61a6c34389ab1bca051c6e682d8950f1e340c74147828e2afa4d5c06b1cba16042c282e91355051e2c08585028e26ae71a891783ea076a0a3c06b1cba0abc2bf858505d2379448b812b00f2051c0e48dc4922f0abc0358e5d01ee4d6c6e2426d84da1c9434d89ab122e451451c8c2b17e20d1450c4a3994720d1c1a08ccc94732a1c1a18a2c922f2f845bf8347141509b6392806b0d361a1c16b826d0d0e01ac34d82d7036e17fc6cd81c1122e4e3c19d8a0114722dca533cdfb1bae0ba46ff4a398afe0d1467d8cc4922f366c2bf858104e609f41468bd517c22f743089013147109b62c090390bea17fc026891704fa09b251cd4eb297d26ae2f693888e4b16042c2824103be390c51c872503a20d342c08241135601ac2ff869b0bda1a1c8028391067636449a08a7f14ce391c1258db094cf01ac34d85810d0e0d1c61182d703824e3a51cc72500d628e41ba837d051a3fc2392c7250b02161412081df17b2390a51cc69b24011c9614d85810afe1c9419f87d10f9642f485b88771216360c6cd8cbe8e4b01ac18c824114ce1a1c347806b0e4a1c0c1ff85810afe0a3488d47258b0209046138a390afe07446c186a5040a0a6c2f68687186e40146c886110e4a29fa61bc581184e090451c81d105360cfc3e890bd10ee) (ReplayFast.packedGroup 6 0x1b643d889900da0d741b28941127a406c660894280db01b400d88930cee24f44a5959522d119de03686772bca006a449c06d0cee006c3179499128119de35186ad132901b643d806d11f6238c357801b0c1a4b8c84895e510d6251c4a085cd0b6241ec4a28677075645d444948fb803625ec468893c91330fb4458487b80360fb429688fb120223e48b4886b0b9a21ea296c01b1132256c49d86ad0a59226600d860d06c6232c1a28899003618bc35694991125238e00d891b1246234635695e491970d8c47e487b971e23d2304c34d0469178623b8ff8803724fc497803d0082006c19f884e8037006c465887b0c7a18242f0861522ee1b4c4a048cb8d5e248a43dc6090bc20fb447986af0c3a185401e8041109a0a3487c88f904720a641018d808c1318742f0861507da00f4020860906c623cc1a192e1051a21ac11c8811203a080c446887b120d18261f6803d0082182442688f88c130d94468893a8bc3006c465893f12f600f40218c050bc2238c1b188d10c11238e1f688e291a300f4020884c8bc30fb42f08611120226342d7898f211e220485b890b1281178601e8043180a248435785e1231e23422f0c7130d8e178249fc01b1325178630e88370bc1232e465892f86ae23b247ec205172d23b601e8041109d232e01f804106ae252416a830d1195238e47e854f120d18264ac854f12bd178601e804312fe30146f2401b80361784304871311ab187441b48d187da00f4021959720f223ec31d8c0511f918261f6803d008223d44a5863d0d8e182483c8363109a24ea304c03d008621f439f9169127e24f22f0c01b129113c62d7890b139901b601f8041034a0d2c808401b807a010446884f1003601b44d88015109a257a036c06f00da0c5c1f6803d0086150c2a78db50bc2243c47988fd05ee122c6028fbf1d8a3f0420d88fa8bc31b4c356803d00820d942f082970536213448f44f191a21b4c35683ed121a26bc46a892e80371b9c46883ed0d5a1c4c2da88370c1213c4256871510d6173484a88f3052e006a278c6ad07da241c27889ac80370fb400d86d30e0e21c48e58ddb0a9e153447688e3130e26a4ace89cc91db0fb400d8985134e56744e548e38b7a16d44e048d586ca0a5c2f048d19b5e232e0d2803f007a0104465801506ae4044427896c919700f40208b6906ae213a1f6c3ed007a010464143ed87da234446a43ed91c623b44ab88cb0e2600fc02183ed0a2614ecacd48d191da150c46848cb9196239a6e5c041008618842cc4d458c5e196a600c6191a4d26f602080431b95255e4ab88e30082010c6e5898c92af255c8c588cb1331259e0ba81731d65255e43585cd11da250472f8993171e351249fcc051286153c49f494f931a25140ca896691c7238c476894f1bae256c00a8940929f375c4ab833f129d255e60088e30d4600f402089bd0416397c13e896d04722e1c314862310e6255ca9f8966937b23b460088e30d461b1c383803d008200541058e5f129e09f44a4835704722e1c48d862310e621c414c8945105a26f2641c20b0c52320a600c8cb180135166eb895a980326644ef8d45238e3004037806d062e24d401f8ddd1e4537ae137906704d137964c3854f1361377e30b85989bb715dc86c48eda26a23b26ebc34d129d232e1ad88ca9b971ae48cf4daf807e01047264d9d9d5a3c5c0ba8f0c9a8b25340ca89729a13251430f894c997f1b2487b4c01929a24d417b89de97b30db49fb49298d6244c2490c9210a9e24a2532d03d1ff9253e13e950c8c3f1af430f48cb8416189c9cd43ed91a2153446543b987da0ee2437c035008a4dc23edc24b04f11e5e83391ef03ad119e066942a879348ec0d293da852704d49b642139a8a063a084c6d723c9027e309933880bb21bc04f8467018a21bc613809f1af621bc02e8109018a17b42ff82370d361a1c15c82d91bad017604f9361129e084c70c886f00ba08ac7298e931d0a032c65f8dbb27d6106414984bf1ba2053c1ab811e852738646858d090a821f6a109cd9b013e2f3c02e410990de055404f805d007a03142ff85ed0212084c9c58119133e08dc00f802503fa40d405642138d1e21bc04f81090d3215a41e484ef0d1e17d4397806b0ad2286c5c44109818a488a04fc86f00ba0a4c53282130f2e1a642ff869b013e0424599c37b07020cd40b54a659c320e8c2fe85ed08724fac74680cd1b7529260ab8565033d0f666cd853a84270a4c437805d1c320e8c34785f50d321a6c3438213044e0b6c1ec856509da1cbc03583831b96427c601854d1801286e70c83a3213d0f66109886f0a6e17b434383832009084e149886f00ba00f406286990d361614026808b013e04246cd9269017614dc34785f50bfa17b42c085830aca05ac109845f07b201f41a6938e852721bc34d868705264de4986805d10de0a4c50d80c5004a366c2f685fd1c320e8c05684390d1e17d42bf85810d0e089c29b85650e761c0c2e54a1b829e1a6c343809f02361614113838305ad0a4e437805d0526027c3cbc3850b0b4e446d780cd1c9d0a4e9c5886f00ba03142ff802507020e14434409f807a16142c18bd880bb368c068805d14361e5c9b0894f14ca392c6ef80d11ca2134c02c8e11018a0ae406880c71b5e031470c83a31b920a4c5248179013e37f43ed8445227129966bd87978f2e))) (q (q (ReplayFast.packedGroup 6 0x1fa0b3c71102d5005e1bb837d06f6105c806894305aa1a4c15391cf02ae07ec2e3861d037e005c0b341bf8036018c0718171037d105e07c816906fa0ddc046861d01f249cc11d409b8136105a42ed497123621724c3c70f2b492616289856a92ff4834802497b826e048a4bbc6b117850a7e01c829e80e30fac03849738e123142293c1570a4d1c760a0871c852703d4149496f854638ea4b6c7091719257e34a83c892b71c446884467808a119a4acc149033d255e3958d8c92a30ff46c4494f8bf229ba4a6c6af1a05131e35884c68fdf184c3f7494b8d463882177c35f05dd24ae35a892a92931ab48cc410f8266043a16dc0f305b5224e0708892928f0f84715414782e6051a1a8c2a306a1078e0f1942c874312d41d046c186da1b024a2c0c71a7924361b6890c928706948d44941834a464216bc1a505ad0b760d282dc85b3069416c46c3834a1b0a49fc1a5250924f6146834d297924ee0d28a36926b069450a429f85320a7a132c65304c924c601794d0925f353c827492d8dca3182295c7050a55176e0d285da92570a6485c49238d6a4882490c6af2929247e3848df492371aa497b49158d4a4bb2489c51d25a9243e0d29000921b082c5f2490780360ffc0ff90d092034f242ae90d7032123f60f68cf0821f03c408748fb834a4ee247cc41b108923d609980f109ae22949c040718ab201c2193c345064d23ce5d8912a91db1adc0328053009e01a4341868918d1239e2f585f108c51f6e0f291470fb5238e00a88c291bf26fc4dc8541131123564db84850c36103432285830b023864a0583a308c630149a182811c01230600d89b703fe1214322840d204a117ca3180df07e6411434386990d1e2ee428c903309d922ee2da9038916b054c9c988b50dbe148245ac15325350b6e0bd93a28183069416d40bd803640aa04ad101018202f4252849f012a191ca3348b1888a3634ac38541169522b600d8d4c9153135c6d34527a13a149a452c7610fce02cc00783c6913304f415b82fe9127116c05e488788320e4c1db4883824654a41b3487b80365154100918290db006c0cd829090b31a8c3568d16909b1a8c357886c8aa315445974845819e382a1e4c153079120de36584fd29811ef613e91ef04d24194a3a472d9e5205fc7634351834a0d4416b471d82ea03f2304c139026e3f0a2eacb57159a0d8457244c982720492261c4c90ce2130a1f6c627046a08ec0d6c1ad03910ca600d91168407006c8144071827e13443a8890510ad01be00d804f1b59010e17393a080831ab489f94d4807f17ac2fd823c807b45f4574401b803600fc01e8041008601c48d0835705aa213c18694b68067284485a8ffe8037006c01990bf040601bc03883290b9d00ce1f688b1116a22ec14b801b06d60d742ea803311ce22d430688c10d5e0d0c609432980de01c44de85d28037006c45a820313b21c74435901d0066006c4f086af07da2454319925f0c1225dc14c8343040a0ca449688ac8e3b006c10189d90066278445a86af1a0622b2304c273007a010430446778c1a187e1af94a48bab080c46f44f1895e14ba101c61f11da0d34101867711da0cfc01985d5052e13c4354871d0e5a2662278c3ed121e25bc4e18a1121aa13c2396c6af052e0bdc366871d07da26344ad89010b5e0d7c3de898e8e3b1b3401990fb07da06544a788f912be16bc57484ad23c9175600d89451a12252c4a8893b1286185c2d795650d5e0a644a089470d0612b4364873106ba3ada101c5d504061cb433b88ed003625dc10282990066006c4f086110d660cfc38e472d87da23d2101c6770d66161c476833f0066006c1f6803d008201bc03882970e5a245448988f90c22187414682390ba2080c85f835d1b011cb633b8033003617544f089770c2224aca5245d58b0e175233bc03d0082246c30f8931109a247c0ca89228c3f2354019c35b00661adc90845e9840a28a2296c1d1144100ce019861f0a59175603780710a5a428c37085d08a5b01bc03885d480db1c242f44033851a19da00dc01b02c214b4019893106b6189c9cd820f12de01b41a088a480db01b400d81610a5a0d6c313939b041e25bc1b1861f138620dc5b4860b2a1a09cc01989310c7a216497287ca8a5b01bc41b80710036187c37385d48067532400dc01b106e275c443806d0c7a00fc0198043108a09cc13a82772a1a0cfc1a68357115225cc49a8363040a14b4441829910f61cb44ef866d0f6626f44e28999021a42e47978f2b07520ddc8038f18911b05e47b04845803620dc4eb888d137a27143058893108a3512446c01b13be006c41b89d700da22644e2888d25e1226641b801b13ae01b402080430c4646842cc89350d4249044a64893803601b45e5894c911b0d944a6487b8532499241bc03d0082213c00d835b0c3a21ec41b89de90f7006c01e80410a5a21344b9452d8d8e0cfc036801b24ca0a641ab893480db01b41f6801b2992244a036c01b07da244c479852d121a1864036887b111901b61f688f3007e224c480806d1e51224e1f6801b06b6244a43dc3ed067e0d049cd820f11f119de1ad950c8a5b0fb400d89130c3e195c03780710baa058635b920e80db0434446401b8cee01b443d801b07da14b447c816111e914b633b852c90f71a8435686ab1b96263233bc06d007a0104107834d268d) (ReplayFast.packedGroup 6 0x4ec0c74d11819603447504bdf97be4fb2684c0f1024d2a1e059875b150d340e07384a6937f03d44df4cff90ae48a49444cf182ae4ff2674c44b284e4b1c4a3446d81a61cf43a5875b0eaa4fb423680a2858b0694162869e99bf3e5c0f28fa685ff07c40eb404382660b9c02193f105fd28fe66d891b0a8632acace8a97163e2b2c51f8b4299b736d4590485b8a1e060c42d48f58af221723acc17b02fa3aaa287cebf1b390036125800c8027114c47a400b8a1e12fc00580130eb1335e1f1844911e933167fc8ed308363fb2660ceeb08963eba659c44d08923be2641c1eb03da3e2a446c88d1d852a0e00a8a82990307444a54c758b960fcc2d2934a98d30fd42534c61861a0e2a628c9e306be279a208c41120a530f60aa80eb115930a610586238afe188c3034a71a03a173414d836114e1304e84390948df303e4912401b809a006a1cdc3f70df21bfc0d7839b0d3d044e09b80f1056a044a137c0f507d6371c48488a68133024c04c826e97cb10d493a425d89a60974a42459581da19a41fe84a087f306ac12d805107f2165410e841127a92f2e07f814a97874b2c9954bb989a603c46744bb182ae14825d6d28103ea0a925cbcad305ee2da25c6c4ad12512e0e0ae8aea94df05745654917922e2bc20c4cf231e323c4c7598f1d1e0e05d40c44a5d93ea357c57249df8dde277c5ab455f9efa3f142af8fc094b3037406f838e946f0d8c5c14a2980a207d403f4a218a822b72084c2970211287e1dc95a1077d287631786d30cbe41f483d48fd828223f248dc557123528568908534891b18cc318862d17591226246848900fd27862f885eb009a014c23446b18d621ad461049dfab6a2cfa4ecca6b237e29624ebd44f139b26cc2a88b0c936715342a78b0a92e31ac42c5496f861a4bd416a83c9239d25ae26888a68ddf25ac3778b4a92d7151c2a18b2e92cb15742ad8ff692af2a9c1b28a8892730d84552493386c60d7c56c47d9840a54d2359c7d90a92151c58543238d660a643098bd30756209c97d901d0bce0c8a48dc9570a862c3248ac3e121e5235603e80790a41230650f8543143920d646088d51cf5205635783430799200e79b923b1ff51fbe1b189208f6706740cd89b8899b1b2c41a882123f6167426686ea8e4f18e4acc423da99208f44318abe8ddf14fc59e458d8d4a207c410858b0dda06dc17982d6847b0d3c816823c857b0bdc36686ee847b0584431823d1a5208f4431858d19ae361c63a82f7052e1aa46b38627041e0d3c91a8a7b02b6462408694f3036e20543db82bc8b1b218c11e8d8718ea1b3414b86a91ace1c24313820f0e1a1ee46948d77121229ec2568541021a33fc26290510ffa53d46c1423d855e08f42c688630f7232ac691458d90c6337c4318d73080a189c107834f1a6e44444018c29098d08f6431834f0b1a08f439387b319011c9e11e81b710c6289c359860b0b1620bc4028c4f10c6319c35984ad021a131c2628915187908f64318a2718ce1acc313820f069e24f4844823d190209cc13e809d189e182c5c884ad021a1fbc3198c3d0f722424262865b1056200a2c6c6b30aee0abc43189330e1216340db893d0e4e34cc73184ad12361ff426384c519b624563dc89088e4f1c9c34592168e4f42241398627069e083c11e886300d61c3419d91890e4e4afc31593028b1b1b3417b891510c6163449c893d1a6524e6431834f1a661ece39194b9127d1636499870905ee0a5c3598577055e218c1a784ad1236209c3d9858d057a04347318a3d2b8214c4aea8a2f1a4524ce4318b4a924f1c24838491d80f646aa060c1fb04020302473c8e70cd50eee2de8cc487370e6c1dd41fd83fa07e411a42a585ae0a940eb491981e24e8a482c42d076d229e09c850d120a132244ac0d3281d1d669fd841b0eb102c62bf86b90d3d00461a5896e801b0794008875f0162002c0068e26911f054c9fe4829889a02d23dcc34f21051e1e0a293b4864f0574193467382160bcc16c4671a01e4fb22d4c3fd094d0afe2d4903883130ba41494039869a058419f8039006e0d5c3388189112a2474357867322d621c43db8939057d19ce308860d12ca16f44b5418982c20d5c338833f0312223c35795610ce506260b083570ce20cfc01c8037031205743c389270d5e1ee23c3c299053624620c4c035006e06243c387850f161edc80e88770ce647cc41489188ce30cfc01a8039006e229c4b88933053227340c487870f6e0afc33889b2939b05744d946738d5e19ca49cc2971271272e36d870293871ab44e1917325c519fe01c80370cfd271614b91cc931b1ae428986df0e06170c2e28315138a014c4c681be938b1b7c28990e8931b26348a9486d8c2e122c83485bf10da4c041484673807200dc1a195cc8ce319cc3388035006e05740c4935f0f09270e256953a8cff20043db953b0cfe0afa4e0c36b0e65107e01a803b0c2a107a4dfc13705ce25ec9f8904a937b0ba4915401b8036382247bc01b11ed26e600d8d649363006c65949af80362972104c01b04110f4600d83d0935b006cab449a9803640d24d3c01b21b5266600d90cc932b006ca324993803651aa0b6c01b02d9263e00d91e28507006c141498d8036453a4c4c01b223123fe00d88fe8523006c14844178036424a208c01b082106fe00d90448063006c018407f8036)) (q (ReplayFast.packedGroup 6 0x1b7c1e486571cba145c9538d7c9cff55dc7154e678dfe399a73bc1751b3d291e523816a8e3b05ac38e4e6f95f22c1c2a18afa9ccf14646954e2b93e627d42a18a00831f38d47c48f371ee2382c74a80f318fe063c0a6878d25d23d5a705c0d501ae3ec2688c04b1c151d4e2fb860108d11c6e38d86ad2b751c766888f711f123cdc7e38ed3281e1d4c38e448d9c5611342464e5d87f6393e07584a49c970fdca1b47639e0211347fc40b5819602d43b182788ce33b4c79b8f011eae19c442b4e219f563d0c1738fa69afb55dc5214a6381c2399a523c71123d1000e0019364948b1dd48699580948729145318a470a86290a531c5410a9229aa522ca75148a153c531443baa0a4a8c2f7843a8f7f07b43df4d7787fe1bdc292475781a61d5a659c6532b8651fa530cff91e6e3c047fa8fb71eae032c66b4825904a162a520cd771ee607ac7bc496794822984535854b148d2436934939d27d61034620472d8b0616042fe85f51af91bcea3981968a4f17ac2f9826a891b3b5c75281791dbd10e601381b110d110de7c48ed302ea3dc212ad3672575008e011896683133a2c7f74103861a0e42011c2850e1e008c36d85f50791008e4b381030872123421b8023084e09548ed8375078a149c28e851b06f20dac0c44527820610e4246802323b60dd421b83c50a6d12364b380230206123428e851b1c9d0626113898905aa0622246c2850bd6040c21c802304560f1429c44398872259a12ad13304aa5132011c02312cd0f1635b90048047410c08186db050a17d4387865708720f14011808d1ced0f162188eaa804740dc8be9043091a476c0b0836b004627e44f889ef13da278c4ff89e913ce1b541e284ab0d5a1c1414d81d127a5008e8ed836b02c245f4821810324d2008c379835d0e020e4419f8e21196638ea21cd04323b6008c39641898312230a011c02306fa1cd42fc85eb23b64f8408181570a4e1594486949d0871243670b89068047195c4868e5d050a17e42f586570206410c72591db06ee038c0ab819f0aca10e4a3a928d03f6008c11f4e5d82060a148ed837701c6055c70b819f11fe07eca3a4d4b9966352a725c3fb0ad24a9a69ec0cd01b23baa006ce7f001933c61b5834d2359076e3418732820745f4081865703b5259e32b890da2fa076a396c36b02d638d4725444181a2034c7d9422d8e5a3dfa0b8d0dd12ce39747894103a086040c8ed837506d6195c1428e83045a05ac2878e4a82070a14501865720860a147418441020608b40b84189917e23a44598677116d05c68ed836b02c20a142fd85eb206e410c11c9065251a00a40b880c306e6062448644418bf217ac220843d0ac633c2688cd111a7933c68108e6682071b6c387814d025a00b408181011cdd08b62fc85eb1d624084678822c9d6315942b492a29d5f10140204ead830606047594eab8ac61272751c1610a753a0e8ed910d1d053a8609d81351e0d3a5609d81411e453a2e2298efa9c4338845624e8382c214ec8218e4b1d033dc479b81791da539fe7aa8fa305d23f0273dc99305b90ee61dc93d508c539de37d94d89cdf02c4a734e6d82fe3b0a735cf851d9e05fc79a4e5f93fa27bc4f3819513d12436486834d06ae397a734c17303023d92112c629044a181a732c133027a3d1a731c62d0c662a726d4d08d1b51397e4f289e913ce27fc33b89e28313062471c8d1181aa34420c4c1891cbe433a730c17902f63b1a72fc18902e639760bf8eba888317ac220400d9f663e8c7e08f551dfa032c09b800c9caf0bb41748fbc9ca73d447a082e51e8d394618682d69c9f385c4c44e4d9f123f7c0bb8f708653039419445e193d617844fa4e4b93da27cc2a589f09c930fec2534e478cae16042bf8e949c87058429e4e3f81be0ca271ec9e313d2279c4ff861f13c9373e9bf8dce9c773e1479a81731ed938e67178f7a90b7216c7c44e359e6e3e240b98f709c6316ec03f4e2f9e4205cc7b04e2b9e663b340bc8f6a9c4f1034299443b88764ad420683f7125e0e5c22f4df5826e37d2710cb1916122c2caa78adc9c3b05ac2874e0b808e3d4a704c5ed0bfa10e2701c99305b11b2e36586cd0d923152700d29708c937d6174800c80f301f403c41db87fe174c03cc0790a4900be01781da845b399c21e421f845a087a42dceb91e2205d4758475993d227941a189fe8a1f216c28787591d6a3c22628cc5113d1379601381c89bbb088411786069baf17b42ff823a9acb510c0564d458be246da501c5eb2b7d2146354885114051bd66a28d648de70fc41ed409182e60242328d0bf0ca2578a336c6f30cda1bd26c1c5770af2360a6e5c60b0d4a4baca604dc79e8a3ee41768f94846708cca1940919a46417c0484daf8c1a4c643578b868f7f05043df4dad806e00ec01a8eae9b3b07b40f48f1a9acb359478181371e2936360ac81f9062d362617382929b0f2c6456e83431559360606b8047026a50aca0f4d67808e359a6a2c13b1a8935de0f481ed1ee9359e02480451db5310e3198c429acb04f409d81331e751d5e3b68757281d23e67b08ec311f23eb26afc93917211d9e3b3876d0eb61d5c9f6846f2869353e77594271f5d353620b901e9a7b34f477180c71d7935160a081351e09036e02680db00fd34f606780c91d451f1630686a30f8934a687686ab249910b621693ca9a47) (q (ReplayFast.packedGroup 6 0x9ea3c5c07b14f91d0e10680308e833e242ad8ffa8de730e4699466196e22bc456c819516590eee1dd8a848b432a4c5458195151915862f885f90cd50b361668aee866719142428333136d15265b48a2b1506288a231d05501aa1bca125ced904963c721ddca57145a0654513409581c20252192c3e307ce3faa191c64508d10bbe17b82ee84ff1aa43538c0c8157186c13f403982c200e429b8e9c807302ac01c85190a2e0c941914333a8c2118a192c8d705210c8e055818f16a10c16026805308c10bae28c8517131102ae17586df01561cc41ba8038815702ac175c2eb051a00e2175c18f0a2e146401c8cb513ba262213fc4430cd509ee187807e807300e436f90a3007202ae0c78b51223e2c542a08b4480730d341ab80ab06661b7c192868d07920cfc01c827b0b7a14640b0853d0e0209fc79b8fc7060a0c8c5bc82eb17690c8e1b188cb124218545f9430597d6326c175c2b719f509ee0b085191a4226744dc828f077500e61928161015614f419986df0d1a0f2428c8517031e0cfc2de945d04fe0c8c01c827b060a1524147856117460bac5e345618d5a0d8c5e0856119a6456467b45618c220baca528bf48a9316f42e489b913760bac4be4305946a0bac536427b99120bac65b40398d5a1c042da86e7067e13d48ff8fb71fda3cdc7e3887310ea00e409e81ed216e1d0c2a483cd060a1f043d7827b20aa03642b0454991862ba44dc85df10aa031448a43238b7a51740b0853d0dbe1a341e483230a9109fe2da8647041643fc13f89b88a9329cc66a8c1d0b4235d2191c1610646531c3228cf2864716f4522846b0646146433086fb0c3a1a342a4828f1372150c4da45498a7a1b7c1e48517110a4f5ca38885a864728ec50b8a7914120d8c19143bb8a923392055c357064a26dc19985190156235c2a488c686670d341ab878b02c21b7c192868d0792146428b833f0b6a200c457853d0b7a360c1dd8ca11342303c66889b90c2a1d04147827f10d6339c1998bbc877713d41dd85b50b7a1c044c0827f1392237c5fd82eb1841237e08688df1e3d09fe30e864704fe42924e4cba505d62f5246fc8df06ba093452c8ed6930316f42e489b913920bac4c043bb991e2fc43a0810d10e2200426183ab077522be28c88af0649237ea52861116bd22be4db88df0155200e30e851914ae28b450c88af100628f2055c61d0b7a26e424b80ab298e110c2fd93b3047122be2de82eb14f5200e45785bd137229ec24b8611214a289c30f8a0a8f170d5c0b084f51a721e2a192c34d06491e1614b8922864b0d5c3c2818f067e48ec192880318122f9c64e480382c21ab464888030d5a0f346258a2299232fbc5158c4b821a14dc79b4be78d5e0f346254803879a2f9a3c5c53710050c960b0818f06491e160c78b6c830f0a640c387850f16407443b8c90996b150c5a24a458a8632d2036c577040a01b20bfc17f1e45063e1ad818e89cb013471f425f84be40fa21dc2e71e45063e0c78e7f223e0e0c272843b045614f4769853d1f12362c7158e6f148a2c8459f8175149910ee73f818f09ca08ac29b843a9cff063c1ba8e7e9d4b183484092f29cff4c944584d578c1a516c97944e78d6e14a2272c4e709ca0d3c0b544e589ce14dc32b818f07f613941c1822b223e4f7473f44e79aae195c0c783fb09ca0e0c752815309cd3a960c783fb1aae0e0c4c4822b086e222a273d11f09cd3a86317862d16cd3a2e49c836515193a0e7798249049a3ba2736cf2b1d9205e47b3488d911a3c82733c087120105fe0bf8ec49cbb39b47904e0b8aba064220bc4172a5935f63b9878d1c35063e0c78d5786b614da694c857114a1de2530cf3102fe3b2a52ac1610a6d084e1098124948f03d49b24a2194422b8a46dc8ef0bbe236a522d0f516e50896562854915b1063e74e8225031e13ce1ff941a831f08940c78c7f02b229120c7c4cb044a13cc63f815302b2063a522d1a7071d13ce11284f318fd17861a6816a89e705641c781530cae295488f84f289cf38d4715447981fe4892112c2250df6146474f8d2a844b1b7c11284790e020e3c28c819f01c603742658e9f0792139c37d8a4709b62982273c4e71d021782273c41909ce3b4c5228f0089cf3cdc42b8f5688f30ddc1b982250a321b7c26586fb1f123a7c7e38e0b1ff23edc1e484e71d4207b479b8f57006e011c42b87790ee642a43c68479032d34564fe8a0113d200544f348b19162561c48dc91b1635342606481909203035c4804d038e12558a636c6111a5124e61af893890530334414467f8d6a19fa525c60d149515462a78550913307ac44c4a6382664b0212ac0e304a924160998d088827053c611440f87ea24121d9c40f07650d4e32283528743104c1d047db80921f6a4d6d13b1aad14163538504932f00dc68a495f8d4a265a49dc6c9127506ee0f581ba8e3b1abc636449d8dca26b2112ce9d0a32145c24e911f044a013c4af80e1017a1c724afc22509c2127488f85190ea6399c38ecdcd223a0e3c279ce2b234e38d2112c49d223e1b7c28c911d044a116c279869512be4b2473f4225893a1b7c28b84cb04490cb6196838e844b111432b8e9f1eae0f2479b867110ae413468184250ef23fb411287e708b2251c7fa449d8cae127420c8e5d0a2e4a9c53186df1afa1c3c399837306d60f2438e4d7d9d3e) (ReplayFast.packedGroup 6 0x5ba65dc01f00ca0462614c0e5185232ea6f1c0e7086232ea50cc909143100660a88309003137666f18e13026e37626f1c1350282378a6fec6431b05169e2d385ca9bf3320c9da4df5a452298a354c6a30d51375672982e71a1d0b361668b72981b190c6064cdf96d213f459b4bb395a62ecc5754a35946a337a6e4c6f913011e9e50182351a8a1e9c0e44dc795aa13f45644dbd9b7a1b343698b709b7b2b543638ad89b2b36546cc8e15030a370a6cecdbd1c3d0826013801d004a08441044d9187de2212679cf9f1cae3d4266ac0292a0d29b65368cf319aa3c6203ed4c70c824aba03dc07b00fa0c5a1b1c97d06c6200a5cbcb971571221621888849b074ab43354ce1868e0d14554436386c60c7c1a38aa890f321e467045d18c821742055c0ab298d044e3b48112948329040f68d9d03d205cc7ae4d759aea2bb2602c18f00450cce602840d205e0cca5f3cd0d17cd35d60ae8b469ae7038c9114d719b9238440b98dfc9abf2594330836506c62b026aacb6915a62db400a8aea90f71b7c27584ed00a655f443d4d35a8960c5a699c5591fb5023e6cd862728ea023a690d02d07d932463668c909a2f00dc01d8f2e878b1b7c35b83c500721c0a687c2ed1f2d3436686905b1eb534360bb81831d7505d67be8f6302ea3b120bfcd0d02fe08ac7dd417f82fe3df2686cf7d03023c8a682d3eb045226dc05f4cfda8ee339264fcc9f1b8e3d241748f9899ef06fc4304cf39cd205ec7ad4ce5845a3ab476081851e313376115817099ab05dc7894cd39e6e3dc40bd8fde996f32dc7d94cd19baa38340b98e2499933a0c7d58f93049e3baa055c6410be602aa65bcfaf1dd63eb46748f608be717cc7224cb18c8a35c433540ab8c3a36440554a579eae3e947e38fb714ae3c0264ec0e51939327e6e382e705ca3cfa64ecc2929d9326e2d581de992f1ddc264479783e61e5a618c4ed191e1a744c7449d8dbe30c210dc21b093932463648c7a84671c4411994ba887345bc940843884674d6c11940038006065a647c6830d1213b2646c0cd0fa7113492447a38f461f4a644c4df1d11000e023878d0f221dcc001874a83130624224844d1ded30ae0708c2a98f351d47004c6d8de611c4239c473192930ae22d8c2a98c74a0483287c6989b146428b807e989716e47184c499b2e38525cecb9d24012ede0d58438973b06bca5d4b8b973a2edc0ca8b8a988b3e6c7e8824f1ddd30e61f582ac9863047c08e923b025114361f5850c98570fbc25247db87d2032c3ed4c2984424afa610c14f228530760ac8520983701dc0564beb8d92247a354d2e320fe292a15ec6a9057921de43b8a1096ef2fac658421f8c8a1034386932d1b36087c4db480390060d1c1a28b76981f52e40e4483f899e135c7a648258c162092368c6d1107d303630b866a98131a8c97145d990ea1abc8b585d9108110fe249861b087d2fee0a98d76950b15dc5424bf586b61ce25f9cc4d1ae52fc668b801518912fae00a8c62907f1b1c3698c588cdf15dc41f452f8cde14ba5f3cf7f1d8e05d47b247ad9aaa1eb4686427b834a09ea522cdcd02e1287e7698fdf030a3cda3e7c64519764fac52243998732287a375c6a30dd509ee13d87028cfb0d5c4c481028cf71f3c97e46758d5a1a8c64f45e589562a12297c67b0cea19f42f2852e950b1c2c14c86b524a51e960ca8b9088e734146228ce6888f0d1454242078af21c1430686a30d922e1c3e2887310e242dc41588212a82167432c951b0dd607941e18473088e05143a4883d055a1e941028207032a074a5efcfd709a23d2a428c29910a12f5e3698bd6972b0d14306907b119621f439f8b9497b721ac40888710e0a12bc9134bd785360d141b08a7194e2524461842b190421aa430582b11bb51fde3fb954297ab30148178352978f2f1c4a544cdaa360b8c2664bc799fa546a5e0c7f70cb12ed634987028fe303343f89248974b3f742688f4e8bcb1c2c2f24ba3895e4bf25cfc4ab251d2df635786ab18352a1e3178dae950b2f048ac4a838d464c9c90e4a7d8db20a6c4294a7b9bf2387a53cce1f1cee3812539cdc11c2929b67948f7f02e63d9252cd0ef1ef51c7e1a2860d0e3d21de85e887725e526064c08fde94af032c6fa4a458c02119251eca550a3d26fe7f48f571f8e3edc4df8f709477031ca0c4a3583ce07b47c94a2b96922b8c1a18ab2897b4bcc8ff8b26889f12f4280844e858b375c1628234897b12f469a4a2380f601cc2524a19993e13f464b49658b422a822e0c9650b812496614820b124925964b28a188b8325947c345bf8b8216fc03f43a9875231b2334c3f529c9199e04280871d4d198e88086670cc651822d4c0ed0cd216a250cc5591f09285e173897a9417020c5ef4a09841e35b21c3c71106d209f48a28387046a35145018c29035d277626783e50a19272686b924893770a5416c49b59ff63d5c2698ff4909f2f6c1a28c33173a0d9466441ad851a1874427823b03fa06b24d0cfdf133b3e240c18ed293033e240c08f368de71bcc5b445d793c6175c500497d94722fc41a28c2a9243039c93a491581922a1a46fcd5f15190c7658e831d167122be8e78693201921e6646887919b90c7e18f8aee90b72ba463c884b17ad200e5048b7d173d0b361668b6e8f5f2b7c57383ab15b513a62748d0f09fa13dc69b427b8622)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c245d48b16874b1a2c5da4197826a065a00cc019214d0e1e2ab84e886e705cc503427f860a105a13cc0c7141509b61a6838684bb1b1c6484239869a2822119c6a304fd0546210866880d728fc4ef4045808a11b202ec3fb1359016606a87be80173a7402e8d9b0016016472081fb02a201ac5e7406fa55e0e42035c06b00bb35ec02e406b8bea01ac39d83d880d7002c635405d801617d42bf8581298e172a02cc00b0bea15fc2f685810cd6172a005c059001601bc00f92bb00ba1a6c2bf806b201a2744448406f8466002c037815701d60fec03f80590bda17fc1018a6684673a74037800b120e01bc005856502ae17d42f6866b1fe6067a037c6870d1e1c0c035c00b070a1e8402cc23307fe3a7401c800b02ae1594290400b80160164037869b00d60b5c11385ff1ada26aa035c05900de26ac0059395218501660058391061a002c9b583ca8017002c74e40398a2600e2005c00b00b205842b1853680b3002c03783ff00d638641d185fd0bda08ac21e805902c238641d185fd0bda08ac21e853880b326ac005805d1c3215fc28e8059052101ae00583ff0bea17b4335874d00d60f120a8c5ff0bda08e2037c701001501ae00585f500ba1a3c289872f0e5a259a005ce9d02c214dc839800b062a01742bf85ed0b020ff46bd8201229a41a424d89a71c6e01bc5ee8c6f113d0166450889d0756225a005c6870d1e1c0c0058151061a047a005c557001617d42bf85ed0b0209746238059044e19ac035914c80b308cc2ab869b05ba016212ec6e70aae388c70c89371d2d002e70c8e9707d201743738e191d2e3a3c6e9800b1b45016602e86e71c3200ec1d1857f1d2e427c7118e331ba60fa409f8a0f1136293c02c81b9218d08ce34786870bea1c0c02e837313a652d44ed85d71cf901ae1f983df00ba1b9c70c83a31d2e427c7438dd3177237ca02ec23300d6055c02e91f900ba08cc035826d1b62375a035c233074a13b412e84ed074a01ac119805d12aa4f7413c44ed874a08cc0a9806b07f601741e2c0390a410e96035826d1b2a29cca3b8e711c3e06046e8426d8466017401c85f5050a277a12ed3dd189101ae119805d0e020ffc03581530a420974119406b846617d4142806b00ba0e946ca803904d90e9611985f5050a01ac1ff870100ba1a3c34c869b04da00e4677851914e60b64194808d26b63662136c72d0d65097602e85ed078a00e4700853704f108ce34786870e06097483982330aa209b4624823300ba1a3c2fa8687050a1c0c164849d13bd09b6119826d19761dc2136c68f0d0e1c0c1d2823302a209b4954823300ba373434c868f09da16042c1940b18de2cc22a8c30d20910e96119899f04f337b470f426d8862039c70b88ac84671a3c34387030466097612e807700c603ac47b425d80ba1a3c34392230e0508ce02e8e190d1e1a6413682331b3a3a4c62384ed1ba2387c6f784bf0ab61344685423382c215fc34786870b021c0c12e83fd229a08046bd805d0a7a26dc6ff823284bb097402e8e19074617f42f6843d1c850976136805d0d1e1a642c0858312aa311c276940b0d321a3c62384ed255238641d185f50bfa15fc671845f18de49a46a489a51a1633ac1d286bb17c203bc6db8db31b4a09746dc426d80ba295453d405d9c3217d42ab805d04da09e4289851d27ba046401285850aca15a4142872d00d6569c6cf8e8d1c0a15446dd83e708361fc22c2c26d04f24f7402e8e19074617f42f68a790ac610f4751427984f209b434785f50afe17b42c08687050a1c0c1fe806b1af608040a8914d20d2126c4d394531c6e01bc63789a3130509e62b9826d0d0e1a3c381938b00ba17fc2f68385047109b674e816100ba09b42b18e19074617f42f6827884db09b40b08e19074601742fe85ed0ace09e621e853a84db15cc347857f0bda1604343870307fa35ec100914d20d2126c119d4531c6e01bc63786870d1e1c0c05e8a1b1315017670c83a30bfa254428e805d02320094119826d01c615a46b2426d92a2147402e8cbb2476146c33e42338d1e254428985f50ac61cbc39689cd00d5017602e895104da29ec28d851d0ae224844e389a9065205ac2fa85fd0d3617b4119426d8bfa01742c0858312a2144c6bc851b0a3a38641d180e30ad238246b28e1727d600941948dbb1d1a374474294db0b0a0f9c0098dee80bb2544289851b0a3a1a3c2fa85fd0d3617b42b1872f0e5a01ac02e816b138e0ca49558cd91c8e08ce060834d046501764a885130ac61a3c2fa872f00d6155c1ec872d24d2154470c85651b9e0f9c20c8a730a36147401d870100ba013c1948d710b0a09b41188a4108fa36aca7187f90f6209e474a8da880bb25442b28a7307b21c0428985810b0635e42b1868f0bea1cbc03585570e5a154470c8dcf07ce106428d851d007601749b18dd9118e538c1948725148235c24a8cd97011a38641d185fd1666370407195cf12a235926e0c56f16671a3c6cb85ff0d361a1c6e08b330e0537066cb94770ae5365e34785ff0bda1a1c3818d9707020e148e790b09b2f15cc6cb843107b136662fa85ff0bda19ac7f9886894e729cc6e08df702f6370a6cbc68f0bea15fc2c086870aea1c0c1fe82011af6039c8a6873b1c2e415c53d4c499b2e31246cc817d1bed3806347868727ba53fc38144a780d2018c253416f81fe) (ReplayFast.packedGroup 6 0x27b44f589e713c61c142bc8637040a185420190270a5912ce24e8129000644d48be84b313fe27e44f389fb13fa32044f144b3a3a227fc4f389fb13d2278c33b89e48137422c04d449d99e2000a24ac83f17bd12465778b6f1656065456b442f95822ba42668aec825304a4001913522fa33c45a48aa315de2d9410490fd15ad04a60948573000644d4217849125fe208c99f849306ba12543518523093a12cc2038af715c22a541a2815d0a5e4562291cb0d15f22b8c2238a9689671254351854b093b2bcc56e8a910c2a449224acb17168e152c59c4491a2fa14ec2488431093a4c946788494893b45f41b5816b093a1b8c522957a893b45f424ac68f0d32152c18e442f8ae6000c8be9493050a17ac2fd853b092a124421880bd13961ae42e7911b1b2504a62b9800327c6447c8be913506d604a45a48209085e35445df8ca921fa316a217c209090612bc21787cd103253bc582442f8412216c56b8aa321fa2bba094c0030ae6447c821848b22fa1a3c001857327c60dac89a835d223e120c245917d08d604a4351868710e620ac2178af716022b0c2668afe885f1a8c30a842f1cc61962094c5730906000c8218129160510be54f912515d504a620286150ae6000c9f1836b21f644d4241911f2086122c8be8b6916c617fc5508aed0af2205c1028e631079000e00181291691108e1c8838f067e0d7491843d9851a41aa094c5730252124c29d434986ba406a094c0030ae611ac2bf853b084610bc2188129093a29a4535860d06920f6224ec573000615fc29d8423085e10c4094848310b211ac24e84b310d6173429144b3a5c61c9425945238a461cb224ecd6f19ea09ee306863126324b8a094c491092a11ac13d812914d229ac30686bb069321cc415834882531254248827b093a120c0b8812902d515fe00185730a76120c4ec8429289e2d14235860d0c5e1964423873f129a462c2bf437f86f20dfc19a432d865a0e42001c0030ae614ec24193be92df15e41028d1292cf0e9490040038ae614ec241800312b71d345b9420982ba2bba005c00b041125560058de292a3002c614433380160cca4a4c00b191125060058c9c926f002c61047cf80161f3a331c00b0cc523f60058ddc91ef002ca76441180161042468c00b17850e6e005839a87f3002c1fc48b5801625ba456c00b12b50876005821c812b002c04a48a18016261a44fc00b11690f2600583c8913b002ca30489b801634aa132c00b04c9225e00592a09123002ca594853801651ea167c00b059d2146005894088af002c22b42578016095a083c00b020d1a7e00593da8587002c161465f80165092303c00b2595179e00592c8897b002c967446d80164b4a1e2c00b257d086e00592448433002c6f040fb801603ea0bac00b0c0d0066005869e800715cc235853b0906124c2188003003205ac68684bd0a9e21cc58a882b0c1a0d2200cc0030ae614ec21784230926124424a84830e1200641e285e2803304a44d940038ae614ec21884930922125424184290432124c24884950906155c0b5891708da086ca2784cb17ce3d6c7b78ebb02e23da41688143019e373400c83e91ebe3ce40ba81eb000511b648b80bd08da25f4a2786df0e061a8435c8a050e2e21ac408901d0bce53e459645e799ce32545ff94d50bce30ea236d1d5289d0866218842f0846086213dc6df04f50866a2781290432086e2368b6c843311ac1a58be719ca056c00c8391165a2c6c5b68273129218c430688470cbd04a60058711017a1b7c873886110a2168c62586070252085410c821a90a3432488947f9962a152c59b47bf8a9a27c221eca13168d0126410860d0d5a18b4aa1894b1a86546c8fd81e50092140c32c82e308791ec65d984168f432b1414b8aac8d331a6458a4787958e1334592477197262ebc5c08195174d1d362a78b188e5b2d1c5098b1e8a4721643928871168e2d1458f87b7075e2b2c2c18ba9238e2aca259c4b316d10f2e56e8b171612065456243c5878a21f439f83cb0a450f161e285238a9e2c521e2c54f07962c5c439887110561edc29191c70789148e1d786a30c1a148a21ec0d90f0d0f2e21e92e30d460f2a368ca9f212a2b4a291c35d182a148c36890951cf1148e410835d069a148a392d2e323a51b4656291df15a119a63178ea48bc71b443928b890a9a1ab4971887110d620442e6907b06ba1edc59c86ad095a178ca6a815b02ba2b8465186691561178e36885e310a60a54900831c8e4b153459b471d8d461ab469b46bba5c64b7c3568c028d671c541ec91c08d371b1c3698a248d332c4c58b8b0b099a2b12347cb2f15962d0c5a284cd168d1a1e971912b160119a65d48ac88bff2c0c5768b4717462ce22fecae1002a2b222fac365159117b61f588fc8b3f0d2c4a1459d869631822c2cced16e5160e5658365152d12ce5bb8d6e896312cc25844cd8d464b8c43888210e0a18b4266894a8b031b2427645398a722dca0e6c1cd0b3d15fe55991a1168115464f989f10a9a280229ccb490a9a2cea276c62d0b390f2e5948ad509da23448e383ca89db2ca456a8caf11a113a62bc885088db2afc5968ad916e60ff41a3810d052e183438e443d909a4b8a210ccdd14d9105e59b8ad316d62c9caf38aea87fb2afc5b882f715b10f6697186ad0d46294a1e5caed06c22b521e2cac5155a)) (q (ReplayFast.packedGroup 6 0xc9c5ac44f786fa17a401186bd0c720de401186db23a20d741b682a5012e410c0b082730b221dc45958b1916aa2cec23884f71fed1dc630687250ee2529454947718c1a1c941a194a513351c9654486330e4918e604b82a506da0dac1ae896504e61dc410286d70c711dc68be87428c7318e40e895188e872d8c0ca8b248dab3ba41748edc8cdf1c3c1ff852102a6087416a432786862a12175cb8b16d1025e152836d06ba025c1758acb15aa1a8c5458205064e279a303c60721bd0bae2f4837d05d60a3456986d515990bae36d8097054a0de41ba836d06fa0bac33790a315a519be2ab86db0046410c33742eb8aae1b6c04b82a50bd20de41ba836d06fa447c1468ad305d619ba378c6a9158919be13991d10e061a842c88acd220a0d0c92f863316e9025e04b83750e462b5a237c10b1375025e04b816115ad025e56982a50bd20dd41b6836b06fa1d0c3788ad7205a420c04b8ac515862a2c3858205158e11bc307866f159d1bc688f86f08e87336c569836d06ea0a943a1860b0ee11d0e3a1877195ae40b4567474395aa2b4c54585770e1609cc10286330cb621244238821107620dc564911f158a101c56542a586d60a945604723a94e1c8a392c7030d42497a378c0230d791b5635e86318a26008a152c6d50c620a942f4837906ea0db41b5837d05160a2437888ff0d791bc6144828b02c21b6c3928c4d223e1c0c2c886a10d721bc46638cb917de330c2af9105056633ea378c2730de11c960b086db04e62bac01187030d421bc65778a8d0c66497a36ac631054a17a41b591d103fe0a2c626802315d518c6a4982a5851a18c41b6836b05491af6001856e854b2bb435e8aea83e307c415246bd84e62a34306803d0fee576a35dc5c119b51a6611789408c630dac01e836d06d62a341b58aed06d60d7457794c915520bdc4e245e986d6230c1bc837506da0df42f488bf1a0e1a6435d86311222065448146bb939e06544c84631840a18c234cc16111d20d144f18345040a1a64318c6d703a218e43d486308d33341c45145e986da09cc45f88b31a0e17a446e468f86aa1a1e84183aa8cfb37d442b42cf8dbe0b3c8734099a142451413e83690132324a31bc34d297518c61c5839106ba43822ffc04f21e1178e8b688548bb3008c8e8456d8c5a1f12061c0030ad901b68c3806d01851676320835b205a16722e7c5790daa2e7c433459d94be1c341ad9309051a53142db895507d915fe43181ac89d31b242744301826e4a2c18042a5a5020a921ecc30d07b1112e7418faa884705744f1438f8dbe473c28c89b8842308443a1432b819a112c45242c78d464ca2148c00300f21454288829104ca36f42b185f30e2614ec11489b70e7618ac32082c706560e365a38bab16e10cae27a86a3071a1bac211832b261649e21c6c6a30e0a2b642bf8b2d154a2d9c256810912162afc85b834b10ca572c1c842c79a2a05ac1b8838f071a267c93c92af058e05c40d284351bbd15fe12e86a318ce346c5358d69178a242c41990b70f6a21945d486f118320bcc1ec407d8c8a119203cc265000601e403e8cf109ea16742bf84170bc627cc58f8b2f0bb2471c2e745e38e0a178c3df45d990b2160caf2459d965a2db459e8d3f16e110f69f187f880fb01e400182650e0a16743958d150bc610f403e459d8e26198472f8023226a1ec203cc079267e1c44389853b106a275a03cc2650006158c2ec80790cc2190c851917d0e6a16741ba86430e1e05ac72f895117f6143a2eccb8904ca0c742a6843c8b3b0ffc6fe45318a9a2ac2132c0030a2614c428e851b04ca16740118b2d004613d438286ad17762cf450086d90cfa2afc0868297098a20142ec459d84ca14c4001851300462b62132c0030a2614c4011826509ea105c5c486ad25c65794438835d100216742a885cf165e405c55845cf8d5a4b8c43888010a9a12ac80a8ab28a6314c40018265262e144c2c4cb6d0aff2cdc2a68b44882f2b2c2a68ac884ff237c4998af084cb000c28e851b131214c400185130e2609948ed802306ba105c4fd426584fe000c28e851b0cfa18a491d85130aa205ac28989d70e020e3c1b88cd104c914c6001851d0a360a443808391069a000c28d851d05221c041c7949304fe08a41b8427f8e2614ea0eac4b703aa09fa297d1070a47224488090c084330f4c8c090e908c217c40398218893343a41f79451221655ea04bc6310c661dc203ecbf1193101b604b81748007000c03e8499295201b458f8161087901b603681ad82c2397a036d4c900da14c456d8aab15ea0574086834106b65742036c531080a53240b0920f0d061a8435e90412062259403681ad02ba54bc102881b217a30ec4258aa6835b2bac56e87af15ce11bc2c4406d964e2abc56f8b23035a18cc1a0806c835b183c3098d24823b2b6c5618195160501f6001811d0a62532430c8161241e0a341ad86bd07222fe40d6820112fe009c7168c1b00f91266001853107570d54a5c8627041e48d48c4897f00ea07dc24c411d800615cc1d5811d093b058468a411d82d60d6c5f38a6d1c5a5324012811c875715cc23585312992449c24e852313d627ec11e81610c5e27f44fb89ef0756363a291c34f096733f4536449da6e648d2094cbbd0f4a2e82001c0030ae604a424e84b30926122c97f917d226a27fc4fc89e913e2) (ReplayFast.packedGroup 6 0x21c2708faf07c60cac6f440a18116003c7da85651ef600247a18dcd1e4204ec2b18fb301ae155c0c8878d0f261f8c3f480a10a2213847d78449286250bc9ec88871f5902864f8808b801e3ed40048f43029a132c09740879ef600247a1814d010e484c7b04087827605cc733400f80123d0c02784f50006003c2658009245e3d0a007c0091e86013c27a80030292440c04580091e86013c27a80030ace003c6e68f611d8600247a181490aae3ecc1f58f21027e03cc9d784f51a3a021c77580dd010a110401a888901421d543c180a302c6106418c81ad17a102861f580091e86013c3a581e12155021e2268278801f3d8404580091e86013c27a80030ace3ecc1f585571cb6179c0038eeb1a7a113404387f101661d7c3b2876b10161fec3eb847f0aaa183c317800f1e4200dc09f874b0a1a1424a9e86a70d8e0bf4982408b80123d0c02784f50006159c7d983eb0aae396c04585e7000e3bac69e844d08f23d8404387f1016610643af9403004a4aec7908105006e04fc7d3817b1f5208c4641874a811700247a1804f09ea000c007888d011303fc8d2400f801237347a14009801e3edc0048fb30ac63ed426880030bfe233a004c0090112003c7db8cbb000500260458eeb0112003c7bd8e5b27ba054c7b0844d1c52132c26b8faf275a0f241f88009005a4f3a045ce5b0bce0134044800f1f6e3b0c050808b14b102860268089001e3dec06b846b026a155c0c8878f21a602849fd80a31f5a10649ff8faf0ae622a49ee8f608143003c7db80851ec2022e9ee80028113003c7bd80d71f6e04d42ab8e591caa3c8407880891d8639740c893a90f1a1e3c3b990d30ed24d949d0810f09561b6414b86b50e9e1ff40458eeb009a000c27a80a70981022e04180a081133c84078800f1ef6035c2ab8e591caa022c7da8089283a4d640b9878d1b4e22a49d893a90eb6135426c8faf052e1ad41f8874f0ffa13046c081e105ea3e9c0ac80db0739022672d85e7001e3d840dc84d909aa03c47bd80d7026a155c72c8e551dd611341cc8191275224043c6878f01121d6c40e82710ed220a408782971a8e1ad4420887d1032425427885528733003c7bd81810bc23ea20dcc00f1ef6035c09a85572822215a045c00f08d613d42b9400f8aae18147d9800f1ec203d47db85651f6a13441f5815f09921dd43bc90d30ec206e47908d1d07323b0ca04843501164ffc6a74399888205e49cb41b99f6e15947da84d1001e3d8407a84c90ef21d842ab86051f66053c65d81b91d8611041cc80dd073b1f4c775439987d604e402384d109921dcc2c781e10ef21fa41cc841b21563eb21ccc1e127b206fc7d741b99f6e15947da8557001e3d8407a84d10c0a3ecc1f58e5b029e047c0d284bd2576009426487790fce1fa445386e72806502420c8fad234230449f48eeb1f5e34142d3403b80520e746b2400f9f6e526c790800f1f5a18147d985570aca3ed426883eb00763bac69e801310ae3ebc3bc93ff0fd21064608403ba9363c847d98e5b0bce4d04a208ec30ca61114220803b08320e640b591270a7500ee1f584d101e211f464b87f4801f0e8ca4d800f1a3a15947db400fa9363c8409986051f6617942ab8e5b0c72003c2f38ec308823edc2b285171f69003e3028fb329363c8409986390bca0f9c01d80470aae34f423e94e30fea1fcc0f0876b0fba298c1d883ad055e161c0dc800f1f164ac40e48ec30056489231cc4452882187e2268eea8bcb106420d85e48c0b159c7db45e5ab9e3b0a2e7c78d0ee649f442b45c98832106c92d8fac8b8f396c6e685e71cb9164609a813b1e86373479045858bce3baa2bdd39d22022242005ce2d1a76221430e800a89ef532429b41059e42041427b8f60820b02341bd838102d205ac08291928a2f13446f344f782f60e047d44201840206fa272cec10ab63b4225ac6331782576a213c64b107205d40fa857a873f06740cd807e86530584194434395d205744fc432980fa14ec28982e10b8e17242da89850ade26641cf4325881a191447e89b680fb0ca4249857300fa0ca42ff87b280fb124c1a18327064a109c34685e700fa275a1a1c4930ad60ca619285c90b8e1474289832728b20d0ca0b8329136e41bc03c858486870c9c2898d1f13ad0c9619283430f660c941938d1f0bfe275a1a1c4930ae50c9e36d86430e62025c39d43258b6a144c37b90a317aa275a187c8ff0ae50bb626e84db096a12dc34a85170a32139401c85130996111422f85f10c0a1034802892f0a663fe47db8ff51fda3d5c688832501b2251c01d87e50fd6434c17681e100c204cc09b8f371f8e0c3ca6f42ed8a32145c02680db189a3b4c06e8d63014d0ace04380f10f1a1e3c3ad87730efe1da4754885702c6043c94486d90bc90a961768e0f278d025e139835d06fa0db41ba83790bd20a9404b829b051a0a2c14486390db605848218327189a1c0c8e886a10d7213dc35e859106862cac5518b1916aa2af45ae863308e244142af860b0cba0acc424881f12e10d0e30687250686187c8828a9889ef2dac54f8ab916b208141a18962864f0d741b6837506f217a415280970c72410c0b086db05120a2c146829b0e1613dc58a8b2716d62a7c59b86ad0db212ac19388ff2a9e0d0c55c81f10b9e2d84324894f0cdd0c9e0b08b6b0db61c0c8e886b91572))) (q (q (ReplayFast.packedGroup 6 0x28d44374081855e0b446fc4045805e3dec00480911e420ae42098ec3067e01140be949f1ec10116004802f1ef6024479084131d860ae406e8eeb010601c47da814f223a3ecc1f5803501423d0c09c89f5046a01147db8093059628d40d580810eba434c2e49434812700bc7bd8009082646c46908536812300bc7bd800900e23ed40508f4301223ea40498ec3030a27d411a80fd056a3e9c911903b06f6031406e8eeb01060a947c981ab0f2d03f608589e5115622bc27e89fc812700bc7bd80091ae63e9c0508f4300e23ed40488fa901260ba47c982b50712038c08580fd08720b5413089e527be05ec7b040fd805e3dec0048d731f4e02847a180711f6a02447d4809305d23e4c1c48e5b11f64a0483282bf06d20db413087031a2a05ec7db8f61078a573a049c2b501e225ec18087751212044a048c02f1ef602847a180f107020ddc7d38fab1c42285c3bd87c311323e2c118802f1ef60e041bb80a11c423d0c0788fa71f56285c3bd87c311323e2c76180911f6603f40498eea81fb00bc7bd80a11e8603c47d38fab142e1de43b08083018e0a944a28f9304824a02049c02f1ef600241c080a106ee388484e80711f6a3d0c72d809508b613ac2688ac8812300bc7bd838101420ddc7108fa71e8603c47d58a170ef61f0c44c8f8b0ef21d843ba90d30faa01c47da80370272011c1f580d3215228d40d580811dd602447b0934104820d9c18c816a8123172444a408181064f0c4a28faf0482326a038c02f1ef602847a180091cb6055c0388fa7223a067c84e8fb301ba038c7758ec3113e3c840788081030a3ea41bb8fab142e1de43b0844d27d902060178f7b001242740ab8529010200e491b4081805e3dec0508f4302ae002484e8529033e038c76180dd1dd644747d980711f4e3ea411a82b5123226f43b38f93117627ea038ce5b001200bc7bd80711e42055c0508f43033e42746b9903b06f60e0406280dd1d863ea47758185010608d429482a5061a05847c98c630eb101c695d865f09e500be0178fb30122002407e402f805e3d840388fb501024a747a14081812601c47da802f1ec24f7479083fb02463b0c067809100120484691878d0f1e173c3b990d300e605649d0943501463e9c7108eeb01020ba405d82671f25024e0388fb5005e3d849ee8f2102463b0c06780910b2203fc775809311263ebc0d68f4301e2135c10940ff82463b0c048802f1ec201c47da8591010604d47a180ff24fe3ebc2298914826b048c761841900e23ed40178f6127ba3c8406780910b22002407881350996084a09ac08307f614843c584451229048e7db8091005e3d8400494771f6603f62ae89f4812300bc7b080711f6a002472d8fb727ba3c8472e818128ee179c7d48fb31dd611342ae8b0f19622d440c78c0513bd00be0388fb50012396c0ad802f1c5e0ffc44f402f82b601c47da8591001200bc048815901fa3d0c07a81230a3e14a4abf938309960fec7d68faf02c604947d9839524d21de422287e727e9048e04880710e023ed207ec0711f6a396c09a8164812301c47da80fd1e8637340b28f21012200e48d940fd80e23ed41ff816f1f4e362401780711f6a002472d8e55113e3c84048833f0bce3bac69182b3052502467d3816f1f520ad41b9402f80e23ed40048ec3005e054c6e68f4302e603f4290402f805e3b0c0b7815b00e23ed42c881ad1e86024409183fb1f66417447c412380e23ed400480fd183902467d38f211d8616440b78035035a3d0c048802f1f5a4174a0783a7278a011c079876b0eee1d2c0a382f5024506b60388fb5031a002472d814d02ca04d40b9852100720e420b9c07107fe3ed20b2c0711f6a05340048cdb0a520fec94c4135829a1bfc44d402f9d863edc0388fb5031a002472d83f7005e3d0c0a6957f0a4200e41c882350a6e40b41cd402f80e23ed42c88009005e147c2658172805f01c47da83f702de164400480fd11aa30744478fa71e4205cc0b281351f264174a07841928ba0edc2d8802e82cb03d404287750ee61e043c681650a7e06420b9c0f5024a1dd4869939881fb03d42c884cb01fa04920b7c0711f6a002472d80d7019e03247d98ec31dd60fec0b98fb68123396c04880cf019205ba048c0711f6a02440a989ef023e05dc1ab8fa881fb1dcc07e409181223c820b9c57b1a7505be2c28ec281fb1e3407e4071831a01c426584d11e864d440b98e391cba2f2c196816e82e7156c00489f480e3156c00489f50012156c59884f51cb605cc7a18071059e336a038cfb7031a00247908e391cba51dc0388fb282e73edc0c680090b8e37347758e391cba51dc7d9855b02860fac3a8880b26ad04d617481352495058e1fd83f707e232da082c4d10ab209ba059c1ab282502860048149014244747d940a7807214a2050c1490012067c6e68f2101420e047d3813d01123d842358037001201dc06e80e30c3e3bac3338ec3111a49bc4fa89ed0832106c23b84751f5a27ec02289690c8a320c2cb83b88143013c6e680a102923c840c688311f4e3ea40448f61025600b40128e03056a05ec4f240a19f5202247b081490256040419b8fab06363734790817b13d1022e11a8a031a8a2492043c4e309ba0b0a007c0c913923422004cfb700123d0c2ab800f1f6a15942b18dcd1ef63ecc79080d70276022c05085c71dd6) (ReplayFast.packedGroup 6 0xd7404b89f72a9e184419f8e3d020648dc8e842a5a67e397a00ec01d061d0a4e00e839e8023007400840c3803a030a148c01d0d790a3e00e829080f3007403c4003803a000a132c01d04c90a1e00e8c3c850b00746264283803a30c213cc01d0b7d09c600e8e0284df007473d4263803a3532130c01d082108fe00e8488843700743d94213803a21b2108c01d1bf5080e00e941683b3007448341d3803a26e20d6c01d097506a600e868082e700741e8416f803a26a20b6c01d134d05a600e899482cb00744c94135803a05b2090c01d2779044e00e823e817b00741014087803a42aa03fc01d131d01a600e828280cf00744c44065803a23fa018c01d0061018e00e807e80bb007405e4053812e208a028c3250665013e0278ad702c22b1c0278ad7223e2b244318ac115aa12ac27c917d15aa2b44385865709d22a9c54085ca809f1c1445c88bd0c9e45f4568804d050a2b52026c6a30c1a1c54438882110e620ac85b85790c5a252c6a186c92a86546c01080870cb20514200948b107a1e7c12181a903a5008631684ed263a196200fc01d081a414409083cf0421007600f88c7003a04d200fc305003b01940318053033e01340108053094e189402888ed003e00742ff88e1031e013c394405380a201340b7805d0ac617fa028c06500ce018c034805311e2233c2a688d2809f05a40b9404d80ca019c031806900a623c4028801d009a013c469854f118e120c056854d197614ec338405383b24c940ec93e30359014601088e10042018c03484a500a6044c0ec846b11160194028804d00ce23a447888c30c1a18bc1a288cb1aae315c45941138042044a029c34d0042018c03484a502ca222c10681d900ca014c00f804d023651e48bf420d896626020ecc9c703b20084029801d009a01a41068e4f28de0dec206837d06ee11a41098e2d1405084e028804d009e295a106c1d902df014c02785690ace13ac0b7417391160074716817283b30834032801f0426046c45b81d911860d6c4458341004223841ae806500c6019c03488e90d5e1834a5288b306da23c41e688be8427222c1ab8e4d11160d5c00e8e2d17cd0836032801f041a53f408d420d869a0766445850f1c9a10c470b416f82de233a0b2c06500c6067a010c9c7004104d6029804d1a95008609a806500c6019c03488f1117e008444581651166425443e873f238a462c45b81d929fa238c47241d98b7a236209ad33f11160764029804d21c6208c1ae94930c86008446388e5118604d42f486a311661cec22388c483b334bc2ff88cf00e214fc4694173997605c2010c8e914be00740108067241e4c241ad828d241a2bf47168d2082cb082c140864721fd01762b7806302e6059439089e100b906e67ce82e91f7506b646388d30a96233a0b2c06500d205920b9c06300d23004693945913c2128204fc613013d05be029804f136905966ae8524828f532469041358c86341c0268067050e0db48a440ed86d20df49a08a031a8a119206fc6d70e4d015e5868af316122e34588401b8d8e29da00cc6e50c9620e4aa381f507fe006428a8135091201fc871845f01be158200cc0ed0afa053463f86e50c96551c1ff883903ea03b42be814d00fe16d437d85b1028e121c00d92f925ae1d4c1d0841508da086c00c80310552015a0a3c45f0c02226a076c3ff107207d4372864b2a8e059463f807f0072051c076801b01ce354ca3c823a82cb137434483ff0c96132c2cd815302de117c8ee8d6b0be205920b7ce990d12166c0b193350b5e19941df84cb02cb44b42998f371fda3fd47ab83e1072a07620b1c6951072192ca95891d081a1884234817504c6109a0a3c68905da118209ac3ff107207d4372864b2a8e144c89b85152412122403f845f08c235ac2f880b7125a4a043448598824728cc38c40ff881a03fa00cc1a513260062090c629041a05d2089c04d00a60c146a084a681ff18a40ba40fd868a28cc97340a18d6a556204fc4ad080a45c2049c43504a9024606e80e9091e191403a80771b060f4c473408783da196a041c60709c646ca038c08313ea02445aa808715ca0d140388a9910ee2b32038c09116aa027c1ab8c07169a1aac038870f06da024a038c09116aa027c6038b4d0d5627d40438ae5068a01c4041409f93ea02445aa808715ca0d140418ab50d5e027c1b68070813f2ad40488b550d5e27d40438ae5068a020c5668071206e1b0485f8b5303962f245a7409384fa082c4fa809116aa021c5728345010601c43de86510bce08d2043c711069a021c54c8369238e09f43de934f0bce09b48d887a6810f020c0488b5501262d5c56689f5212a21f439f894d2316021a049cacd069a02445aa808306d60dbc8ed90bf15322d4c6408b4e8123058466d4087956a1afc5a6408396a2020c5ab864321361cbc0418b5715ca1b845a78acd226a297487e8a9881072d4466d8b3f02c22d5439580832b0e235c32295d5051e16f4a638afb071e2d34235840516fa027c59040838e56277a040c34b05463942038cacd0baa317c5ab40458c2a3aba01ac1491b9a04ac15382d8805f03dc043812c801300bc7bd80a11e8601c47da8139008e00240488f21029e104c15c911d1d86031406e8fb3006a3bac1f580451f520e041bb8fa71c42020408b811b1ec200b40778a3b12f6111466087792906)) (q (ReplayFast.packedGroup 6 0x3e744299402855b2f9413891bd1ec908467e98fdd1e5204fc1f5855900120e2412688290ebe202c10895850a1107b60308fdd1e5204fc01b81511fb60fac2ac922f09960dec1be8fbb001207b415694e32b0a106466a940882f30a047948179074d0eb673083a68647116c7ec4225801639820a8c3990292447206cd58502a20fd42148c69093e4ffc191406180c202c62b28fde80c3052488e91b309c23f647ed844907c6022402584dd09c6132c0a48e7521be373401681011e5200dc112837d001203640588fd5128e1fac1bd8fbb01ee04f403040b187ee539c0588528844b3f647ed84491fa64c9419b85d5044a0eac2304225844a2c6c1b08adc8757037461343a987aa3f6207bcfbb03ce07b40f582711f3a3ea47c680f71fa90e9e0448f6484e33eec0f582711f190e7e0f58fba873b3734536439b8ac6000a117ce75044208bc22b8594857f035c0648fdf1fb64e3477842719f7639d40f381ed1f3a3ea41fc802d2519096e2938a0c84b30fc45d884e11e9e132c0ab81b11cea04844d88ec701d603747ed8ef1089a4fb43af877710ae0f247944107854e0b5a07cc3e507d23f641cb8fd481ef03dc08383851f7503de0ec8fdd01d207dc0a780f701f2340405e8f4f1eca4c847ec8fdb04b2134c6748ef0820f07647ee814505e60fa4012802d0356096c1d181f71cea09c4ac281c9044e08742c38ec7020e3f6c15f84190b520e662b38fde857f0ec43ee87552b02440477841079d8e3ca447d8e7508360e647b282bf020d0e663ab9276871f0c244b082d6814f0dcc2b48157014d0dce1fd856917610d4e948840e86671b7437285248363148436f852882eb0e5ca36842b282616ac0d8845502e90cb60ff8086859f035c70542bb87f64a1a158cb9b1f9109d607a896a80cf1c0c0fd851d0526019c1c8424786d2471c388834d059d087e30589348157159c001404180820ccc2c38275122e05ac05583990a6e381c19688b081570ccc02095d514620ccc02084930212087c13a897d04522cb448b82bb02d60ac4787828d298e02ac7859487154a027476a844d048e325463b8bfe865b225caaf42bb80fa1a34196421f84ea0ccc020861b0b0e0aec24283531b7e42b41dd807d043e14da15dca4300fa0eea158cb2d021a2afa13bc07d0ba21cea13ac0410b0e24f41a694b926a9042691d93790ae50106020816116e62cb40208161066618a41c78abf06e6161c3588af1041e0d343cc94b924c2027413a853729e21c44256870913c629d4513810914fe414451742758c2209d41a38a0084eb0d3438b88750f122804086818b1e4e0634132404196da2cb41cc838f157e0dcc25683330832182c158897512f233345d08ccb145a245c51c8633021a0ea402087c51b5e1c6c203827704ea1404a8542b186662cb455f838f07322dc425685770e1221745c887090aee12b442e8c870c661c242bb84ad10ba182c2c386b12316497c67d8c7110e621c4139827704ea06dc416882b10021edc41082b10cb214144a9942b0f820aec19f8d60857719e41cd84bf0dd20aea1cdc71b113219b21ccc373047a2bc21c7c37315e20ccc314858706d20d3413e8b9d07110dce18c8b2d1402057455f829906820dbc43590ed16e60584330436f90224074a9984ad2ab90d563298099869a02621a7c01926290cce5968b0717a620bc40284c7104e2044a798333047a245a199cc171a71027e2b7857109ea11ac04f4301881a22b207fc34f0d0e08f407f8b1f02c2150c66d40ff82c203fc3478db481ff0ccc11e88630e1a449c1aa836f060208542ab8b41225e22c457c865301fd0c06893833306022d021b7c55706090d560b0886319550cce1d587b9047a0c3c3dc88630e1a0cb641a88b0865714c45594327a4764de40014301847a160c180430f860a32d46ad43058a8601c2180c3af110220b430586a525e2162c13981b7211101262568048843310bc57541638c921c3c37283d3003224b4874816304310b2e40189e280d72b641ad8a3102c20c04a5c82cb00d50c066de872d15aa2b1c553891f15810bb60868f1285a324746bf407980f215d2161c34d0546403435f94fd29364f7493d91d707b21bf2159d48d25260e4200cc3d300310a9608684c285030b0c4ff82a510d6173410b8a0113ce0a0484a89e285030b0c4ff89e7042e2804152886b0b9a0b444f48361266e27ec30e8d1505020acc19489f120d24812168c711058627fc152886b0b9a085c500834d13ce42544f18369238e0b3e13e87bd0bce022a161c2c305650b2e1aa821506d209f480c890d0f790b0e10b868f09390ace03882171402150c4f942a5842e0a944fd82b313d657549df42b3a2561aac35189f70b7a27f2152cc7313dd085e2bf89ff0e0a27bc35682a513f60acc4f884ab22fa27e46398871042e279c14b829b13ca466c4f442b38566447c4f6857f13fe0a944fd860d0e0a44a44f1931723b645f44f489e718a2025c4fc829b040a1b5c0e8867708a227943e891d123c20c3419f851900e20e445d68471223a3e8a159c6e30e660dac72f42a5854a4bfc4f842a5856601c44f784ab0afe27fc35689e70db20a944f386430afe27fc3829043212e40dc2de832713da27a44f189f7094627ac201863f053608146ac42b38996190c4f7857f13fe155c4f382a5212e52d481b85bd13d2) (q (ReplayFast.packedGroup 6 0x1dec3ba87c30ed2021c8728a630a060c0a043d3cb085a10a450f4061801e3d3c73a82e902ea3e7202cc00f1e9e00bc794877700963f7407884c88097003c7a7802f1e5204cc02c855700c23dfc05f804b010e06443c6878f0ee61da442b93a1021e132c17a94071f75021e04980871fb1024e02c8061005e08347ed822d0096017c7bf80bf0aae003c7a78f2901e204cc22484d719ae0494778877927d61fa4a114087805e0184116804b07e2021c11380e5026a0e7c7c64087809600240f281e91f3a02cc7c6404b80b201847bf80bf0aae003c7a7802f1e5204cc01b8047010e08347ed804b0e961e440cb408780b201847bf80bf0aae003c7a7802f1e5204cc01b80470332012c0648fda809701640308f7f017e155c0078f4f005e3ca409983e307ce3f647ea8397010e06443c6877310ae4e84265804a810f0184017822d27a22602030c0b100b301647ed80611efe02162ae807080c30eac02c8fdb001e3d3c0178f291de2033466b80711fb215747bf91b104b1016602c8c371efd01661fd805900c2033c7b2800f1e9e39d47ef800b1d8e02140178f290266035c26590210a3e417405184190a7a4cb472440619eca00bc7948e75044a334a02ccc3700b2132c0078f4f005e3ca40788133024a1dcc3c68f7f00c2386c7634061a8ee3f7a02cc51f005e018402c86b7265a44848108e4880c330dc10640599fbe01640758a4880b33f7ca3b8ec700c23f647bf83fb005e3ca40078f4f1cea0aec28f8c1d0dce3eec025891300b248ac71384590012087487240619efe003c7a7802f1e5203c426b8d7d26c900be01780611fb6053c0828fde80c300bc043812d1eca031406e8ef100c23f740078f4f01ea2e9422693e509910186017808700ee39d40304087810e02940178fdf0aca28f2043c00f1e9e04b47b280f5008e3f7409c83eb010e024c763858f0ee604ea049c087005e3f7c7ee800f1e9e04e40968f6501ea024c7ea80f71de2119c3bc813b974a132207bce750bcd021e7ef8fdd005e053c0f0805b010e3b1c0498fd501ee10640df81ef1fb103de12a802e810f0784017814f01ee106c0438fd481ef3f742ac805b1fba003c7a7812d1eca03d4017814f174a13243bc92bb0fd203dc10093d91fb104b6a4d802e814b00bca4d80a4820b159c88e40a5820a3f540968fdd07d2003c7a78139099600bc73a8f6501ea13243bc877d0fd2203c09d87511fbe159c7ed80a504aa106460885e71de10296017812d1fba132c0078f4f1eca03d4264877d101e04e40828fd507d204ec3a88fdf0ace3f6c3ba90d31d8e021420d80d3014904ee0968fdd005e053c2ab8559223a3f6a096c12d0a223f7c27b923a825b39d4030802e820b00bc73a810507ee01867ef814f0aca0182082c02f001e3d3c7ee84eb072e04b47ef925d29363f6c0828f64825b003c2758397005e04b47638093081e15aa096c557001e323c2758fdd099600bc0a78f4f1cea526c9ff8f65083203d426487790fd23f7c2b38fdb0d3e0fac069847d0dca275206bca470eea434c42280d5883214d2041ca150a6d00be7bf8e75005e155c2ae855b1fb63f741fd889e80c306c41e4402f80e200bc0a9800f1e9e3dfc73a80bf00c2132c08c93dd079200b40778f6509be4d946d38fd90ef23f7c5f387e70ac64f447ed8fd5089250c2030c02f1efe02fc0a9800f1e9e3dfc73a811927ba0f24016802501de3d940308fd91152135c5f393651fbe38b43bc93d11fb61f9c9f48fd480c30fc41998d788097003c7a79407208e06e2017c29100e1003e0419351001e00bc030804b041a01562b980708097003c0308291005e27d2007c02f001e020c0308f7f02764d449e08f2903263d92017c0611efe156c7ee855d1fb60fec0418557029a1482007c08300c23dfc007855d0ab63f6c7ef8fdd029a0aea007c08301aa3f740a6800f07fe1482007c0d51fba003c02a814d010639d4236812c801f01847bf80bf01aa3f7409d814d010605e47ec804b01ae3f6c1f19351278204b40178f291eca00b43ca8037001e10640cc8ef12a1e07847ea841b1d8e0ffc06d40d781aa03247ee40bf81ae02fc7ed413b810601849e0839c81ab018427a829100c23dfc0a184f5010605e45f68cdb26a256147ef92711fb20f9426789dd100e20343f187e9078e0e4c92e8fdb01ae11f420c9506810703540308f7f01060522067c0cf057e3b1a041c0d5029a01847bf813b0aba3f6c1fd8fdf1cea020c2738536827701c406ac0611efe07b4794813b01aa15cc2708fd91fb6155c265821100c203542b9929d073908461f1817900c23dfc16787950f1a10643f1943127ea3f541c9950e83db0354030857309c639d41e440d580c20842064c5631fbd00be0a680611efe39d40a0813b1f7600bc79440bf81aa033c06480bf1f523b1c7788483045d05e60bc806103da08461cd8fde83db01840bc84451fb615cc22483a882f337340308f7f00e215747ed8151841a0a020a4cfdd0ab601c205fce7501aa033c0648fa91d8e3bc49f580bf084a10cc12b40619b9a05447ed80611fba156403881511fb605e4778844d00c215ac0ce814882f30a047948e750bce0eb20a4c0611fba3ca409f803702a23f6c1f58559245e132c0a48e75000e3bc406681791d8e07b410883850d323eec2f582ad2b0a30e46f381e70832) (ReplayFast.packedGroup 6 0x2247b382db0ede1f0c1838015157d001685f80051f3e074455b40bb856a09cc16d891920da0d143e5828d18863092043c06107060e141be803480bf01841c1838506fa2a3404380bb00be0b2c01ac1f1006a024a05dc3830016058401f82b5241e069455d819516f1021e030838506fa3ef2030c38301d20e141be806104fa021c00580c701124694012810101760cdc7cb8f631dda0c6c1278a8c818f0df41c2838300c209f40438d0f1e8d02f6576816115dd021e17f8005269e42fc745827e80c309f401f8061056a017a030c2e505ce0e0c1c2837d00c2167c9a7895705fe2afc90d80891e8101861c1838506fa021c1af8939217e2a240028060810f0e0c1c2837d155207c4030c0351ca500fe01f802d01d2256201fc37d1e563c1c1c2843a805b066c016811f04fa0e0c074838506fa00fc0b091db05120a4c0328cf7074a48bc19680bd037e16e4900800500c212540438c9f170a17d462e406180c202542eb4061823e03a403280bd065a06fc03040a599a60a0201fc03f0336026e0ec80bd0ad50236062800a807f15940cd838301d20df40ff81bf007e1a7434890e9014a12e419b403f83fe0a4c074819b037e0cb4016827d07060df404d85b3014a4d3c80d920103ae072434982ab0b5a00fc498808d006102960ff827d01d2026c1be90bf033606fc19685650ace00b408f83850149026e07481ff033606fc19685650ace00b408f827d07060e141be80c7013648bc0449059066e02966af80619f7a3cac7f38fe11fc63f940a284bf00c1026e06380e903fe066c0df827d000a159c1c1837d051a172c816809b04fa0e141be80a481371c449a78c7d20364804107846105561954130809b0c45024e0498f50818f09f400280e903fe066c0df832d0aca159c016811f0aae0e0c1c2837d27c64c948d6873910461ccc39a903f245e172c341862b1ace467c1138dad018a327c24a8ad30f5a315462c8c3f040e30ba062cd4b1b0d02fe19b82ab234902ce0b58cd281633d9c0bd8f2a81473b240c28f2a80b30d8c736402d83360e0c1c280a329920a34016837d19460e141c1803504fa066c2ab80e904e602c437380590232041c0fb829300ca0f7c05985d704fe02545d98669063d02ce7a88f6704ea3f9a058c03503e202966af8e5f0cc212446de8d55172a3d447cf8e57158100b61be8ca3070a0e0c01a827d03e2066c9f193250e6642fc8ed88230e7240fc34982d9023200b41ee828101621594248831d014a1252058c96509220c7462280a5868a0862051d27b128605aa04ac27f063e3a2c1a28ac081270ba47cf40879f9e3f347928fcb1f9204fc1588061872a06ca02fc3830015016645781dd00c9007e314801e809704ac09784b70202228201dc397007500be0178e9f0bcd00be7b884371d0200bcad38025257500be0178e810096016401780dd1d02053c1bb837b057215ac11f81fb05ae4de202cc04b01ba053c1bb82b906f615a49bc805905ad016e5c18b4480b30ffc0fd89ae80970ddc025837d0d161a4c34e82c5126d012e6d0817d1ce500be7f48e81086e3b4c0be802f00960abc1648dcd070626fa025c17d005e053c06e902302363d5c01280ef070202ec7e3824105ce04dc537888280731b7c01c870280870ffc514401384122d22005c00b001e033c7bf400f8016004c77880cb1f52031c76380cd1fb60314025800f1e9e00bc7948ba51fbe159c113838501b2439433e40139cea179c0058ec701a23ea40698fdb009600bc0078f4f1e5239d45d28399070a3eec02d909d0cc60254880837d185651bc22e8fd327c613ac44e8b3d166e18940218a871675002e0258fdd00b234cc0308ef100b2155c0258fdd001e3d3c0178f2901e204cc00580131fb22e942ad84c91efe3f7c3ba87790efa03ac06c8d910ed2203c33e8ec70126142c43782fd24463eea009c0611de2012c7ee800f1e9e00bc79483e50025002e0308ef100963f740078f4f005e3ca4222805f00163f642698d28801711140308ef100b2155c0258fdd001e3d3c0178f2901e239d41f78ba509923f7c3bc876127da002c763405f80b2012c7ee802f1e52003c7a784fb09fe017c67f406180b2155c0258fdd1cea15647ed806107be0f94191809480c3012c7ee80590ab23f6c0708fdf0ab63dfc0078ba50aae3d3c0178f29026600dc0238e75010e56141fa842924ba018404a93ff07261cf422290771fb1021e0258fdd00b215647ed80e10ab63dfc0078ba51e9e00bc79480f1026600dc02380a3088a116c7ec80a5128e3f540308086814b012c0078ba51fba3d3c0178f2901e21fac3be84c8814700bc794800f1e9e51049348f651cc233fa030c3f500c1024e0258fdd001e3d3c0178f2901e204cc27f805f022101860f0827102aa018a02cc04b001e2e94140804b1fba003c7a7802f1e5203c402f815f00c20a0402f80590fea012c7ee800f1e9e00bc79480f12b0a3f7c45389090006159c7ed809316f63bc2049c04b1fba00bc794800f1e9e004c6088d311fb10186140805f00963f740078f4f005e3ca40788133006e011c03080878e7a1dcc26440619f76012c7ee800f1e9e00bc794813304e23f54ac28509100e20243b98769120a0bd4961405f80963f740078f4f005e3ca4078813300be0fac1f483e501f23f6c7ea8fd9041a0a1c7dd8061024e))))) (q (q (q (ReplayFast.packedGroup 6 0xa02074c4ad0d4e09740ae819518f632fc42f87ff179a11bc26240c582c247dc18b40c386ae002a060c513052102fe1e980192b3a13ac96280c2816b023c05a80bf01861aea05ac28d07fe02fc151808f0be60cec99793dd05b20564a038c7f0ae2030497f828f0a76031413b40a58b8201c2031c30b0612018a047c0a5011e4cfc4ef40a5811e4cfc24589d6811f023c05280b501d6126c24b932f19b614cc3a040b58546083c19d80b506120e3ca4d8942816b02d4151820f0676440c047806307de13aa05ac30b0b3e053c86540a5814a0c444a1814f017d02960e980eb017d023e1fd82a3011e0b640ac82dd03f2018c0758150811f0fec0a9808f014a018c0b6848f16fe4bfc45840a585464b441c7408fa5a202fa046cd8b0ae201c2045c3051576022c0b58d7515763dc419382ed1651022e07f8b6f238a21ac2e6854f162e022c56a909506aa2a82045cb6f068e2bb40678ad481131edc03dcba9050100ae0aa802a80b335bc0208d8480a311141eb8188806b332401a8a8a805b0014006402b80560e04002800d02d500ae01580e31ae600b410080510bce03a49344051805600b4090838106f60014044805128ea01ea028c00506f6023413480592036022c028408d8056038c0168121070200145db83170b724d4a044c02b01c60804016828700b204841c0837b2036001404482df035616cc0ef8cb30119022602c838106f6406c0028089001609a4045c3630896200a044c37b23b600b418b408384d2521c1354059805a0e04816805880f752d403d4059805635cc07183812106022c6f280ac805700b418b83810056020c1bd8005214e01445019239296a0162016c08900ea07e48d8802d01170e04002870d0106420c04780ac81130e0400581f3236207e403a838106f607f40b380052b9e4f7c2f39083041e082c044402d862607cc1c0837b000a34d480d802d273a002c044ccc91005020e1c0816103fa0c5a028c381001500b61c0837b000a07e40f9825a805700141bd820b047617bc045400d81da083c033800d0056038c9ef802d269e461404987df0b860172016c0ed041e019c006802b01c64f7c0fd83310df240341b492810e22179c84594b9251a24fc0e485c302420a4c098808301f100ae19c833b06f60e92006c067041e1c44006833929fa0cec1b5868b0d260aac07f8937234a00ac107833b0d260a0c29d8cd30aa100ae033820f001a0cec34982ab234a0a0ca7e87110d3a4af407686290152098431b803103f607241d983f30b46174c02892a4801b03b4071820f27be07ec07680e3041e4f7c05295cf0c52106438885e70112019c049836925021be42cf80f7005625fc0e4810319b6066c149816f07be0ed46b3800b001228d468b802d0196003422680b529c63994125402d9dea3bb477f802d1db212fc15a8be2820702242ab853714ad03e60048d171f4a3fb47fd87db1e0103de91280ec814b05541bd81f9230a0c5a033c0ed01c6083c03380a506f648e48c28d8d27bd02960ab80ed01c6083c07b835110d24f7c012811b1492029207bc0ed03f6044a033c15701da038c107931700ce0cecae793df1846292428980652116070ca7387bb13ad019e38086930d164c5c076871101ee144c28d856900ce179c63c89d681ef36c4076c23503f632f460780ed020653f4076949b288903b607c8391197a083cadb80f701f2041434983350676043c4a182350382053c08889d713be08fc07641118dca172a087c23503f652e43d34105821e04141078798821f0414a7e80f929360e42082c235197a280c10795b701f2250c16f82230b9504061a3800a81f308d465e820f035e0cd419d884306f6339414040f794060dac39b919281eb1d0c57440ef99f22db2074c6010bee08fc22f40e186b6002a06cc21b06520c54189816d280e030a06bd50f076e0fd42b540d38006139403840cf86c20a6c3698a7081930c94ab840518c360142062cc0d16e6185c83485870e9a0312063c19b033a09e2062cb4920ea2d0200bc30d051a0d5c1c88093002e086ca49824106e2167c151814f067644742f940bf851a0d2c08140bb8e1629f2058c15d06dd02ae36b81cc8147158c0554095907207d41e980190c9611a413381d70dca43a403993aa81270e24002838a810f00bc246406b850a33da030c341030d017e0a08462805b1b54776400f80822d7a002c00507060df48d6816b000a0df40ed8383001e0df4002921b005a03a40cf82b900be0a3484e90bf241e1cd499293e304be288c1ed80c480bf0e0c1be8005070a0b643498732800b017c1c1800f005a03a41be82b900c2001413e809502d602c2002c06101d200b415c8383001e00141c2837d128609f4043806b190e0d1c5f440879f7a3cac15a8aa680d7255c1a38ad680c303fc1c180e9005a0ae4a648161001e00141be827d051a2b4c6af806b0162573c051405f800a289c002802d118100fe6748ff4800b00140a7802d23f100d66ea8cf2800b0e0c1c2837d00c200149a7803519e609f417f4035811202fa002c27d005a0e0c0748005205a05840cf828d2a550016030838506fa3ef41c1800b00c200fc1c1838506fa001401a82b51551001601f82b500be01841be829b010e001404981cb25020bfc7c7802b034246947a880bb0eda1e6c9664093856a04f47cf809303ce) (ReplayFast.packedGroup 6 0x3c047c88037019607a406b80a7004a3fec09f89970e92566c3ce83bd0b0e06f2012c3ff1c6a3a041018025007e46c2053c3df076e3fb41f483e7014d00967408e3501c602b40148cd3046208ac00493eb1ee23cdc7808f91019607a40128ffb01ae03cc1ef83e9076e3fb2079cf371ff604fc01b93eb1e02001c39e89970eb6566c924835327fe062206bc2af056e00ac7e340259d02334c11580091c6a08c407180ad1f2207a49f58f0101963cdc01b8f71004a00a400383732a1e3fe47f683e7191a1d7c3a58133027a3d5c0a58fc6807f132c0738e3501c602b40148cd3046208ac00493eb000e155c06b8d171fda3dc479b8f011f2203cc06581e902a63d5c01f8ffb2b360fa4805403f9ee2132c71a856909c200fc7fc415390ae04cc3bc913d28564e9c1ef80a79ff2029c7fd40e784aa15bc046815301ce4e1a0b7c02b050105b62f78603046d02f60f187a306cd005600a80bc82c3005429c4013802a004a0afc0151c4d057600a849082b300543a64155802a21e20a8c0151455053600a844e829300544274147802a08ca0a1c0150581050600a8bd08277005459d4139802a2c6209bc015154504d600a8ad6826300545b7412d802a14da094c0151691049e00a8b2a824b00545b94121802a2bba08fc01516c9047600a8b6a8237005455e4119802a2c12089c01516b9044600a853a821f42545604109802a2b7c5638aaf165620545964105802a2a345528a8b1512205455140f586862d0a02bc14f082647e4adb404b80ae302c2f5917d223e4bfc371819b06f643a407a804b191e31d2025c015223e45f402b837b0dc6066c87480f50b4a302c24c8bd1088606741bb80050bf6469402580250d86164c43440f5a1ce37c48d2405786ee15942b486e30e1e0dac14080d50165010e0ab8042806700cc02b808780de2da202bc0150066015c5958b270e0a18340438c0b223e44a4315864916122a4c592909915be2b1c58f840712dd021e02b8033164e005458e8b2b22fa1e1a02bc0090066021c02b8cf10639015e07a9129223e45f4353909900ae01441e589650c1a284c971894b10e6090c68140f5966e426403a408789f200cc8be805719e201d46a1805080af0054678849080670054019933f092100ce321873b010e015c57a933f15be2b1c89a896500660d1410b4057a67e021c321873b25fe0c745328056810f190c39d92ff16722ca4581916910e245f499f8b6315da556c14d8ad480af047457a405181ea2b4201dc0150a763a7c2b8856b03360674063802f09ea144414980570b6e06240289283211600ec06a80868207005416640c18a261b7c06091e10336067401590e910f601ac1f9812b0b76454207fc01529ed03ee5718345004d03e635f8b58816b0d2c05a40f7a24648b42ba402fa88200ba075c33f1b922672074d18b1681038635f8b5e81ab042495d81a501f503161a7883907a60752013c01516922d2c57180cf15950056013801480eb0104569407394c23e0a013ca3120ea4c24a6483270d1e0d6c14080271c3a001407483ec804f0a040b58027000a1082013c35b241e189c3868073004e02b2039c07500e6038c0628390813715c42b5856102ae026a05ec95b169101060208aea81332d2c03786a30c1a1c5443585cd075e21c405e858315960c845a1864d013102f603786a30c1a1c5443585cd0179030e3298a8a817b2b8c5c78aca81172ce429f8b4680df022c55d80bd00de2dc4a648b6f238e2b54657933710fa1cfc35f918b16b502f6576808b157653245b7803180620a02045c2af00de2dc4140808b168d01be5a38709042e02f45b7806f15761abc4a6887110d64074061917d16c62b5490f9099095e2ce2061c21716de2aec1a38aed1aea56bc89a8aa080df085c05e8b6f23362bb4018c345018500b61d08030803f0d340168290802b02f407f801f00de0054038854315c501be038801f0a862b2a02cca3725ba0d94616401f80b2195c00f80d52612000c0b0835b205a0ffc1594059803e0354984800301c205841ad94c9205a016414683ff0b3a01ba00fc01f000a0d6c0a380e983f608d200fc01f000a106438680e328060d6c313920f004f23dc013893f28e9038606a8bf52612038404b86190c861c8c9558377000503868be816106b640b42e540d5803e0354984401f847a007c07094c901d603a456040eb81d215fc8be8ae9155215e405e86cd02c20bdc14b872d15be2b9c6568c5281d315fc05e816101d206548be9135155e03d42d0834105dd03a62bf80bd02c245f4553872d158e2fac56840e182c208f4330401f847a007c0708af0803f007c070d4a90b0e058414e4041832a2c9a00fc01f160e28c414689b71161007e583823d02c21bcc0b080e1008206941ac948919b6294430580bd0c4a1a942bb823d0e1a0eec0ae80e9189e1b340758bbd109643f43e587c91a5a25b42c68473054e192c349801e81d7082c13e8a0d23e2225c1e281b718da18ac41240e981c208f40b083bb02ba01040d283592912336c3058577017a1c340ca84ad0a822424239840d188204a43198205124e102c204853f18ba03a41a786e50c9612dc00f40e9832a254c256860b0e161a940748c7b04ba0bcc796895f1b964c140f2829e81c305845f98b1e817b03fc070871301790386070816101d6532455d40eb8682)) (q (ReplayFast.packedGroup 6 0xa4002856907fe055c19f8419001206741bb8381220e0a4c5148fe91f8e07ec7d28f9105ca092405e84230089011e20c8281008e287cae78cd2808f106402380e71da5011e0058419013a05f47b8816b2116045c0478083077a3312014c05f00763fec0028009031a195c19f921510e621d43f68789083e333c04f810b050237347ab80290316011c3048fc701a248f204fc05f0076485443987ed1ff63cdc2b5846b0916107403e84bf0a9e00cc596405f8aae195c146821b001209947c480d900be3f1a04acb71012a2ce42a6803a812b0ca45a38b71051a0254051828f018e15845ad918b0a9e21cc03e90b70c8a02442f18b62812b0ca474f838d0c8a122c17080c90ae2392c581819d0f9e331201dc03b168e04a404a8b1f14ca2cba01dc09502522d1c351803b22562c7c439882d0426577c5a0403b963e04a404a8b4722d221ac2e6807d25fe2d2c363863b20f20d7497f8b4b00fa18ec8b4887308320a040888e9f00760a3474d80090a5609142918a96812b04a457c80951696027c147906e813f001439d86470c822a5c5a18c131595025652d8af88107031c05a40778682046a02ec05d00d301c400981250a8604a2033c34d00cd0176009805d0a26058202ec013024a0254095805d01be025202ec0950026049409a83610242027c1b2813701b60d7402e80ff042a1b7c034837f067a09a4a6e80b700ee55ea034c215062a0c4c36f869d055213bc1f981bf00d237ac04180dc81b7004c092813b01ea036a07fcc1526a503d607f80f4825704d41b0812081eb04d41d28095002604941b0836501ea048207fc30d02de0a4207acdc5026d025609a80950026058204ac013024a017408f86350d9e475408d8127052e41e400981250d9e15e404a887e81b7151c038409f826a004c092835d06ca027c10a813680bb475c08d8013024a16d42d8811d022615dc09a86d3052e017483d887f024e02564b9812880bb025409a85b90b76004c092835d06ca04dc32680f5062a017403487c701b6037606e826c81eb025406fc35d12cd02568eb811b02420a642d881130b6a047400981250e0e04d4369836120f621fc6ed8127095a04a2009c013216e1eac07a811d226a04dc319813522fa047c07f95db01be04c498b91db208604841ae807d040a114c1294013a26a04dc3e5813300e20a0407b8013024100662ab834f07a6006404a84b709d604ac0af840d234a0b42099c7cb050204cc0909135002604da099c1290a7e150409d81a700f9004e009884b026903d609480f500e214fc97f813a81eb4cfc97f813b025212bc14080230c860484009836d017e04d409b873b109619ec08c407d80fa22c409c8133161231cc43880f506d62b1439a90bf0bf62c4c8bf85790dae2ab43d08973161904ce58a80f500fa01c499f891a825f2f5c14040f582722c2456283cb01ea2c6c81b949315222c546398873216e242c8be8b1281eb2b1409c8b090d5a2b7401a83cc80fb04e45628b0900fa21c443587b70b9a03d418c80f7163642541698aad025e01ec58b412f81ee007c28989d681ef0dac01140f581ea2c5403e886b203a17345628add07962e3c58d80230c6240dc8e8835d1522480c55640f580fa21ac2e6887116121ab4562870501ea2b741e5829b0652086c585826509561b645fe40f58e224cfc58d909515220da4297407d96122b148b48af301ea2c5403e8229162e0f2c548933f1636425443f87b705022ea48c58aad038e2c4207acc73161103ce289815c81ab0a4406a91db06ba40dc8be86db208647444e08377050204bc67092a5092a2ac454a94a515c1011654b8a93008a2a3a071cca1173230b206ac0230a26012a065c82b216e195c3278bd902c62ba4010c6c900410316150867329c102fe04b802280eb01d43548b0a80eb01d456284cd162501d627e86a30a7e459c5a14035868a0a02011d133004500ae03a8b688047208c0158023168900ae01193250879008e992802301960a449f193250046031485f8217000a02fc60a9185245e077c0158034817f0014004821727c64c9401180c5217e02fc66481cb01aa004c07a894b23b601ba06acf67049a3b82065c0cb27c64c9401180c5042e05ac06a918500550356002932518ca42fca5681df0069032e99280230521031607b922d000502fe54a8a970a962a4204fd1571a324552025c04b0521026e27e806f19bd024606280be80e71a8c97195e92bc900f6266803c805f01cc0178b4a80e7027c2898b2d0a2a13d400c8b6700e62dc40928b4b1a862db432284ad0ae2026c04881a904f22c1c4948b5e80e7144c5b8801916ce049427a85651a860a3c5b6402f813e144c017856505022c6c59684ad024a1c7427a8073098a1ff4400881110e253e48e2815b122e53f455f407396362cb4085810d157e0694065844901aa49a4672817100e605ac1978167129103566a584db09be214433040cb834a3a4471d8e6b02d649a415189491a9500be1408b1b013e15c40178762813f2d2c0658b1b0ad2158c2358513024a1c74596851504f62db4837849b160e027c13c8b5e8197144c5b8812509ea00642458b671a862db2056c0fd0501029e053819d2041029e6138a49190a053c74f8d7701a900fe186809280530b2401540259d0238d407180ad00524fac0038cd3046208ac0048f711e6e) (q (ReplayFast.packedGroup 6 0x4403f86f9000603b200ac30d00e2004c30680410e0a01743568c7310e621c4435882d1056005456c8b4b05361504256807d23962d9c2d8883916be25c45e981b7160e018c058828080c70cfc5d6827d02da225a00ac013223e005202ec07100ba447c03e8541163d0176596804180ce018c020830500262b8c56591c7152e425443e873f21da0172033c013060a04bc5654063802600d4182804100c6004c5718acb238e2a5c84a801710fa183439f92db163d018e19f804100261cac1828ae3159602645a391c7152e425443e873f00ce2d0c03180e880cf004c8e38a97212a0a8c49d805d8d7e2d02020c72b00820c140a8802680971cac00981050fde043a020c34d00260104023c101050101061828ab28057004c35786ad155d006e009870516ce2cf40508b2c802b292c03e4013802601740ae4013863204d40098119002a0174098804710fe2084a4b811b028604d40098119002a011c44090b7007e021400d890b023e01040154047807e011c84a8137060201f42a78128802b01740988047063204d4369801502360a8c0a1834b06ca565c10f86bf0225005609480470096011c3838129024e12b409a806900ba04c447a811f002604648ef8158802704a4023804b00ce004c1b4901a8027004c00a8047026a04dc033834d041e4af419d959d052a1a4c34e82f1023d019e0ad8247008e04a409a86d3026e0d94acb887d102653cc093404b8a9a04ea012c0850096019a00cc65700310036012800c80bf017c006403b80760032047c6570135023605a800c80af015c006401b80360032043c08f0019005e00b800c810b0a3400640838be6003203bc8230019019e39d800c80c716bc0064061a926003202dd0690019016697f800c80ab26dc0064053a1460032025c64500190116321800c80831904006403f8c36003201bc617001900ae335800c805300a40158a970e0e153c182813700fa183454986ad095a4b8c4358037151e477c54e85790d9e42443a7835d183d00de09b8a930d5a4b8c43585cd10e61fb44f18a4d12ee056c54d898d00de0d241d7402b99e22a92014ccf1152e2a942a68a94800f001c043401d8096008a00dc34b011d0036593800d0aae0114569811d0d5a44d454f801b16d2476c1b58aeb006a048a00dcad3001a155c08e86e7121201041b587350bf645fc55c8b97057a0a0442f83470f6a1e12002c005072100361408071001a00ac569801d1572043408e8aeb068a006c59b85130522016c0c6806080370474645801a803b0474575834523c22cdc1ab803f15a60d74aa7401baa9e2db41ae8022801b01c407b801b001a47842c4400d95a603dc5b6811d15720d1c0868247153e0d94107834d0f323c9c79282650006003200dc07101ee04745b4801b15720d1c8e188710f6e2ea4569401b96da04748e386d110fa1cfc8c580f8800f025409840058126000e1408375001600140038a6d17ce006c00182210f32338403b812080370dd40028007044e2f9a001c37506f20b5c34b828d012e22d40014007800e001414893dd02d600141ba8007051a0a4427a8029012e0de41ae820d19ca250c0728289003a021c1fe8b97028e006a003c375000a00dc6728479000d00de146809706ea0d740028037001609cc0758dcd27ba0294235947701a630d40c18f3d09a203bc59e813b1592183450e4037800a0de401b93dd1b9a439c83084ea806f4f74052402986ea002c1bc80051efa0a040bf8fc702ee060c7b18ec528ee4f742af8054800f00141bc86f5012e014c0058ce5041a29b44c0817f01ca49d421a822705aa001c79a80851e31001e0c08f85056a3cf47bb8e251f022afc1f380710bce07ac0788037000e3b9406685472279000e00180630205000e031800300160d141dd85490d36183413e89e32b6221f439f86b28007018c33a827300061bcc30692e304fa21cc546882b0c66196a001c063001627a40148675034a09cc02c8b6918660a2413e828b02920bac31e909511e6220443f887d011a1eac39f862925b6462c00185dd1986088405482510fc2400c5fb934903960cb4652816504de06d408a817280b319d4139862f24bd00a603186751942038c13e80588007018c00289a119ca2f9c0058dcd29fe4f7461a82d70006490c0148cdb068a0e1c50c8547194d018e48785db020e0de4651405386ea0cfc0318053217e4f8c8ed93250e5609cc0388087008e01f42a28b370ada2cd2031c0710dde01c41468063000a0196096874080c7063c022c30f16d9010e0ce806700ca1b9c2b2804505023a7c053806302ae3f1c79b813d008635dc37d81fb1f4a23447c881a31eae035c17481ba80cf01140ab9404808b011414080670aca00140b5851309ea00cc043802f1ee203cc363805b0c1a0b1a022c5650089019e002806680c7020c2b28005033a0e040b7828100c614440538067016500b605c802c811b2b6c1a2815481070ffc0ab87010a51011e00981248053053466d4025804a017c01d854f011a122c03e40258052001402f803b004a17c42fc90690e7601f42a7854b160e4bfc57b4025804a00a421f8281008e0d1411c8ada808f017c01480450076002c1bb8023160e153c170807c804b0114140856b092624840738024808b00141ff85690be60a4c0fd8e9f2b7a179c658876300f900a602f803b008e) (ReplayFast.packedGroup 5 0xe35686d905362f6c38f4001800633c400080710026005c426828119c20064037802100de004c6048871104200c402786f08063525c03740218026302443990b719e22a9c554812315120db436090bf0396550455b401980262134678807700b2014c89a835d0d8a1c64438886b1042407400c8a830dda12046e382f7156100660098abb15da480c550401780e2004c001806123b633c4000828119c2002c602837700c900561a3895c8013338400540038002010455f8ad9052e004c3578b4b00060cfc1a68af105021c6443580b11659000e00980410002011c55f400180060004020801300122bc48e38aa5002e2dc46de86a3002221c4410801505e61bb200ac0410006002457880010b3e0d2c0438085011a020c02b40118026462c07040098062004a001d17d00020164001800119e201c40098705002201f489a8015001218548dd84030a8a21cc5708b350fb22a52004c07d226a011439a835d002a02140048cf10e1e151457088c9119a2cd457b8a95053600fc0e8806d254a577477491cd1f4202bc17c82fb078643ca00ac06119e2004c5768b3916c62a842968833201200d4508401180020184038808b00e2004402e8b34802300040018071010a01540088af70a7e2be2008c6cd00261a8c30a912b058e21cc27e90b712160062001c00100c20214038801315aa1a8c0018ac90a8a120403e885f00aa1cfc8dd8ac2800701c488f8744800301c4009800300de000400880150042013c03a40218022000c03780150d96000400980710042023c604801300de21c441086ea80bb14fc5a1402180de004c59a8c81003344d454a40158002192439a80010dc20054008807106da0a0400c853f1591006667880130c1a14fc57080fd152900560008cf1002618345718acb050203f48188a968023000467880030026183400880150c921cd41b68ae3152e0a0407e8aca802b33c40378013226a2b2c00a8c81152d00460008cf10026000c03786a300e21c149718871104200442a0807d27ee2f640278019178e0056009860d153a02b45744011800201c400886490e6a006400a4011834a000425488a10026000c03786a325c621cc03880150022013a00ac54100f9004641590b719e201bc009860d0c9e2f640b480cb004202b454e40018026000c03786a300e21834020870515b223bc4758099181221cc43890b7105620844ef84cb00222d9c750894b0d52546c6a18581015619640e7814505c6141c23d800123f612c43a34011800601044ef86e500e222c400c80110cc1000e00185d913bd000e0388015000633c488f8a208007005436f81a500822bc4151834b288a)))) (q (q (ReplayFast.packedGroup 4 0x2b441a581ac803f18bc009860d000217f4028801ba622024200bc0010076000400a8025001900562a7807c801b000400981110019004659680010006001c33082a30696004443888011042031459e8005805e007a001c0010026017c3068003000a00548f085b1002e2cb45788b3d16ce1ab496d84ab0af221c405d8ad8802f000400a828123c200140104015850200140098ce1002e005455480cf154d005600b80130002017c015800519c22e1c43990b710e2000c08487b7100219fc00d80150b62236a00dc29705322b0200ac0130002017c31785c50d72155c4918015036e170c8cf8293074609947c486691b5e17b415240178026000402f802b000a33845c388710f6e002c00186b9165a2afc578829912560bcc2d88039003500160008003000a005c0098019069a011a002c30d069602042e18005038a0a4a00bc0010006263406082808007000c00b80010a26007a00bc2810026000c1618019068e0d3400540038002004c02f80170502009c5968b3d15e22d2c0018ad8804f0a0400b8021802603ec2a6801315c20d140678ac880330cac55f40178002478401585130026017c306828119c21c54148800b10e621ac0cd819d02de42dc41585cd00d600e443085bb0d0a0f0475086590182009c235800f0282215444b804b156d) (ReplayFast.packedGroup 3 0x4400980010006001c00b8b2d157e2b64604808910e1005e00980030132005c5638011155e0004001800700263024a508870802f000400180070d8e0044009854d1386302400a887310e221ac41587b70b9a41ec1ae8017003e006c84a8029004201ec00c4021802600041408c1517522adc1a783d323be12dca84802d04c5006e31780130c1a000420b801b15a1005e3638013181221ac2e6907b10e620ac85b860d0e0a177c03995412a86013412480c28023004c0008003000e1c141578011002e0264604854d002a21cc438886b1056173401080731172012456340218d8e005c83d835d003e471c01490950bea)) (q (ReplayFast.packedGroup 2 0x1e2358013000a1834001800100460db467880070086066c1bb8281001645f406a834500de2ba456084b51519001e0028001000602fc0198631052100160018001017e018401940038002000c003803b000a00340128014801b001c00680058002000c0038085002200ec007803700b6198400289d6800f) (q (ReplayFast.packedGroup 1 0x33c403c83770502002c2ec8008801700040018023001a0a0400e801300f20ddc0028cf100de002c1a28ae1007a2b02006c0050002000c05f86310065) (ReplayFast.packedGroup 0 0x1c00080030046003400e8013000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30221 : (runProg 6 (evenMask 217) (s30221,get4 s30221 0) p30221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h116 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30221 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1871,(R Z5373 u106 106),Z1871,Z1871⟩,⟨(R u117 Z2749 117),Z6254,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z175,Z3884,Z175,Z175⟩,⟨(R u86 Z1212 86),(R Z4899 u78 78),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2057,(R Z5505 u91 91),Z2057,Z2057⟩,⟨(R u57 Z2929 57),Z6630,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4214 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1417 u32 32),(R (R Z4998 u15 15) u79 79),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2254,Z5747,Z2254,Z2254⟩,⟨(R u116 Z3098 116),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z664,Z4512,Z664,Z664⟩,⟨(R u96 Z1644 96),(R Z5211 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5852,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3443,(R (R Z7467 u64 64) u128 128),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3757,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1105 86),(R (R Z4807 u78 78) u91 91),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1951,Z5407,Z1951,Z1951⟩,⟨(R u117 Z2785 117),(R (R Z6345 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4028 u78 78),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u57 Z1254 57),(R (R Z4934 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2079,(R Z5550 u106 106),Z2079,Z2079⟩,⟨Z2946,Z6716,Z2946,Z2946⟩⟩,⟨⟨Z493,Z4270,Z493,Z493⟩,⟨Z1461,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1461,Z1461⟩,⟨(R Z2290 u106 106),(R Z5772 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3205 u128 128),(R (R Z7117 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z811,(R Z4588 u106 106),Z811,Z811⟩,⟨Z1706,Z5234,Z1706,Z1706⟩,⟨Z2639,(R Z6016 u46 46),Z2639,Z2639⟩,⟨Z3501,(R (R Z7617 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3809,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1129,(R Z4850 u78 78),Z1129,Z1129⟩,⟨Z1975,(R Z5457 u91 91),Z1975,Z1975⟩,⟨(R u117 Z2833 117),(R (R Z6445 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4066 u15 15) u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1316,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1316,Z1316⟩,⟨(R Z2157 u46 46),Z5572,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2981 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4330 u91 91) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1506,(R (R (R Z5030 u15 15) u79 79) u109 109),Z1506,Z1506⟩,⟨(R u47 Z2403 47),(R Z5792 u109 109),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3335,(R (R Z7226 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u86 Z901 86),Z4674,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1765,Z5284,Z1765,Z1765⟩,⟨(R u116 Z2705 116),Z6106,(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3585,(R (R Z7722 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3860,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1166,(R Z4875 u78 78),Z1166,Z1166⟩,⟨(R Z2025 u111 111),(R (R Z5482 u91 91) u109 109),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u116 Z2891 116),Z6510,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4108 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1342,(R (R Z4970 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2224,Z5707,Z2224,Z2224⟩,⟨(R u121 Z3036 121),(R (R Z6931 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z619,Z4393,Z619,Z619⟩,⟨Z1566,(R (R Z5047 u15 15) u79 79),Z1566,Z1566⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5822 u109 109),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3386,(R (R Z7342 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z970,Z4730,Z970,Z970⟩,⟨(R u4 Z1822 4),Z5312,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),Z6188,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3641,(R (R Z7775 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1043 53),(R Z4782 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1888 53),(R Z5378 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2753,(R (R Z6289 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z188 1),(R (R (R Z3975 u15 15) u78 78) u79 79),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z4921 u15 15) u79 79),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2061,Z5525,Z2061,Z2061⟩,⟨(R u121 Z2933 121),(R (R Z6652 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z436,Z4230,Z436,Z436⟩,⟨(R u96 Z1431 96),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2264,(R (R Z5753 u106 106) u109 109),Z2264,Z2264⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7053,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4552,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5216 u91 91),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2581 u52 52),Z5862,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3456,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1115 86),(R Z4820 u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1961,Z5416,Z1961,Z1961⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6358,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4042 u78 78),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u121 Z1279 121),(R (R Z4938 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z5557,Z2083,Z2083⟩,⟨(R u57 Z2950 57),Z6732,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z523,(R Z4282 u109 109),Z523,Z523⟩,⟨Z1472,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1472,Z1472⟩,⟨(R Z2294 u106 106),(R Z5778 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3209,(R (R Z7136 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z823 1),Z4610,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,Z5261,Z1726,Z1726⟩,⟨(R u116 Z2648 116),Z6042,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3539,(R (R Z7651 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3828,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1134,(R (R Z4859 u78 78) u106 106),Z1134,Z1134⟩,⟨(R u47 Z1982 47),(R (R (R Z5465 u91 91) u106 106) u109 109),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2843 117),Z6462,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4085 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1326,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1326,Z1326⟩,⟨(R Z2162 u46 46),Z5583,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3001 57),(R (R Z6855 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4354 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R (R Z5034 u15 15) u79 79) u109 109),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u47 Z2409 47),Z5796,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3352,Z7248,Z3352,Z3352⟩⟩,⟨⟨Z914,Z4692,Z914,Z914⟩,⟨Z1789,Z5294,Z1789,Z1789⟩,⟨(R u116 Z2710 116),Z6122,(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3593,Z7733,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3868,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1176,(R (R Z4879 u78 78) u109 109),Z1176,Z1176⟩,⟨(R Z2029 u111 111),(R Z5489 u91 91),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u116 Z2904 116),Z6534,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4116 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1349,(R (R Z4974 u15 15) u79 79),Z1349,Z1349⟩,⟨(R Z2236 u111 111),(R Z5717 u109 109),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3062,(R (R Z6970 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4402,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1581 96),(R (R Z5051 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2498,(R Z5831 u109 109),Z2498,Z2498⟩,⟨Z3413,(R (R Z7376 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),(R Z5326 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),Z6208,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3647,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4793 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 Z1907 117),Z5385,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2758 53),Z6302,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3988 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1226 96),(R (R Z4926 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2067,Z5536,Z2067,Z2067⟩,⟨(R u121 Z2937 121),(R (R Z6672 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z462,Z4244,Z462,Z462⟩,⟨Z1436,(R (R Z5006 u15 15) u79 79),Z1436,Z1436⟩,⟨Z2273,(R (R Z5761 u106 106) u109 109),Z2273,Z2273⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7064 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4572 u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5221 u91 91),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u116 Z2600 116),Z5868,(R u116 Z2600 116),(R u116 Z2600 116)⟩,⟨Z3471,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1119 86),(R Z4840 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1965,(R Z5425 u91 91),Z1965,Z1965⟩,⟨(R u53 Z2809 53),Z6378,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4054 u15 15) u79 79),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1290,(R (R Z4943 u15 15) u79 79),Z1290,Z1290⟩,⟨(R u57 Z2100 57),(R Z5562 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2954 57),(R Z6744 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z546,Z4302,Z546,Z546⟩,⟨Z1485,(R (R Z5022 u15 15) u79 79),Z1485,Z1485⟩,⟨Z2388,(R Z5784 u106 106),Z2388,Z2388⟩,⟨(R Z3259 u128 128),(R (R Z7157 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4638 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1738,Z5267,Z1738,Z1738⟩,⟨(R u116 Z2694 116),Z6062,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3550,(R Z7674 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3835,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1151,(R (R Z4864 u78 78) u106 106),Z1151,Z1151⟩,⟨Z1990,(R (R Z5473 u91 91) u109 109),Z1990,Z1990⟩,⟨(R u117 Z2847 117),Z6474,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4090 u15 15) u79 79) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1331,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1331,Z1331⟩,⟨(R u47 Z2196 47),(R Z5671 u106 106),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3011 57),(R (R Z6877 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4366 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u86 Z1531 86),(R (R Z5038 u15 15) u79 79),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u47 Z2418 47),Z5809,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3359,(R (R Z7264 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z935,Z4702,Z935,Z935⟩,⟨Z1805,Z5299,Z1805,Z1805⟩,⟨(R u116 Z2716 116),(R Z6154 u46 46),(R u116 Z2716 116),(R u116 Z2716 116)⟩,⟨Z3602,(R Z7737 u46 46),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3876,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1180,(R Z4886 u78 78),Z1180,Z1180⟩,⟨Z2038,(R Z5494 u91 91),Z2038,Z2038⟩,⟨(R u57 Z2917 57),(R Z6554 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4120 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1367,(R (R Z4978 u15 15) u79 79),Z1367,Z1367⟩,⟨(R Z2240 u111 111),(R Z5725 u109 109),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3076 u52 52),(R (R Z7000 u64 64) u128 128),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4413,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5055 u15 15) u79 79),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z5835 u109 109),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3420,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),Z5339,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),(R (R Z6229 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3689,(R (R Z7822 u64 64) u128 128),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),(R Z4798 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,(R Z5396 u109 109),Z1924,Z1924⟩,⟨(R u117 Z2781 117),Z6322,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4010 u78 78) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1242 57),(R (R Z4930 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2073,(R (R Z5543 u106 106) u109 109),Z2073,Z2073⟩,⟨(R u121 Z2942 121),(R (R Z6688 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4253 u91 91),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1447,(R (R Z5010 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2278,(R (R Z5766 u106 106) u109 109),Z2278,Z2278⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7081 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4582 u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1692 65),Z5228,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,Z5970,Z2611,Z2611⟩,⟨Z3489,Z7588,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3801,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1125 86),(R Z4845 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1971,(R Z5451 u91 91),Z1971,Z1971⟩,⟨(R u53 Z2819 53),Z6422,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z323,(R (R (R Z4061 u15 15) u79 79) u91 91),Z323,Z323⟩,⟨Z1305,(R (R Z4948 u15 15) u79 79),Z1305,Z1305⟩,⟨(R (R Z2131 u106 106) u109 109),Z5568,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2974 121),(R Z6775 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4313 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1497,(R (R Z5026 u15 15) u79 79),Z1497,Z1497⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5788 u106 106),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3317,(R (R Z7187 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z879,(R Z4648 u109 109),Z879,Z879⟩,⟨Z1761,(R Z5274 u106 106),Z1761,Z1761⟩,⟨(R u116 Z2700 116),Z6082,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3570,Z7688,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3841,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1161,(R (R Z4868 u78 78) u109 109),Z1161,Z1161⟩,⟨Z2009,(R Z5478 u91 91),Z2009,Z2009⟩,⟨(R (R Z2880 u52 52) u64 64),(R (R Z6491 u64 64) u128 128),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4100 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1337,(R (R (R Z4965 u15 15) u79 79) u91 91),Z1337,Z1337⟩,⟨(R u47 Z2208 47),Z5701,(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨(R u57 Z3015 57),(R (R Z6900 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4378,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1539 96),(R (R Z5043 u15 15) u79 79),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u47 Z2459 47),(R Z5817 u109 109),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3380,Z7297,Z3380,Z3380⟩⟩,⟨⟨Z966,Z4718,Z966,Z966⟩,⟨Z1815,Z5306,Z1815,Z1815⟩,⟨(R u53 Z2722 53),Z6174,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3620,(R (R Z7753 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3880,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4892 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2047,(R Z5501 u91 91),Z2047,Z2047⟩,⟨(R u57 Z2922 57),(R Z6585 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4198,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1403,(R (R (R Z4994 u15 15) u79 79) u109 109),Z1403,Z1403⟩,⟨Z2245,Z5735,Z2245,Z2245⟩,⟨Z3088,(R (R Z7021 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z657,Z4419,Z657,Z657⟩,⟨(R u96 Z1637 96),(R Z5198 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5845,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3427,Z7423,Z3427,Z3427⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5359,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u117 Z2744 117),Z6238,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3694,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R (R Z4774 u78 78) u106 106),Z1023,Z1023⟩,⟨(R u53 Z1874 53),(R (R Z5374 u106 106) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2750 117),Z6270,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3886,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1213 96),(R Z4900 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2058,(R Z5506 u91 91),Z2058,Z2058⟩,⟨(R u121 Z2930 121),Z6634,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4216 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1418,(R (R Z4999 u15 15) u79 79),Z1418,Z1418⟩,⟨Z2256,Z5750,Z2256,Z2256⟩,⟨(R Z3101 u128 128),Z7038,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z666,Z4520,Z666,Z666⟩,⟨(R u96 Z1646 96),(R (R Z5212 u91 91) u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5856,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3445,(R (R Z7473 u64 64) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1108 86),(R (R Z4809 u78 78) u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1952,Z5411,Z1952,Z1952⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6346 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z250,(R Z4032 u78 78),Z250,Z250⟩,⟨(R u121 Z1268 121),(R (R Z4935 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2080,(R Z5551 u109 109),Z2080,Z2080⟩,⟨(R u57 Z2947 57),Z6719,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4274 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1469,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1469,Z1469⟩,⟨(R Z2291 u106 106),(R Z5773 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3206 u128 128),(R (R Z7127 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4592 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5251,Z1712,Z1712⟩,⟨(R u116 Z2645 116),(R (R Z6026 u64 64) u128 128),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3503,(R (R Z7622 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3823,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1130,(R (R Z4851 u78 78) u109 109),Z1130,Z1130⟩,⟨Z1976,(R Z5458 u91 91),Z1976,Z1976⟩,⟨(R u117 Z2834 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4068 u15 15) u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1317,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1317,Z1317⟩,⟨(R Z2158 u46 46),Z5573,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z2998 u106 106),(R (R Z6828 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4338 u91 91) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1507,(R (R (R Z5031 u15 15) u79 79) u109 109),Z1507,Z1507⟩,⟨(R u47 Z2404 47),(R Z5793 u109 109),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3337,(R (R Z7237 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u86 Z903 86),Z4682,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1771,(R Z5289 u109 109),Z1771,Z1771⟩,⟨(R u116 Z2706 116),Z6110,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3586,(R Z7723 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3861,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1167,(R (R Z4876 u78 78) u109 109),Z1167,Z1167⟩,⟨Z2026,(R (R Z5484 u91 91) u109 109),Z2026,Z2026⟩,⟨Z2895,(R (R Z6529 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4110 u15 15) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1343,(R (R (R Z4971 u15 15) u79 79) u109 109),Z1343,Z1343⟩,⟨Z2225,(R Z5708 u106 106),Z2225,Z2225⟩,⟨(R u121 Z3037 121),Z6934,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4395,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1568,(R (R Z5048 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2491,(R Z5823 u109 109),Z2491,Z2491⟩,⟨Z3388,(R (R Z7352 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),(R (R Z5317 u91 91) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2731 53),Z6190,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3642,(R (R Z7781 u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4783 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u53 Z1891 53),(R Z5379 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2754 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z3976 u15 15) u78 78) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R (R Z4922 u15 15) u79 79) u91 91),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2064,Z5526,Z2064,Z2064⟩,⟨(R u121 Z2934 121),Z6654,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z440,Z4234,Z440,Z440⟩,⟨(R u96 Z1432 96),(R (R Z5003 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2266,(R Z5754 u106 106),Z2266,Z2266⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7056,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4556 u106 106),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5218 u91 91),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R Z2582 u52 52),Z5863,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3458,(R (R Z7511 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1116 86),(R Z4822 u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1962,Z5417,Z1962,Z1962⟩,⟨Z2806,Z6362,Z2806,Z2806⟩⟩,⟨⟨(R u86 Z270 86),(R Z4043 u78 78),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u121 Z1280 121),(R (R Z4940 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),Z5558,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2951 57),Z6733,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4290,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1473,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1473,Z1473⟩,⟨(R u47 Z2308 47),(R Z5781 u106 106),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3211,(R (R Z7144 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z840 65),Z4620,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z5262,Z1729,Z1729⟩,⟨(R u116 Z2649 116),Z6050,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3540,(R (R Z7659 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3829,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1135,(R (R (R Z4860 u78 78) u106 106) u109 109),Z1135,Z1135⟩,⟨Z1984,(R (R Z5469 u91 91) u106 106),Z1984,Z1984⟩,⟨(R u117 Z2844 117),Z6466,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4086 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1328,(R (R (R (R Z4958 u15 15) u79 79) u91 91) u109 109),Z1328,Z1328⟩,⟨Z2189,Z5585,Z2189,Z2189⟩,⟨(R u57 Z3002 57),(R (R Z6868 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4358 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1527 96),(R (R (R Z5035 u15 15) u79 79) u109 109),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u47 Z2412 47),Z5798,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3353,Z7250,Z3353,Z3353⟩⟩,⟨⟨Z917,Z4694,Z917,Z917⟩,⟨Z1790,Z5295,Z1790,Z1790⟩,⟨(R u116 Z2713 116),Z6126,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3594,Z7734,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3873,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1177,(R (R Z4882 u78 78) u109 109),Z1177,Z1177⟩,⟨Z2030,(R Z5490 u91 91),Z2030,Z2030⟩,⟨(R Z2909 u128 128),Z6542,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4117 u15 15) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1352,(R (R Z4975 u15 15) u79 79),Z1352,Z1352⟩,⟨(R Z2237 u111 111),Z5718,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3073 u52 52) u64 64),(R (R Z6981 u64 64) u128 128),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4405,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1583 96),(R (R Z5052 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z5832 u109 109),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3415,(R Z7384 u46 46),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),(R Z5330 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),Z6210,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3651,(R Z7799 u46 46),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1062 117),(R Z4794 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1909 117),(R Z5390 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2759 53),Z6306,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z3990 u78 78) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1228 96),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2070,Z5539,Z2070,Z2070⟩,⟨(R u121 Z2938 121),(R Z6674 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z464,Z4246,Z464,Z464⟩,⟨(R u96 Z1438 96),(R (R Z5007 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2274,(R (R Z5762 u106 106) u109 109),Z2274,Z2274⟩,⟨Z3158,(R (R Z7067 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4574 u106 106),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1659,Z5224,Z1659,Z1659⟩,⟨(R u116 Z2601 116),Z5871,(R u116 Z2601 116),(R u116 Z2601 116)⟩,⟨Z3472,(R (R Z7577 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3786,Z35,Z35⟩,⟨(R u86 Z1121 86),(R (R Z4841 u78 78) u109 109),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1966,(R Z5427 u91 91),Z1966,Z1966⟩,⟨(R u53 Z2810 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4056 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1299,(R (R (R Z4944 u15 15) u79 79) u109 109),Z1299,Z1299⟩,⟨(R u57 Z2102 57),(R Z5563 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2955 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4305,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1490,(R (R Z5023 u15 15) u79 79),Z1490,Z1490⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5785 u106 106),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7159 u46 46),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4641 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,(R Z5270 u106 106),Z1744,Z1744⟩,⟨(R u116 Z2695 116),Z6074,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3563,(R (R Z7677 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3837,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1155,(R (R Z4865 u78 78) u106 106),Z1155,Z1155⟩,⟨(R u47 Z1995 47),(R Z5474 u91 91),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2848 117),(R Z6478 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4092 u15 15) u79 79) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1334,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1334,Z1334⟩,⟨Z2198,Z5687,Z2198,Z2198⟩,⟨(R u57 Z3012 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4367 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1533,(R (R Z5039 u15 15) u79 79),Z1533,Z1533⟩,⟨(R u47 (R Z2425 u15 15) 47),Z5813,(R u47 (R Z2425 u15 15) 47),(R u47 (R Z2425 u15 15) 47)⟩,⟨Z3373,(R Z7274 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z938,Z4706,Z938,Z938⟩,⟨Z1808,Z5300,Z1808,Z1808⟩,⟨(R u116 Z2717 116),(R (R Z6166 u64 64) u128 128),(R u116 Z2717 116),(R u116 Z2717 116)⟩,⟨Z3610,(R (R Z7740 u64 64) u128 128),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3877,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,(R Z4887 u78 78),Z1182,Z1182⟩,⟨Z2040,(R Z5495 u91 91),Z2040,Z2040⟩,⟨(R u57 Z2918 57),(R Z6556 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4190,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,(R (R Z4991 u15 15) u79 79),Z1394,Z1394⟩,⟨(R Z2241 u111 111),(R Z5730 u109 109),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3077 u52 52) u64 64),(R (R Z7008 u64 64) u128 128),(R (R Z3077 u52 52) u64 64),(R (R Z3077 u52 52) u64 64)⟩⟩,⟨⟨Z653,Z4414,Z653,Z653⟩,⟨(R u96 Z1633 96),(R (R Z5056 u15 15) u79 79),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z5836 u109 109),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3422,Z7399,Z3422,Z3422⟩⟩,⟨⟨(R u68 Z1004 68),(R (R (R (R Z4743 u15 15) u78 78) u79 79) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z5353 u106 106),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u117 Z2741 117),(R (R Z6230 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3690,(R (R Z7826 u64 64) u128 128),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1069 117),(R (R Z4799 u78 78) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,Z5397,Z1937,Z1937⟩,⟨(R u117 Z2782 117),Z6326,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4011 u78 78) u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1248 57),(R (R Z4931 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2076,(R Z5545 u106 106),Z2076,Z2076⟩,⟨(R u121 Z2943 121),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4254 u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1450,(R (R Z5011 u15 15) u79 79),Z1450,Z1450⟩,⟨Z2285,(R (R Z5767 u106 106) u109 109),Z2285,Z2285⟩,⟨(R (R Z3182 u46 46) u64 64),Z7084,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4583 u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1694 65),Z5229,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z5990,Z2613,Z2613⟩,⟨Z3493,(R Z7593 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3803,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1126 86),(R Z4847 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1972,(R Z5452 u91 91),Z1972,Z1972⟩,⟨(R u53 Z2820 53),Z6424,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R (R Z4062 u15 15) u79 79) u91 91),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1311,(R (R Z4949 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2138,Z5569,Z2138,Z2138⟩,⟨(R u121 Z2976 121),(R (R Z6778 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4314 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1498,(R (R Z5027 u15 15) u79 79),Z1498,Z1498⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5789 u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3319,Z7191,Z3319,Z3319⟩⟩,⟨⟨(R Z885 u22 22),Z4650,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1762 u106 106),(R Z5275 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2701 116),(R Z6086 u46 46),(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3575,(R (R Z7696 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3854,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1162,(R Z4870 u78 78),Z1162,Z1162⟩,⟨Z2010,(R Z5479 u91 91),Z2010,Z2010⟩,⟨(R (R Z2881 u52 52) u64 64),(R (R Z6492 u64 64) u128 128),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4103 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1338,(R (R Z4967 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2217,Z5704,Z2217,Z2217⟩,⟨(R u121 Z3026 121),Z6904,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z599,(R Z4382 u106 106),Z599,Z599⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R Z5044 u15 15) u79 79),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u47 Z2461 47),(R Z5819 u109 109),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3382,(R (R Z7306 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R Z967 u91 91),Z4719,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1816,Z5308,Z1816,Z1816⟩,⟨(R u53 Z2724 53),Z6182,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3633,(R (R Z7758 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3881,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4893 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2050,(R Z5502 u91 91),Z2050,Z2050⟩,⟨(R u57 Z2926 57),(R (R Z6597 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4206,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1404,(R (R Z4995 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2247,Z5736,Z2247,Z2247⟩,⟨(R u116 Z3092 116),(R Z7023 u46 46),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z658,(R Z4474 u106 106),Z658,Z658⟩,⟨(R u96 Z1638 96),Z5201,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5846,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3428,(R (R Z7433 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),(R (R (R Z4747 u15 15) u78 78) u79 79),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u68 Z1862 68),Z5362,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),Z6242,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3696,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3713,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1038 53),(R (R Z4776 u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),(R Z5375 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2751 117),(R Z6278 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3935 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1216 96),(R Z4902 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2059,(R Z5507 u91 91),Z2059,Z2059⟩,⟨(R u121 Z2931 121),(R Z6638 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4220,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1419 u32 32),(R (R Z5000 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2258,Z5751,Z2258,Z2258⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7042,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z669,Z4538,Z669,Z669⟩,⟨(R u96 Z1649 96),(R Z5213 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5859,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3451,(R (R Z7478 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1110 86),(R (R Z4810 u78 78) u91 91),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1954,Z5413,Z1954,Z1954⟩,⟨(R u117 Z2787 117),(R (R Z6348 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4038 u78 78),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u121 Z1270 121),(R (R Z4936 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2081,Z5555,Z2081,Z2081⟩,⟨(R u57 Z2948 57),(R Z6727 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4275 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1470,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1470,Z1470⟩,⟨(R Z2292 u106 106),(R Z5775 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3207 u128 128),Z7128,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4596,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1720,Z5257,Z1720,Z1720⟩,⟨(R u116 Z2646 116),Z6034,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3505,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3826,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1131,(R Z4852 u78 78),Z1131,Z1131⟩,⟨Z1977,(R Z5461 u91 91),Z1977,Z1977⟩,⟨(R u117 Z2835 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z334,(R (R Z4076 u15 15) u79 79),Z334,Z334⟩,⟨Z1322,(R (R (R Z4955 u15 15) u79 79) u91 91),Z1322,Z1322⟩,⟨(R Z2159 u46 46),Z5576,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2999,(R (R Z6838 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z566 4),(R Z4346 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1510,(R (R (R Z5032 u15 15) u79 79) u109 109),Z1510,Z1510⟩,⟨(R u47 Z2406 47),(R Z5794 u109 109),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3341,Z7238,Z3341,Z3341⟩⟩,⟨⟨Z905,Z4686,Z905,Z905⟩,⟨Z1782,(R Z5291 u109 109),Z1782,Z1782⟩,⟨(R u116 Z2707 116),Z6114,(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨Z3589,(R (R Z7726 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3862,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1169,(R (R Z4877 u78 78) u109 109),Z1169,Z1169⟩,⟨(R Z2027 u111 111),(R (R Z5485 u91 91) u109 109),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u116 Z2897 116),(R (R Z6530 u64 64) u128 128),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4112 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1346,(R (R Z4972 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2230,(R Z5715 u106 106),Z2230,Z2230⟩,⟨(R u121 Z3039 121),(R (R Z6945 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4397,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1571,(R (R Z5049 u15 15) u79 79),Z1571,Z1571⟩,⟨Z2493,(R Z5824 u109 109),Z2493,Z2493⟩,⟨Z3390,(R (R Z7361 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),(R Z5320 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),Z6194,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3644,(R (R Z7786 u64 64) u128 128),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4787 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1900 117),(R Z5380 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2755 53),(R (R Z6292 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3982 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z4923 u15 15) u79 79),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2065,Z5530,Z2065,Z2065⟩,⟨(R u121 Z2935 121),(R Z6658 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z459,Z4238,Z459,Z459⟩,⟨(R u96 Z1433 96),(R (R (R Z5004 u15 15) u79 79) u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2267,(R Z5759 u106 106),Z2267,Z2267⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7058,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z758,(R Z4566 u106 106),Z758,Z758⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5219 u91 91),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2585,Z5865,Z2585,Z2585⟩,⟨Z3469,(R (R Z7530 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1117 86),(R Z4825 u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1963,(R (R Z5421 u91 91) u106 106),Z1963,Z1963⟩,⟨(R u53 Z2807 53),Z6370,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4046 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1282 u91 91),(R (R Z4941 u15 15) u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2089 57),(R Z5559 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2952 57),Z6738,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4294,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1476,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1476,Z1476⟩,⟨(R u47 Z2310 47),(R Z5782 u106 106),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R Z3233 u64 64),(R Z7148 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4630 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,Z5263,Z1734,Z1734⟩,⟨Z2665,Z6052,Z2665,Z2665⟩,⟨Z3546,(R (R Z7666 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3830,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1137,(R (R Z4861 u78 78) u106 106),Z1137,Z1137⟩,⟨(R u47 Z1986 47),(R (R Z5470 u91 91) u106 106),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2845 117),Z6468,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4087 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1329,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1329,Z1329⟩,⟨Z2191,Z5586,Z2191,Z2191⟩,⟨(R u57 Z3003 57),(R Z6870 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4362 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R Z5036 u15 15) u79 79),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u47 Z2413 47),Z5800,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3355,Z7252,Z3355,Z3355⟩⟩,⟨⟨Z926,Z4698,Z926,Z926⟩,⟨Z1802,Z5296,Z1802,Z1802⟩,⟨(R u116 Z2714 116),Z6130,(R u116 Z2714 116),(R u116 Z2714 116)⟩,⟨Z3595,Z7735,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3874,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1178,(R Z4883 u78 78),Z1178,Z1178⟩,⟨Z2032,(R Z5492 u91 91),Z2032,Z2032⟩,⟨(R u57 Z2914 57),Z6546,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4118 u15 15) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1358,(R (R Z4976 u15 15) u79 79),Z1358,Z1358⟩,⟨(R Z2238 u111 111),Z5723,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3074 u52 52) u64 64),(R (R Z6991 u64 64) u128 128),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4406,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1588 96),(R (R Z5053 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2502 u111 111),(R Z5833 u109 109),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3417,(R (R Z7387 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),Z5333,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),Z6214,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3675,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1064 117),(R Z4795 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1913 117),(R Z5391 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2761 53),Z6310,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3993 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1235,(R (R Z4928 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2071,Z5541,Z2071,Z2071⟩,⟨(R u121 Z2940 121),(R (R Z6685 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z469,Z4250,Z469,Z469⟩,⟨(R u96 Z1439 96),(R (R Z5008 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2275,(R (R Z5764 u106 106) u109 109),Z2275,Z2275⟩,⟨(R (R Z3179 u46 46) u64 64),Z7071,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4578 u106 106),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u1 Z1663 1),(R Z5225 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2602 116),Z5958,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3475,Z7578,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3787,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1123 86),(R Z4842 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1968,(R Z5428 u91 91),Z1968,Z1968⟩,⟨(R u53 Z2817 53),Z6410,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4058 u15 15) u79 79),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1300,(R (R Z4945 u15 15) u79 79),Z1300,Z1300⟩,⟨(R u121 Z2123 121),(R Z5564 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2956 57),Z6764,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4306,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1495,(R (R Z5024 u15 15) u79 79),Z1495,Z1495⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5786 u106 106),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7162 u64 64) u128 128),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z859,(R Z4644 u109 109),Z859,Z859⟩,⟨Z1750,(R Z5271 u106 106),Z1750,Z1750⟩,⟨(R u116 Z2697 116),Z6076,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3564,(R (R Z7681 u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3839,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1157,(R (R Z4866 u78 78) u106 106),Z1157,Z1157⟩,⟨Z2004,(R Z5476 u91 91),Z2004,Z2004⟩,⟨Z2857,(R (R Z6489 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4094 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1335,(R (R (R Z4963 u15 15) u79 79) u91 91),Z1335,Z1335⟩,⟨(R u47 Z2202 47),Z5691,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u57 Z3013 57),Z6885,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4368 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u86 Z1535 86),(R (R Z5040 u15 15) u79 79),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u47 (R Z2426 u15 15) 47),Z5814,(R u47 (R Z2426 u15 15) 47),(R u47 (R Z2426 u15 15) 47)⟩,⟨Z3375,(R (R Z7282 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z956,Z4708,Z956,Z956⟩,⟨Z1813,Z5302,Z1813,Z1813⟩,⟨(R u116 Z2718 116),(R (R Z6168 u64 64) u128 128),(R u116 Z2718 116),(R u116 Z2718 116)⟩,⟨Z3611,(R (R Z7747 u64 64) u128 128),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3878,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1189,(R Z4888 u78 78),Z1189,Z1189⟩,⟨Z2041,(R Z5498 u91 91),Z2041,Z2041⟩,⟨(R u57 Z2920 57),(R (R Z6568 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4194 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1396,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1396,Z1396⟩,⟨Z2242,(R Z5731 u109 109),Z2242,Z2242⟩,⟨(R (R Z3078 u52 52) u64 64),(R (R Z7015 u64 64) u128 128),(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨Z654,Z4417,Z654,Z654⟩,⟨(R u96 Z1634 96),(R Z5193 u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2506 u128 128),Z5841,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3424,Z7400,Z3424,Z3424⟩⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u68 Z1857 68),Z5356,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),(R (R Z6232 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3691,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3750,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1103 86),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z1945 u46 46),Z5401,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6330,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z228,(R (R Z4012 u78 78) u106 106),Z228,Z228⟩,⟨(R u57 Z1250 57),(R (R Z4932 u15 15) u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2077,(R Z5547 u106 106),Z2077,Z2077⟩,⟨(R u121 Z2944 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4257,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1453,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1453,Z1453⟩,⟨Z2287,(R Z5768 u106 106),Z2287,Z2287⟩,⟨(R Z3183 u46 46),(R (R Z7106 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4584 u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1698 65),Z5231,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u52 52),Z6006,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3495,(R (R Z7596 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3806,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1127 86),(R Z4848 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1973,(R Z5453 u91 91),Z1973,Z1973⟩,⟨(R u53 Z2821 53),Z6426,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R (R Z4063 u15 15) u79 79) u91 91),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1312,(R (R Z4950 u15 15) u79 79),Z1312,Z1312⟩,⟨Z2140,Z5570,Z2140,Z2140⟩,⟨(R u121 Z2977 121),Z6781,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4322 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1499,(R (R Z5028 u15 15) u79 79),Z1499,Z1499⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5790 u109 109),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3323,(R (R Z7201 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R Z890 u22 22),Z4652,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R Z1763 u106 106),(R Z5276 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2703 116),(R (R Z6098 u64 64) u128 128),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3577,(R (R Z7704 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3858,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1163,(R Z4871 u78 78),Z1163,Z1163⟩,⟨Z2013,(R Z5480 u91 91),Z2013,Z2013⟩,⟨(R Z2882 u52 52),Z6494,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4104 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1339,(R (R Z4968 u15 15) u79 79),Z1339,Z1339⟩,⟨Z2219,Z5705,Z2219,Z2219⟩,⟨(R u121 Z3027 121),(R (R Z6916 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z609,Z4387,Z609,Z609⟩,⟨Z1553,(R (R Z5045 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u47 Z2463 47),(R Z5820 u109 109),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3384,Z7309,Z3384,Z3384⟩⟩,⟨⟨(R Z968 u91 91),Z4720,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1817,Z5309,Z1817,Z1817⟩,⟨(R u53 Z2725 53),Z6184,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3635,(R (R Z7762 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3882,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z4896 u78 78),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2052,(R Z5503 u91 91),Z2052,Z2052⟩,⟨(R u57 Z2927 57),(R (R Z6598 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4210,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1409,(R (R Z4996 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2248,Z5737,Z2248,Z2248⟩,⟨(R u116 Z3093 116),(R (R Z7026 u64 64) u128 128),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z660,Z4488,Z660,Z660⟩,⟨(R u96 Z1640 96),Z5206,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5848,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3430,(R (R Z7443 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u116 (R u68 Z1863 68) 116),(R Z5365 u109 109),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u117 Z2747 117),Z6246,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3725,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1041 53),(R Z4778 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1885 53),(R Z5376 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2752 117),(R Z6280 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3967,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1217 96),(R Z4903 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2060,(R Z5508 u91 91),Z2060,Z2060⟩,⟨(R u121 Z2932 121),(R (R Z6650 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4222 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1420 u32 32),(R (R Z5001 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2259,Z5752,Z2259,Z2259⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7052 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4542,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 Z1653 96),(R (R Z5214 u91 91) u109 109),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2560,Z5861,Z2560,Z2560⟩,⟨Z3454,(R (R Z7482 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3775,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1114 86),(R (R Z4812 u78 78) u91 91),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1959,Z5414,Z1959,Z1959⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6350,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4041 u78 78),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u121 Z1271 121),(R (R (R Z4937 u15 15) u79 79) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2082,Z5556,Z2082,Z2082⟩,⟨(R u57 Z2949 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z517,(R Z4281 u109 109),Z517,Z517⟩,⟨Z1471,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1471,Z1471⟩,⟨Z2293,(R Z5777 u106 106),Z2293,Z2293⟩,⟨(R Z3208 u128 128),(R Z7133 u46 46),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u1 Z819 1),Z4606,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1723,(R Z5258 u106 106),Z1723,Z1723⟩,⟨(R u116 Z2647 116),Z6036,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3538,(R (R Z7642 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3827,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1132,(R Z4858 u78 78),Z1132,Z1132⟩,⟨Z1978,(R Z5463 u91 91),Z1978,Z1978⟩,⟨(R u117 Z2836 117),Z6454,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4080 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1325,(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),Z1325,Z1325⟩,⟨(R Z2161 u46 46),Z5582,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3000 57),(R (R Z6847 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4350 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1519,(R (R (R Z5033 u15 15) u79 79) u109 109),Z1519,Z1519⟩,⟨(R u47 Z2407 47),(R Z5795 u109 109),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3351,(R (R Z7247 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u86 Z908 86),Z4690,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1787,Z5292,Z1787,Z1787⟩,⟨(R u116 Z2709 116),Z6118,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3591,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3866,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1172,(R (R Z4878 u78 78) u109 109),Z1172,Z1172⟩,⟨(R Z2028 u111 111),(R (R Z5487 u91 91) u109 109),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2901,(R (R Z6532 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4114 u15 15) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1347,(R (R Z4973 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2235,(R Z5716 u106 106),Z2235,Z2235⟩,⟨Z3052,(R (R Z6958 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4398,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5050 u15 15) u79 79),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2495,(R Z5827 u109 109),Z2495,Z2495⟩,⟨Z3412,(R (R Z7369 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),(R Z5323 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),Z6206,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3645,(R (R Z7790 u64 64) u128 128),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4789 u78 78) u106 106),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1903 117),(R Z5381 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2756 53),Z6298,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3985 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u86 Z1224 86),(R (R Z4925 u15 15) u79 79),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2066,Z5531,Z2066,Z2066⟩,⟨(R u121 Z2936 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z461,Z4242,Z461,Z461⟩,⟨Z1435,(R (R Z5005 u15 15) u79 79),Z1435,Z1435⟩,⟨Z2268,(R Z5760 u106 106),Z2268,Z2268⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7062,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4570 u106 106),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5220 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u116 Z2598 116),Z5867,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3470,(R (R Z7538 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1118 86),(R (R Z4839 u78 78) u106 106),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1964,(R Z5422 u91 91),Z1964,Z1964⟩,⟨(R u53 Z2808 53),Z6374,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z291,(R Z4048 u78 78),Z291,Z291⟩,⟨Z1288,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1288,Z1288⟩,⟨(R u57 Z2095 57),(R Z5560 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2953 57),Z6740,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4298,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1479,(R (R (R Z5021 u15 15) u79 79) u109 109),Z1479,Z1479⟩,⟨(R Z2320 u46 46),(R Z5783 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7151 u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4634 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1736,Z5265,Z1736,Z1736⟩,⟨(R u116 Z2693 116),Z6054,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3548,(R (R Z7672 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3833,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1146,(R (R Z4862 u78 78) u106 106),Z1146,Z1146⟩,⟨(R u47 Z1988 47),(R (R Z5472 u91 91) u106 106),(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u117 Z2846 117),Z6470,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4088 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1330,(R (R (R Z4960 u15 15) u79 79) u91 91),Z1330,Z1330⟩,⟨(R u47 Z2194 47),(R Z5670 u106 106),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z3010 57),(R (R Z6873 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4365 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1530 96),(R (R Z5037 u15 15) u79 79),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u47 Z2415 47),Z5801,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3357,(R (R Z7256 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z932,Z4700,Z932,Z932⟩,⟨Z1803,Z5297,Z1803,Z1803⟩,⟨(R u116 Z2715 116),Z6146,(R u116 Z2715 116),(R u116 Z2715 116)⟩,⟨Z3596,Z7736,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3875,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1179,(R Z4885 u78 78),Z1179,Z1179⟩,⟨Z2033,(R Z5493 u91 91),Z2033,Z2033⟩,⟨(R u57 Z2916 57),Z6550,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z387,(R (R Z4119 u15 15) u79 79),Z387,Z387⟩,⟨Z1363,(R (R Z4977 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2239,Z5724,Z2239,Z2239⟩,⟨(R Z3075 u64 64),(R Z6997 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4410,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1594,(R (R Z5054 u15 15) u79 79),Z1594,Z1594⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z5834 u109 109),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3418,(R (R Z7391 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),Z5336,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2739 117),(R Z6218 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3677,(R Z7819 u46 46),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1065 117),(R Z4797 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1919 u109 109),(R Z5393 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2780 117),Z6318,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4004 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z4929 u15 15) u79 79) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2072,(R Z5542 u106 106),Z2072,Z2072⟩,⟨(R u121 Z2941 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4252,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1444 u91 91),(R (R Z5009 u15 15) u79 79),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2276,(R (R Z5765 u106 106) u109 109),Z2276,Z2276⟩,⟨(R Z3180 u64 64),Z7072,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4581 u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u65 Z1689 65),(R Z5227 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,Z5966,Z2605,Z2605⟩,⟨Z3488,(R (R Z7587 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3789,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1124 86),(R Z4843 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1970,(R Z5430 u91 91),Z1970,Z1970⟩,⟨(R u53 Z2818 53),Z6414,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z317,(R (R Z4060 u15 15) u79 79),Z317,Z317⟩,⟨Z1302,(R (R Z4947 u15 15) u79 79),Z1302,Z1302⟩,⟨(R u121 Z2125 121),Z5566,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2973 121),Z6769,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4310,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1496,(R (R Z5025 u15 15) u79 79),Z1496,Z1496⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5787 u106 106),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3263 u111 111),(R (R (R Z7169 u46 46) u64 64) u128 128),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z864,(R Z4646 u109 109),Z864,Z864⟩,⟨(R Z1760 u106 106),(R Z5273 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 Z2699 116),Z6078,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3566,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3840,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1158,(R (R Z4867 u78 78) u106 106),Z1158,Z1158⟩,⟨Z2007,(R Z5477 u91 91),Z2007,Z2007⟩,⟨Z2859,(R (R Z6490 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4096 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1336,(R (R (R Z4964 u15 15) u79 79) u91 91),Z1336,Z1336⟩,⟨(R u47 Z2207 47),Z5697,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z3014 57),(R Z6897 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4374,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R (R Z5041 u15 15) u79 79),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2454,Z5815,Z2454,Z2454⟩,⟨Z3376,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R Z964 u91 91),Z4714,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1814,Z5305,Z1814,Z1814⟩,⟨(R u53 Z2721 53),Z6170,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3613,Z7749,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3879,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1192,(R Z4890 u78 78),Z1192,Z1192⟩,⟨Z2044,(R Z5500 u91 91),Z2044,Z2044⟩,⟨(R u57 Z2921 57),Z6578,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4196 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1398,(R (R Z4993 u15 15) u79 79),Z1398,Z1398⟩,⟨Z2243,Z5732,Z2243,Z2243⟩,⟨(R u116 Z3086 116),(R Z7018 u46 46),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z655,Z4418,Z655,Z655⟩,⟨(R u96 Z1635 96),Z5194,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5842,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3425,(R (R Z7410 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4745 u15 15) u78 78) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),Z5357,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2743 117),Z6234,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3692,(R (R Z7836 u64 64) u128 128),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1104 86),(R (R Z4806 u78 78) u91 91),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z1949 u46 46),Z5402,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2784 117),(R Z6334 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z243,(R Z4016 u78 78),Z243,Z243⟩,⟨(R u57 Z1253 57),(R (R Z4933 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2078,(R Z5548 u106 106),Z2078,Z2078⟩,⟨(R u121 Z2945 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4258,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1455,(R (R (R (R Z5013 u15 15) u79 79) u106 106) u109 109),Z1455,Z1455⟩,⟨(R Z2289 u106 106),(R Z5771 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7114 u46 46),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4586 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1700 65),Z5233,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),(R Z6014 u46 46),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3498,(R (R Z7604 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3808,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1128 86),(R (R Z4849 u78 78) u106 106),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1974,(R Z5455 u91 91),Z1974,Z1974⟩,⟨(R u53 Z2822 53),Z6430,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z330,(R (R (R Z4064 u15 15) u79 79) u91 91),Z330,Z330⟩,⟨Z1313,(R (R Z4951 u15 15) u79 79),Z1313,Z1313⟩,⟨Z2151,Z5571,Z2151,Z2151⟩,⟨(R u121 Z2979 121),Z6783,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4326 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1500,(R (R (R Z5029 u15 15) u79 79) u109 109),Z1500,Z1500⟩,⟨(R u47 Z2402 47),(R Z5791 u109 109),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3331,Z7217,Z3331,Z3331⟩⟩,⟨⟨(R u86 Z895 86),Z4672,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R Z1764 u106 106),Z5283,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u116 Z2704 116),(R (R Z6100 u64 64) u128 128),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3583,(R (R Z7711 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3859,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1165,(R Z4872 u78 78),Z1165,Z1165⟩,⟨(R Z2024 u111 111),(R (R Z5481 u91 91) u109 109),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2883 u64 64),Z6508,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4106 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1340,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1340,Z1340⟩,⟨Z2223,Z5706,Z2223,Z2223⟩,⟨(R u121 Z3028 121),(R Z6928 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z618,(R Z4390 u109 109),Z618,Z618⟩,⟨Z1564,(R (R Z5046 u15 15) u79 79),Z1564,Z1564⟩,⟨Z2472,(R Z5821 u109 109),Z2472,Z2472⟩,⟨Z3385,(R (R Z7319 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R Z969 u91 91),Z4722,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1818,Z5311,Z1818,Z1818⟩,⟨(R u53 Z2726 53),Z6186,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3637,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3883,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1211 86),(R Z4897 u78 78),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2055,(R Z5504 u91 91),Z2055,Z2055⟩,⟨(R u57 Z2928 57),(R (R Z6626 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4212,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1415 u32 32),(R (R Z4997 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2253,Z5742,Z2253,Z2253⟩,⟨Z3094,(R (R Z7030 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z663,Z4502,Z663,Z663⟩,⟨(R u96 Z1643 96),Z5207,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5851,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3441,(R (R Z7452 u64 64) u128 128),Z3441,Z3441⟩⟩,⟨⟨(R u116 (R u68 Z1015 68) 116),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5372,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u117 Z2748 117),Z6250,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30221 ok30221)
