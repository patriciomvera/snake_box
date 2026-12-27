import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s38385 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195163) (lf 1153024869035114522) (lf 90117)) (node (lf 158336117121040) (lf 6711672839) (lf 158336117121040) (lf 158336117121040)) (node (lf 139100905971885) (lf 126456320278586) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892455) (lf 1022407286104293408) (lf 1892455) (lf 1892455))) (node (node (lf 1384601) (lf 3342663) (lf 1153022670817132582) (lf 1384601)) (node (lf 15637749925) (lf 119857371545690) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 14630649946) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 1022421581634715708) (lf 7315693645) (lf 7315693645))) (node (node (lf 3422724115) (lf 3375485) (lf 1153040264614051902) (lf 3422724115)) (node (lf 105015105904783) (lf 981880382318624814) (lf 105015105904783) (lf 105015105904783)) (node (lf 5839167571) (lf 981902373222563926) (lf 5839167571) (lf 5839167571)) (node (lf 16980582645) (lf 1153003977374351372) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550660251) (lf 12483338298) (lf 12550660251) (lf 12550660251)) (node (lf 9002857885867424645268) (lf 981883681524891700) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297584074776) (lf 140752723214348) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2089087) (lf 972891878251495438) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335431) (lf 3227943) (lf 1153012774809681952) (lf 1335431)) (node (lf 1351717) (lf 94568603877420) (lf 1351717) (lf 1351717)) (node (lf 139650796044446) (lf 963872581281824826) (lf 139650796044446) (lf 139650796044446)) (node (lf 57731273498697) (lf 1022418281489170468) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13624270987) (lf 3359067) (lf 8560118009296671146032) (lf 13624270987)) (node (lf 11745452171) (lf 1135043456143425656) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 136354877866086) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 124808530001988) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182981044251920580612) (lf 136348368306183) (lf 140752388227166) (lf 10182981044251920580612)) (node (lf 11216124826914660876304) (lf 138550143057966) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12544308434414017740820) (lf 9298276023513268551766) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712130775) (lf 7010555458514021908492) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319067) (lf 14362386518) (lf 1319067) (lf 1319067)) (node (lf 66524279136281) (lf 102261292744758) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696389844702937114) (lf 140752723230734) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445881521099734106302) (lf 936838892378947604) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1351813) (lf 3424565) (lf 936857584882204704) (lf 1351813)) (node (lf 56628003282983) (lf 981886983952089146) (lf 56628003282983) (lf 56628003282983)) (node (lf 55531042054213) (lf 1144016568390123578) (lf 55531042054213) (lf 55531042054213)) (node (lf 909421) (lf 1022425978204897318) (lf 909421) (lf 909421))) (node (node (lf 1171471) (lf 3359079) (lf 1153040263674527792) (lf 1171471)) (node (lf 103915460059301) (lf 981879282806997036) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980237) (lf 1035940071327137868) (lf 13758980237) (lf 13758980237)) (node (lf 974931) (lf 17181925584) (lf 974931) (lf 974931))) (node (node (lf 963857191877664902) (lf 963865986829303854) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12550840499) (lf 9150620984139798331438) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 138546787516512) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641238745) (lf 1153030365653811212) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1548429) (lf 15436144742) (lf 1548429) (lf 1548429)) (node (lf 34638710399003) (lf 117653516222518) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701911) (lf 1044959918052671508) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 1044949472692207636) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335889) (lf 3178813) (lf 1153022670682914852) (lf 335889)) (node (lf 2751782949) (lf 1144026466142371916) (lf 2751782949) (lf 2751782949)) (node (lf 14430052551) (lf 15435874388) (lf 14430052551) (lf 14430052551)) (node (lf 1958115) (lf 140749300326448) (lf 1958115) (lf 1958115))) (node (node (lf 2214731789) (lf 3506545) (lf 1153025970828460092) (lf 2214731789)) (node (lf 8707709976289488437388) (lf 94564443127852) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966988943) (lf 119853479051348) (lf 14966988943) (lf 14966988943)) (node (lf 2056371) (lf 936826797213990924) (lf 2056371) (lf 2056371))) (node (node (lf 14563877015) (lf 1135006071204577332) (lf 14563877015) (lf 14563877015)) (node (lf 101716973740197) (lf 136351522422836) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 1022398488668962828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007675) (lf 1153009475066789902) (lf 1007675) (lf 1007675))) (node (node (lf 122606218076303) (lf 1144026464598868044) (lf 122606218076303) (lf 122606218076303)) (node (lf 9224227823600260169882) (lf 7516979254) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 193520556818464) (lf 1044959918186889238) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244303) (lf 936849887629606934) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548871) (lf 3211553) (lf 999913476821073946) (lf 548871)) (node (lf 10805829777) (lf 9060614240) (lf 10805829777) (lf 10805829777)) (node (lf 1564735) (lf 139650460008506) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 1022420480244023328) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1138699) (lf 3375445) (lf 1153025969352065062) (lf 1138699)) (node (lf 8560118009301034123428) (lf 10604118112) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270277) (lf 819296) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 1022435875286089788) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403094675) (lf 3473789) (lf 1153030369411907652) (lf 10403094675)) (node (lf 8781442908838841073806) (lf 102266258800686) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 117654455844950) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 6051252709085342334988) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550627467) (lf 918836583665713159) (lf 12550627467) (lf 12550627467)) (node (lf 34638441930775) (lf 1144013269855109172) (lf 34638441930775) (lf 34638441930775)) (node (lf 136354006221000) (lf 1022401787338113038) (lf 136354006221000) (lf 136354006221000)) (node (lf 14093884496544902529086) (lf 1153049057485979662) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597579) (lf 3375405) (lf 936845490254118944) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 95668115505198) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 9371909862027747311674) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227497) (lf 1022425978070679588) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1155085) (lf 3490139) (lf 7305793455477668479024) (lf 1155085)) (node (lf 1417261) (lf 98967589650476) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 16912449648) (lf 14698504387) (lf 14698504387)) (node (lf 17114718383) (lf 140752723673156) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147957909) (lf 136350046150776) (lf 1153049062452035672) (lf 12147957909)) (node (lf 97318457409704) (lf 1035923578652622894) (lf 97318457409704) (lf 97318457409704)) (node (lf 48934106587159) (lf 1035947767908565082) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 1153018271025725452) (lf 2039929) (lf 2039929))) (node (node (lf 12684845197) (lf 14630821978) (lf 12684845197) (lf 12684845197)) (node (lf 94300641405253634983526424) (lf 14630469686) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14967070875) (lf 1022405086275698708) (lf 14967070875) (lf 14967070875)) (node (lf 141304359002361) (lf 936845489448812564) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 188423) (lf 3522871) (lf 140751448309792) (lf 188423)) (node (lf 88859811084653856798556166) (lf 1294420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 119860458373196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909411) (lf 1044959919260631078) (lf 909411) (lf 909411))) (node (node (lf 1215997189164187654) (lf 3539303) (lf 936852088934596664) (lf 1215997189164187654)) (node (lf 130304007577765) (lf 117659287601196) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906513101) (lf 1135019264605716556) (lf 15906513101) (lf 15906513101)) (node (lf 679987) (lf 1044959922616074328) (lf 679987) (lf 679987))) (node (node (lf 2214797335) (lf 98965106638900) (lf 2214797335) (lf 2214797335)) (node (lf 12550824083) (lf 1035926877187260468) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 1144040757645852772) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956185273) (lf 8191327223218675843084) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 105014166282395) (lf 16643981317) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178124558541550665754) (lf 139646433132598) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245099679) (lf 1022405086409916438) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227913) (lf 1153049057888632852) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79791760605869320014184452) (lf 3309887) (lf 936856485638996004) (lf 79791760605869320014184452)) (node (lf 3288670245) (lf 10604019796) (lf 3288670245) (lf 3288670245)) (node (lf 15503777987) (lf 17046683732) (lf 15503777987) (lf 15503777987)) (node (lf 1859787) (lf 1022420481854636088) (lf 1859787) (lf 1859787))) (node (node (lf 10805715087) (lf 3473779) (lf 999913479102775356) (lf 10805715087)) (node (lf 34637904994319) (lf 963864884700430380) (lf 34637904994319) (lf 34637904994319)) (node (lf 14966907023) (lf 136347495694420) (lf 14966907023) (lf 14966907023)) (node (lf 9224480056518695862450) (lf 5903624713299868942348) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416458905) (lf 102263507337270) (lf 12416458905) (lf 12416458905)) (node (lf 103916265447589) (lf 918833287546896436) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882133) (lf 1022407284762116108) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056379) (lf 6936723447322287325198) (lf 2056379) (lf 2056379))) (node (node (lf 122608365592727) (lf 6711574535) (lf 122608365592727) (lf 122608365592727)) (node (lf 68723570860077) (lf 136347495727158) (lf 68723570860077) (lf 68723570860077)) (node (lf 843875) (lf 1022408385213284378) (lf 843875) (lf 843875)) (node (lf 3195157) (lf 1153025968278323222) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286739) (lf 3522851) (lf 6493992592248802672672) (lf 286739)) (node (lf 87650737709102135901454371) (lf 126452897726564) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 69823216672815) (lf 9298077849736501100602) (lf 69823216672815) (lf 69823216672815)) (node (lf 135805189808295) (lf 124808529707040) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2885902347) (lf 3408215) (lf 1044949473900167206) (lf 2885902347)) (node (lf 3154468899) (lf 126454441230436) (lf 3154468899) (lf 3154468899)) (node (lf 15638143177) (lf 16912449632) (lf 15638143177) (lf 15638143177)) (node (lf 138554371571884) (lf 140754334220348) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 12013723795) (lf 3383707) (lf 1153043563551637572) (lf 12013723795)) (node (lf 1450033) (lf 11677630510) (lf 1450033) (lf 1450033)) (node (lf 981902380672499858) (lf 1144031961552781398) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523800679) (lf 936836692818788364) (lf 8523800679) (lf 8523800679))) (node (node (lf 120407194820755) (lf 13690830853) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638307581975) (lf 1144013269855141940) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117012018962432152) (lf 1022413881966198798) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141304358953199) (lf 936833394820726804) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 1153022670414479392) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 1294390) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624729795) (lf 9298140900131284402234) (lf 13624729795) (lf 13624729795)) (node (lf 136904835915977) (lf 1044959919126413348) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017446539126980612) (lf 3473761) (lf 8560181059691454447664) (lf 81000834017446539126980612)) (node (lf 33538393350157) (lf 810742497369554988) (lf 33538393350157) (lf 33538393350157)) (node (lf 1495254455082893380) (lf 139654889193596) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1657386792662171696) (lf 1044959921408114758) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10256777027746147745798) (lf 11543814188) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 97318323159184) (lf 9150548926545760272430) (lf 97318323159184) (lf 97318323159184)) (node (lf 48934106488855) (lf 1144034160576168026) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164280) (lf 8560117989505461846028) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12684894357) (lf 786439) (lf 12684894357) (lf 12684894357)) (node (lf 136901614280857) (lf 917558) (lf 136901614280857) (lf 136901614280857)) (node (lf 16980336845) (lf 1022418280415428628) (lf 16980336845) (lf 16980336845)) (node (lf 17249059064) (lf 936852086518677524) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 1237127) (lf 3277113) (lf 6936768495413189017636) (lf 1237127)) (node (lf 127005338443943) (lf 1294436) (lf 127005338443943) (lf 127005338443943)) (node (lf 112163408068740) (lf 13691125836) (lf 112163408068740) (lf 112163408068740)) (node (lf 811083) (lf 1022420481317765168) (lf 811083) (lf 811083))) (node (node (lf 10671480971) (lf 3457387) (lf 936856486981173304) (lf 10671480971)) (node (lf 103915460010125) (lf 126455380754476) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480269) (lf 9371981929517390020684) (lf 15906480269) (lf 15906480269)) (node (lf 2007267) (lf 140752723886174) (lf 2007267) (lf 2007267))) (node (node (lf 3825410069) (lf 12080701492) (lf 3825410069) (lf 3825410069)) (node (lf 33538930286629) (lf 112162266251316) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 1144052852273938532) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360888) (lf 1153002877996924942) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122606352326807) (lf 16912449541) (lf 122606352326807) (lf 122606352326807)) (node (lf 105016045559987) (lf 117655261069366) (lf 105016045559987) (lf 105016045559987)) (node (lf 17114587351) (lf 1022418280549646358) (lf 17114587351) (lf 17114587351)) (node (lf 3178765) (lf 6789122477532624715798) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1646727) (lf 3227973) (lf 140751448342564) (lf 1646727)) (node (lf 7046832169) (lf 981902377114878038) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 126458199326806) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 1022424879901212728) (lf 1663147) (lf 1663147))) (node (node (lf 14026940557) (lf 3375481) (lf 1153043563014766652) (lf 14026940557)) (node (lf 97318524510351) (lf 1144008871808598060) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074081079438) (lf 136347495727188) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8121131093) (lf 7231790286609372577804) (lf 8121131093) (lf 8121131093))) (node (node (lf 50031738707987) (lf 1105974) (lf 50031738707987) (lf 50031738707987)) (node (lf 134702591025301) (lf 98962758074420) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332425) (lf 1022420478901846028) (lf 53332287332425) (lf 53332287332425)) (node (lf 1711436586065756220) (lf 936845489046159374) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 8191210140627843104918) (lf 117654455762951) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1423205656064065580) (lf 1135043453861691446) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1859779) (lf 1022424877887946778) (lf 1859779) (lf 1859779)) (node (lf 3326229) (lf 8191327228716233981974) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 6789149504627947126816) (lf 1204357)) (node (lf 11476983971) (lf 1117019160351539302) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866527) (lf 102262098264122) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870067985174806694) (lf 140752723378208) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476770955) (lf 3211609) (lf 1153040263003439142) (lf 11476770955)) (node (lf 12550774955) (lf 1117019162029260902) (lf 12550774955) (lf 12550774955)) (node (lf 6107521035) (lf 16643981412) (lf 6107521035) (lf 6107521035)) (node (lf 7584210991) (lf 1044959920871243838) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 1153049061244076102) (lf 7748434236364146507923)) (node (lf 62125695672361) (lf 11677761582) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972254741) (lf 9150621006130030886998) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 1153011673955860492) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539877081226) (lf 688133) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515577) (lf 1116991671688364084) (lf 1515577) (lf 1515577)) (node (lf 52232909840411) (lf 1022425976594284558) (lf 52232909840411) (lf 52232909840411)) (node (lf 141304358887615) (lf 936836693355659284) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 303109) (lf 3211569) (lf 7305793446681575456800) (lf 303109)) (node (lf 810740302977712260) (lf 138549069316150) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1613893) (lf 1035930175722520634) (lf 1613893) (lf 1613893)) (node (lf 128108541313192) (lf 1022418281623388198) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 13758472331) (lf 3391845) (lf 1044949474571255856) (lf 13758472331)) (node (lf 90673421238057828838834188) (lf 9371756731943835041836) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1495254455082844172) (lf 8486484170782192386124) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 958563) (lf 127558584238184) (lf 958563) (lf 958563))) (node (node (lf 118208171532435) (lf 95666437537838) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187619) (lf 95665028628526) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151126) (lf 139646433263712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456473) (lf 936856484028383244) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1548449) (lf 819207) (lf 1548449) (lf 1548449)) (node (lf 1116994424494424216) (lf 981896874993221686) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16913219788) (lf 1022425976996937748) (lf 16913219788) (lf 16913219788)) (node (lf 3227907) (lf 8191237155624174780436) (lf 3227907) (lf 3227907)))) (node (node (node (lf 139271) (lf 3440955) (lf 1153018272636338212) (lf 139271)) (node (lf 1035920284480454790) (lf 16912728188) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12027736542807803314182) (lf 14362001492) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1958125) (lf 124808529838128) (lf 1958125) (lf 1958125))) (node (node (lf 1187857) (lf 3408241) (lf 1044949475108126776) (lf 1187857)) (node (lf 8707709976289488486564) (lf 139649520484396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027415695) (lf 117654455763028) (lf 14027415695) (lf 14027415695)) (node (lf 2023635) (lf 5903597691702104670220) (lf 2023635) (lf 2023635))) (node (node (lf 5973155865) (lf 98964972798004) (lf 5973155865) (lf 5973155865)) (node (lf 93091568025198314593337380) (lf 12080382004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571270) (lf 124807724097604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854496202495295672) (lf 1153006176531857422) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 87421577519247) (lf 17046741118) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227824150620029098) (lf 119854284357686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1144036915530088606) (lf 1022425977131155478) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3293453) (lf 7305658333195195957270) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1646725) (lf 3211591) (lf 8560081975002093977638) (lf 1646725)) (node (lf 12416524455) (lf 1117010365936238678) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 139652339056726) (lf 5973286981) (lf 5973286981)) (node (lf 8389533805) (lf 1022435875017654328) (lf 8389533805) (lf 8389533805))) (node (node (lf 7674638256168252850316) (lf 3473785) (lf 1044949475510779966) (lf 7674638256168252850316)) (node (lf 105015240155279) (lf 98967723868206) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432137) (lf 1144040757645852756) (lf 14027432137) (lf 14027432137)) (node (lf 8389566517) (lf 6124994649384040972300) (lf 8389566517) (lf 8389566517))) (node (node (lf 1270064576834265106) (lf 126452897726518) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9002857885867424759972) (lf 8043744285419708792884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426865689) (lf 124808529543180) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249050861) (lf 1153024868229808142) (lf 17249050861) (lf 17249050861))) (node (node (lf 1318945) (lf 117656804786262) (lf 1318945) (lf 1318945)) (node (lf 12685107373) (lf 117660227125306) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076773038304280644) (lf 1022439171539320858) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277079) (lf 936836693758312474) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 90119) (lf 3244315) (lf 936853186432974874) (lf 90119)) (node (lf 1297089471455625232) (lf 126450683084807) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16980091061) (lf 12483166266) (lf 16980091061) (lf 16980091061)) (node (lf 57731273252903) (lf 1022408385615937568) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1646745) (lf 3375437) (lf 1153024869840420902) (lf 1646745)) (node (lf 12416589993) (lf 1135026963469008986) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 136354072559706) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 1022424880169648188) (lf 7315693613) (lf 7315693613))) (node (node (lf 5570207763) (lf 3391869) (lf 8560289153779092930622) (lf 5570207763)) (node (lf 105015105872015) (lf 95664222945326) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107603027) (lf 981902374027870294) (lf 6107603027) (lf 6107603027)) (node (lf 16712114357) (lf 6493947545257412608012) (lf 16712114357) (lf 16712114357))) (node (node (lf 14698143899) (lf 12482723847) (lf 14698143899) (lf 14698143899)) (node (lf 31339772796967) (lf 9150566944242804670516) (lf 31339772796967) (lf 31339772796967)) (node (lf 103972048137830297449857048) (lf 140754333827084) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 69826975096895) (lf 140751448162318) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1597575) (lf 3260711) (lf 6789194540624220913696) (lf 1597575)) (node (lf 55528894275619) (lf 981879287370694700) (lf 55528894275619) (lf 55528894275619)) (node (lf 1144019321196232862) (lf 963872581550260282) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66528037642343) (lf 1022420480512458788) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476885643) (lf 3391835) (lf 1153022671488221232) (lf 11476885643)) (node (lf 12550758563) (lf 1144050655398183032) (lf 12550758563) (lf 12550758563)) (node (lf 1663171) (lf 138553901154406) (lf 1663171) (lf 1663171)) (node (lf 1958119) (lf 1022435875822960708) (lf 1958119) (lf 1958119))) (node (node (lf 83418980840614172431630340) (lf 1294469) (lf 140753059315816) (lf 83418980840614172431630340)) (node (lf 97318524526761) (lf 139649654702126) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308436063486509076) (lf 119853479100506) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17114783975) (lf 7231916387398939181068) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094669) (lf 14362001415) (lf 10403094669) (lf 10403094669)) (node (lf 66524279119913) (lf 13690830902) (lf 66524279119913) (lf 66524279119913)) (node (lf 12765696388194831515674) (lf 140754333843470) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445881521099733975230) (lf 1153011674492731412) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1613957) (lf 3473717) (lf 8560181050895361425440) (lf 1613957)) (node (lf 56628003266595) (lf 102265185402938) (lf 56628003266595) (lf 56628003266595)) (node (lf 55531042086981) (lf 9298276008120105762874) (lf 55531042086981) (lf 55531042086981)) (node (lf 893027) (lf 124808529756198) (lf 893027) (lf 893027))) (node (node (lf 1215980696489771014) (lf 3408231) (lf 8560289146082511536176) (lf 1215980696489771014)) (node (lf 95119232770189) (lf 102266124582956) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432133) (lf 1144026463994642508) (lf 14027432133) (lf 14027432133)) (node (lf 974899) (lf 999917871176597592) (lf 974899) (lf 974899))) (node (node (lf 963857191810515078) (lf 1035923580867362862) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12148170915) (lf 12080037940) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 1135043453861691488) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905641238713) (lf 972891878117277708) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 846764701211852940) (lf 917509) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 33539064422427) (lf 6711574582) (lf 33539064422427) (lf 33539064422427)) (node (lf 69825364451415) (lf 140752723279892) (lf 69825364451415) (lf 69825364451415)) (node (lf 3383707) (lf 140751448211476) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598033) (lf 3244349) (lf 936852087592419364) (lf 598033)) (node (lf 3288670247) (lf 117658348077140) (lf 3288670247) (lf 3288670247)) (node (lf 15503794375) (lf 917588) (lf 15503794375) (lf 15503794375)) (node (lf 2056431) (lf 140752723509296) (lf 2056431) (lf 2056431))) (node (node (lf 3288473613) (lf 3359091) (lf 1153029269363392572) (lf 3288473613)) (node (lf 1433647) (lf 94565516869676) (lf 1433647) (lf 1433647)) (node (lf 16040730767) (lf 119854284357716) (lf 16040730767) (lf 16040730767)) (node (lf 1859795) (lf 1152999579327774732) (lf 1859795) (lf 1859795))) (node (node (lf 10805780629) (lf 1144013269854748677) (lf 10805780629) (lf 10805780629)) (node (lf 101716973740181) (lf 138550545711156) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 1022399588180606988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 6936714440123032567822) (lf 2072827) (lf 2072827))) (node (node (lf 122608365592731) (lf 117656804573268) (lf 122608365592731) (lf 122608365592731)) (node (lf 1548349) (lf 136347495694390) (lf 1548349) (lf 1548349)) (node (lf 193520556769312) (lf 140752723296278) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260687) (lf 1153024868766679062) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155659) (lf 3244321) (lf 1044949473094860826) (lf 155659)) (node (lf 88521290481808) (lf 136347495694343) (lf 88521290481808) (lf 88521290481808)) (node (lf 34638576148527) (lf 8043699252721969889338) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805324288167) (lf 1022421579755667488) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1006739467) (lf 3424597) (lf 8191237165519779430438) (lf 1006739467)) (node (lf 1400875) (lf 136350046027872) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 15435874400) (lf 15638012101) (lf 15638012101)) (node (lf 16980484301) (lf 1022439173821022268) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013707411) (lf 3506557) (lf 140751448604740) (lf 12013707411)) (node (lf 8781505959783715651726) (lf 8043618181331607306286) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 1035945568885276758) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 6125039685380314759180) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111115) (lf 102263507681338) (lf 14698111115) (lf 14698111115)) (node (lf 65425170178103) (lf 1035926877187637300) (lf 65425170178103) (lf 65425170178103)) (node (lf 119311374549144) (lf 1022405085873045518) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902398014) (lf 5903633724897170210836) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335443) (lf 3440941) (lf 1153018272367902752) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 1035923582410866734) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13356277955) (lf 981886979791339578) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 124808529739812) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42334217707533) (lf 3318163) (lf 936856486444302384) (lf 42334217707533)) (node (lf 26941055131661) (lf 7527082324569524437036) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504331) (lf 17046683760) (lf 14698504331) (lf 14698504331)) (node (lf 1958063) (lf 124808530018374) (lf 1958063) (lf 1958063))) (node (node (lf 810731505810817156) (lf 138549069406332) (lf 1153049062854688862) (lf 810731505810817156)) (node (lf 797232803100295312) (lf 1116988373153251374) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775721031) (lf 1117012562409193562) (lf 52232775721031) (lf 52232775721031)) (node (lf 66528440295481) (lf 7231952416195958210572) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1269901) (lf 14630838362) (lf 1269901) (lf 1269901)) (node (lf 11511308765289750265880) (lf 786486) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14698569931) (lf 1022407285298987028) (lf 14698569931) (lf 14698569931)) (node (lf 141304291885304) (lf 1153018271562596372) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 319495) (lf 3178809) (lf 1153043561135718432) (lf 319495)) (node (lf 88859811120682653817520134) (lf 14362591318) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943860034904068) (lf 13690994764) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1007727) (lf 140752723427366) (lf 1007727) (lf 1007727))) (node (node (lf 96217938927759) (lf 3309929) (lf 1153024871048380472) (lf 96217938927759)) (node (lf 103915728511117) (lf 119858310889516) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027432077) (lf 1144026463994675276) (lf 14027432077) (lf 14027432077)) (node (lf 111830139851395718072385586) (lf 140751984681048) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410071) (lf 12080021509) (lf 3825410071) (lf 3825410071)) (node (lf 837768498751226002) (lf 102266661453876) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441649815) (lf 136347495825508) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956054201) (lf 1153043559793541132) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 122606352326811) (lf 16644087928) (lf 122606352326811) (lf 122606352326811)) (node (lf 94905178124558541550600218) (lf 981902372551442486) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114587355) (lf 1022407285433204758) (lf 17114587355) (lf 17114587355)) (node (lf 3260681) (lf 936833394954944534) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187975) (lf 3350935) (lf 1153029267752779812) (lf 1187975)) (node (lf 3825541157) (lf 10604118100) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 119861129461846) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859755) (lf 855785090914435128) (lf 1859755) (lf 1859755))) (node (node (lf 11879456911) (lf 3506547) (lf 1044949475376562236) (lf 11879456911)) (node (lf 34637770711055) (lf 9371909854331165917228) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040845455) (lf 138546787385428) (lf 16040845455) (lf 16040845455)) (node (lf 2007157) (lf 6051198665889813790732) (lf 2007157) (lf 2007157))) (node (node (lf 14563942553) (lf 442373) (lf 14563942553) (lf 14563942553)) (node (lf 103916265447573) (lf 9371864822732938641460) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348809) (lf 1022408384273760268) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 936839991487938574) (lf 2072701) (lf 2072701))) (node (node (lf 122608365592719) (lf 136347495596039) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570810925) (lf 1117019159478976566) (lf 68723570810925) (lf 68723570810925)) (node (lf 811075) (lf 1022413882771505178) (lf 811075) (lf 811075)) (node (lf 3227925) (lf 8191237156723686408214) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548899) (lf 3178789) (lf 936838893184253984) (lf 548899)) (node (lf 11208532131) (lf 136348368306276) (lf 11208532131) (lf 11208532131)) (node (lf 1432213954964668462) (lf 9371864826031473524794) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 9076870068535266394310) (lf 1022435873407041568) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5033385995) (lf 3424599) (lf 140751448358950) (lf 5033385995)) (node (lf 3959808043) (lf 10604118116) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 17046683744) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1022424880303865918) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 3408255) (lf 1153049061109858372) (lf 14161207443)) (node (lf 62125695688749) (lf 117659421818926) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972369477) (lf 1035945568885309526) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523800663) (lf 1153009474932572172) (lf 8523800663) (lf 8523800663))) (node (node (lf 102815008776331) (lf 13691297868) (lf 102815008776331) (lf 102815008776331)) (node (lf 93696104730989123407855654) (lf 1035926877858742324) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136354006106264) (lf 1022418280012775438) (lf 136354006106264) (lf 136354006106264)) (node (lf 141304358953183) (lf 1153006176934510612) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1089541) (lf 3440943) (lf 936852087323983904) (lf 1089541)) (node (lf 99517413531813) (lf 112160789856310) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161600707) (lf 9371927876426256826426) (lf 14161600707) (lf 14161600707)) (node (lf 136904835915945) (lf 140752723410980) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887797121270128132100) (lf 3490145) (lf 1153030368069730352) (lf 9887797121270128132100)) (node (lf 33538124849165) (lf 810742497637990444) (lf 33538124849165) (lf 33538124849165)) (node (lf 1495237412451287052) (lf 112156629172300) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657386792662138928) (lf 140752723689542) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 84023517546404981246148614) (lf 11543830572) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466419) (lf 981880383795314734) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 9298276025712291807322) (lf 52232641470535) (lf 52232641470535)) (node (lf 13872496543863466033208) (lf 1153022669072302092) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1319061) (lf 1106016) (lf 1319061) (lf 1319061)) (node (lf 101716906541208) (lf 16643981366) (lf 101716906541208) (lf 101716906541208)) (node (lf 1794253) (lf 1022420479438716948) (lf 1794253) (lf 1794253)) (node (lf 17249042680) (lf 1153024868632461332) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 1368199) (lf 3309881) (lf 7010555471708161441828) (lf 1368199)) (node (lf 127005338427555) (lf 15436333158) (lf 127005338427555) (lf 127005338427555)) (node (lf 112163609419908) (lf 136353133035596) (lf 112163609419908) (lf 112163609419908)) (node (lf 811051) (lf 1022424879364341808) (lf 811051) (lf 811051))) (node (node (lf 11745222795) (lf 3506539) (lf 936857586492817464) (lf 11745222795)) (node (lf 130304812884133) (lf 11543642156) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707800064226900869260) (lf 1117004865827897420) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007251) (lf 140754334498910) (lf 2007251) (lf 2007251))) (node (node (lf 5972893717) (lf 918833289090400308) (lf 5972893717) (lf 5972893717)) (node (lf 33538930286613) (lf 12080283700) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976533143) (lf 9298276032309361573990) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445854497302812229816) (lf 1153003977508569102) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 105014166282383) (lf 16912523388) (lf 105014166282383) (lf 105014166282383)) (node (lf 105016045559979) (lf 1117010363385823286) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967038111) (lf 1022420479572934678) (lf 14967038111) (lf 14967038111)) (node (lf 3195149) (lf 936836693489877014) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1187973) (lf 3260741) (lf 6789194543922755797030) (lf 1187973)) (node (lf 7046897705) (lf 117658348159062) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 14362214486) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023323630321834) (lf 1022425979412856888) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879587985) (lf 3408249) (lf 1153049060572987452) (lf 11879587985)) (node (lf 105015240155303) (lf 1144008871808630828) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978771065159822) (lf 139646433263700) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8121131061) (lf 8559955859918876213260) (lf 8121131061) (lf 8121131061))) (node (node (lf 50031738707979) (lf 117653515976709) (lf 50031738707979) (lf 50031738707979)) (node (lf 103915996881045) (lf 98963563380788) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769429) (lf 1022421578413490188) (lf 66526963769429) (lf 66526963769429)) (node (lf 1711436586065690684) (lf 1153018271159943182) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 8191210140627843104910) (lf 117656804687958) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916399665325) (lf 1144052852273938486) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859747) (lf 1022425977399590938) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 8560262110191096102934) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 7305658338692754096160) (lf 1335429)) (node (lf 12013854883) (lf 1144052852273938439) (lf 12013854883) (lf 12013854883)) (node (lf 140200551768223) (lf 1116994970223018042) (lf 140200551768223) (lf 140200551768223)) (node (lf 1908841) (lf 140754333990944) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3227993) (lf 6936804530807277813808) (lf 13624254603)) (node (lf 11611234443) (lf 1144040759793533030) (lf 11611234443) (lf 11611234443)) (node (lf 1679563) (lf 16912449636) (lf 1679563) (lf 1679563)) (node (lf 8523735143) (lf 140750239850558) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 3539327) (lf 1044953874765250648) (lf 1220629)) (node (lf 62125695672337) (lf 126455514972206) (lf 62125695672337) (lf 62125695672337)) (node (lf 64327403610133) (lf 1117010363386036310) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 6494001588452941152268) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805797013) (lf 1089620) (lf 10805797013) (lf 10805797013)) (node (lf 31339772813353) (lf 1144013269855240244) (lf 31339772813353) (lf 31339772813353)) (node (lf 50033349713947) (lf 124808529559566) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304358756543) (lf 1153009475469443092) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 565253) (lf 3260721) (lf 936856485370560544) (lf 565253)) (node (lf 810742502000967812) (lf 12483543098) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55531042021443) (lf 102262098395194) (lf 55531042021443) (lf 55531042021443)) (node (lf 1117020816129196200) (lf 1022420480646676518) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11611021453) (lf 3424613) (lf 140751448440880) (lf 11611021453)) (node (lf 97318390292645) (lf 11543167020) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432139) (lf 9150566957436944203852) (lf 14027432139) (lf 14027432139)) (node (lf 958547) (lf 17181573219) (lf 958547) (lf 958547))) (node (node (lf 711652314142883974) (lf 95666571755566) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187603) (lf 1116988373153382446) (lf 3557187603) (lf 3557187603)) (node (lf 103367511405016791359471638) (lf 126451354222688) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905775325369) (lf 1153029266142167052) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12684796045) (lf 1106020) (lf 12684796045) (lf 12684796045)) (node (lf 136351858360472) (lf 112156629106742) (lf 136351858360472) (lf 136351858360472)) (node (lf 1826911) (lf 124808529608724) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 1153029266679037972) (lf 3260675) (lf 3260675)))) (node (node (node (lf 204807) (lf 3473723) (lf 7231952429390097743908) (lf 204807)) (node (lf 1035923583082487942) (lf 17046945918) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217821732469624815622) (lf 14630469716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941731) (lf 114361021456432) (lf 1941731) (lf 1941731))) (node (node (lf 1140973581) (lf 3441009) (lf 140751448506424) (lf 1140973581)) (node (lf 8707655931444491223180) (lf 918828888695078956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966988999) (lf 1035945568885194836) (lf 14966988999) (lf 14966988999)) (node (lf 2023603) (lf 6051171644292049518604) (lf 2023603) (lf 2023603))) (node (node (lf 10268893333) (lf 98962757812231) (lf 10268893333) (lf 10268893333)) (node (lf 93091568025198314593337364) (lf 12080414772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191327264458147414166) (lf 124809066274904) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1024123) (lf 6125039686479826386958) (lf 1024123) (lf 1024123))) (node (node (lf 105014032031895) (lf 17046683655) (lf 105014032031895) (lf 105014032031895)) (node (lf 9224227824150620029082) (lf 1144034160575987766) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690018337) (lf 124808529625110) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326221) (lf 936839992024809494) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1253521) (lf 3227975) (lf 1153018272770555942) (lf 1253521)) (node (lf 15637749927) (lf 1144031963700510806) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 14630518874) (lf 7047028805) (lf 7047028805)) (node (lf 7584194637) (lf 1044959920468590648) (lf 7584194637) (lf 7584194637))) (node (node (lf 1204243) (lf 3506553) (lf 140751448555582) (lf 1204243)) (node (lf 131404458762415) (lf 810743597149618222) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027432081) (lf 136347495825492) (lf 14027432081) (lf 14027432081)) (node (lf 7852564565) (lf 6493929530858903093260) (lf 7852564565) (lf 7852564565))) (node (node (lf 1270064576834265098) (lf 8926396470) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9002857885867424759956) (lf 963869282746941492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769417) (lf 1022435872064864268) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249050813) (lf 936853185627668494) (lf 17249050813) (lf 17249050813))) (node (node (lf 158331889188880) (lf 1117010364258517078) (lf 158331889188880) (lf 158331889188880)) (node (lf 139100906021037) (lf 119859250413626) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280612) (lf 1044959918455324698) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293463) (lf 1153009475872096282) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 155655) (lf 3277083) (lf 936857584479551514) (lf 155655)) (node (lf 1297089471455625232) (lf 8926396512) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16980091053) (lf 136351925076026) (lf 16980091053) (lf 16980091053)) (node (lf 108203214782563847118798918) (lf 1022413883174158368) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1646761) (lf 3457357) (lf 936853187238281254) (lf 1646761)) (node (lf 15637815465) (lf 1144034162723766362) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 138553095848026) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 1022425979681292348) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812127763) (lf 3416479) (lf 1153043563148984382) (lf 1812127763)) (node (lf 7010555477762724118670) (lf 1035923578652377134) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107619411) (lf 9150566962934502342742) (lf 6107619411) (lf 6107619411)) (node (lf 16980549813) (lf 936833394283855884) (lf 16980549813) (lf 16980549813))) (node (node (lf 12550627475) (lf 12483354682) (lf 12550627475) (lf 12550627475)) (node (lf 31339772796951) (lf 9371927873127721943092) (lf 31339772796951) (lf 31339772796951)) (node (lf 136903762043081) (lf 1022398488803180558) (lf 136903762043081) (lf 136903762043081)) (node (lf 69826438225983) (lf 1153040261392826382) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1204363) (lf 3309863) (lf 7231916398394055458848) (lf 1204363)) (node (lf 55528894341157) (lf 11678236718) (lf 55528894341157) (lf 55528894341157)) (node (lf 139650795946142) (lf 963872582355566650) (lf 139650795946142) (lf 139650795946142)) (node (lf 66528037642341) (lf 1022421580024102948) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624369291) (lf 3440987) (lf 1153024870511509552) (lf 13624369291)) (node (lf 12550758539) (lf 1144052854421438588) (lf 12550758539) (lf 12550758539)) (node (lf 1794251) (lf 139653412798566) (lf 1794251) (lf 1794251)) (node (lf 16040911023) (lf 1022439174357893188) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981059645284720644) (lf 1294471) (lf 8560289168072744091736) (lf 10182981059645284720644)) (node (lf 97318524526737) (lf 9371864819434403758126) (lf 97318524526737) (lf 97318524526737)) (node (lf 1761367) (lf 119854284406874) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 7305703363693911605260) (lf 17114783959) (lf 17114783959))) (node (node (lf 12684845205) (lf 14362402902) (lf 12684845205) (lf 12684845205)) (node (lf 66524279119897) (lf 688182) (lf 66524279119897) (lf 66524279119897)) (node (lf 14967070931) (lf 1022399588717477908) (lf 14967070931) (lf 14967070931)) (node (lf 9445881521099197104318) (lf 6789194534027151147028) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1105927) (lf 3424567) (lf 1153030366995988512) (lf 1105927)) (node (lf 56628540203047) (lf 102265185501242) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926090784102505085681668) (lf 13690896460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 893003) (lf 1022435873809694758) (lf 893003) (lf 893003))) (node (node (lf 9961448974183116652550) (lf 3424615) (lf 1153043562209460272) (lf 9961448974183116652550)) (node (lf 103915728511141) (lf 112161729380396) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323589) (lf 1035940071327170636) (lf 130306155323589) (lf 130306155323589)) (node (lf 811091) (lf 1022439175700070488) (lf 811091) (lf 811091))) (node (node (lf 1253401) (lf 1116988374025961518) (lf 1253401) (lf 1253401)) (node (lf 12148170899) (lf 98961684086836) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 1117019159478976612) (lf 135804653084887) (lf 135804653084887)) (node (lf 136905641107641) (lf 1044949472155336716) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88521357615255) (lf 1089648) (lf 88521357615255) (lf 88521357615255)) (node (lf 34638576115739) (lf 126450682986550) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967070935) (lf 140754333892628) (lf 14967070935) (lf 14967070935)) (node (lf 3178761) (lf 8191327227616722354196) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598041) (lf 3277117) (lf 1153024869706203172) (lf 598041)) (node (lf 3825541159) (lf 119857371365460) (lf 3825541159) (lf 3825541159)) (node (lf 127008023060679) (lf 16643981396) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958091) (lf 140749300523056) (lf 1958091) (lf 1958091))) (node (node (lf 3288604689) (lf 3391859) (lf 1153030368875036732) (lf 3288604689)) (node (lf 34637904994343) (lf 1144008871808499756) (lf 34637904994343) (lf 34637904994343)) (node (lf 14966939847) (lf 6711672916) (lf 14966939847) (lf 14966939847)) (node (lf 1859763) (lf 5534689831825006821388) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 1144013270325116980) (lf 12416393365) (lf 12416393365)) (node (lf 103915996995749) (lf 139650057355316) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777753) (lf 1022401787203895308) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 936838891976294414) (lf 2089211) (lf 2089211))) (node (node (lf 105014031999119) (lf 6443139079) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064504365) (lf 139646433230902) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859683) (lf 1022405086678351898) (lf 1859683) (lf 1859683)) (node (lf 3326223) (lf 936853186164539414) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286731) (lf 3277089) (lf 140751448260634) (lf 286731)) (node (lf 1335331) (lf 138547525812320) (lf 1335331) (lf 1335331)) (node (lf 69823216705591) (lf 918836585008037946) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608413863) (lf 1022424878290599968) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812045835) (lf 3473749) (lf 1153030367398641702) (lf 1812045835)) (node (lf 3154485291) (lf 138549069316192) (lf 3154485291) (lf 3154485291)) (node (lf 14564335817) (lf 917600) (lf 14564335817) (lf 14564335817)) (node (lf 16980484269) (lf 1044959920737026108) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 3539325) (lf 8191327254005001420868) (lf 14161191059)) (node (lf 8781505959783715618958) (lf 837765194913890350) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569923) (lf 117655261151318) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 6493974566855176880140) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373275) (lf 102263507779642) (lf 14698373275) (lf 14698373275)) (node (lf 31339772698647) (lf 98963563511860) (lf 31339772698647) (lf 31339772698647)) (node (lf 136354006220952) (lf 1022407284896333838) (lf 136354006220952) (lf 136354006220952)) (node (lf 14093884496544365527102) (lf 6789077440436839301140) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597587) (lf 3457325) (lf 936849888300695584) (lf 1597587)) (node (lf 88255274414894044227608580) (lf 837768497341087796) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13624713411) (lf 981886980059775034) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738601) (lf 1022435873675477028) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9887652990688889487364) (lf 3375457) (lf 8560172052492199690288) (lf 9887652990688889487364)) (node (lf 33538393350181) (lf 810742496564248620) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 138555109113976) (lf 1679437) (lf 1679437)) (node (lf 1657386792662171752) (lf 1022435875957178438) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1237015) (lf 810742494416699399) (lf 1237015) (lf 1237015)) (node (lf 97318457409680) (lf 1144009971320127534) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775720983) (lf 1144034160576069722) (lf 52232775720983) (lf 52232775720983)) (node (lf 66527500640313) (lf 7305739392490930634764) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1548443) (lf 786437) (lf 1548443) (lf 1548443)) (node (lf 11511308765289616048152) (lf 819254) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14698569883) (lf 1022408384810631188) (lf 14698569883) (lf 14698569883)) (node (lf 141304291885304) (lf 936849887495389204) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 581639) (lf 3211577) (lf 1153049058693939232) (lf 581639)) (node (lf 88859811120685952419553286) (lf 14631026778) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 918844288368394372) (lf 13691027532) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909387) (lf 140754334040102) (lf 909387) (lf 909387))) (node (node (lf 10671497359) (lf 3359083) (lf 936853188446240824) (lf 10671497359)) (node (lf 130304812916909) (lf 11543511084) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323533) (lf 1035940071998275660) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023669) (lf 140752723837016) (lf 2023669) (lf 2023669))) (node (node (lf 5972893719) (lf 12080685108) (lf 5972893719) (lf 5972893719)) (node (lf 1482805) (lf 7527109350565335220276) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 139646433362020) (lf 135804250415255) (lf 135804250415255)) (node (lf 136904835801273) (lf 1153049057351761932) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88521357582479) (lf 16643981319) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178115550791936065562) (lf 117654455762998) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967070879) (lf 1022408384944848918) (lf 14967070879) (lf 14967070879)) (node (lf 3293449) (lf 1153006177068728342) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253511) (lf 3547567) (lf 1153030367264423972) (lf 1253511)) (node (lf 7046766629) (lf 136350046027860) (lf 7046766629) (lf 7046766629)) (node (lf 15503909063) (lf 14362083414) (lf 15503909063) (lf 15503909063)) (node (lf 2056395) (lf 1022421581366280248) (lf 2056395) (lf 2056395))) (node (node (lf 14026940559) (lf 3539315) (lf 140751448539196) (lf 14026940559)) (node (lf 91277957943850287122169894) (lf 981879283209945132) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978771065159878) (lf 126450683117652) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8389599349) (lf 6493920523659648335884) (lf 8389599349) (lf 8389599349))) (node (node (lf 14564139161) (lf 1089590) (lf 14564139161) (lf 14564139161)) (node (lf 101716973625493) (lf 981883680853753908) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769431) (lf 1022413881831981068) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711436586065756268) (lf 1153012773601722382) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7010483411371519295630) (lf 138547525812308) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1423171021246464044) (lf 136347495825462) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 811043) (lf 1022420479841370138) (lf 811043) (lf 811043)) (node (lf 3277077) (lf 999913476552638486) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 1153011675298037792) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 136347495727111) (lf 11476967587) (lf 11476967587)) (node (lf 105015911243935) (lf 963872580610719802) (lf 105015911243935) (lf 105015911243935)) (node (lf 9076870068535266394278) (lf 1022439171941974048) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9597722763) (lf 3490135) (lf 8191327237512327004198) (lf 9597722763)) (node (lf 11745468587) (lf 136350046027876) (lf 11745468587) (lf 11745468587)) (node (lf 6107537483) (lf 15435874404) (lf 6107537483) (lf 6107537483)) (node (lf 7584211047) (lf 124808529952830) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 3441023) (lf 140751448621126) (lf 12013756563)) (node (lf 62125695688745) (lf 119858445107246) (lf 62125695688745) (lf 62125695688745)) (node (lf 48933972369429) (lf 1117010363385938006) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800631) (lf 6493992581253686394892) (lf 8523800631) (lf 8523800631))) (node (node (lf 120407194820747) (lf 13690830855) (lf 120407194820747) (lf 120407194820747)) (node (lf 93696104730989123407855638) (lf 9150620987438333214772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 1022420479036063758) (lf 1794139) (lf 1794139)) (node (lf 141304358953151) (lf 6493974571253223391252) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 106501) (lf 3457327) (lf 1153024869437767712) (lf 106501)) (node (lf 6641602578041397330052) (lf 117658348077110) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161633475) (lf 102262098362426) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093896) (lf 140754334023716) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 9887797121270329483268) (lf 3514795) (lf 972891880533196848) (lf 9887797121270329483268)) (node (lf 90673421238059478307651620) (lf 8486313016404165951532) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1495254455082893324) (lf 9371909871923351961676) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1657386792527921200) (lf 124809066971224) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10256777044238889312262) (lf 94566926385196) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3691421747) (lf 95665028595758) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 126450683117664) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956299993) (lf 1153024868095590412) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12684894349) (lf 819205) (lf 12684894349) (lf 12684894349)) (node (lf 136351858458792) (lf 16912449590) (lf 136351858458792) (lf 136351858458792)) (node (lf 2072795) (lf 1022421578950361108) (lf 2072795) (lf 2072795)) (node (lf 3162371) (lf 936853186030321684) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1630343) (lf 3359035) (lf 936845490522554404) (lf 1630343)) (node (lf 783718705347707014) (lf 1294448) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1630279) (lf 138552156323916) (lf 1630279) (lf 1630279)) (node (lf 614443) (lf 1022425978875985968) (lf 614443) (lf 614443))) (node (node (lf 11745353871) (lf 3285391) (lf 972891881070067768) (lf 11745353871)) (node (lf 130303739076749) (lf 136350985551916) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027415751) (lf 1144026463994773580) (lf 14027415751) (lf 14027415751)) (node (lf 2007219) (lf 140753059471464) (lf 2007219) (lf 2007219))) (node (node (lf 3825475609) (lf 98961684070407) (lf 3825475609) (lf 3825475609)) (node (lf 31339638464533) (lf 117659824472116) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 1135043453861691504) (lf 135804653068439) (lf 135804653068439)) (node (lf 9187586568371679461560) (lf 5903651735997144842254) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 122606352326799) (lf 16912539772) (lf 122606352326799) (lf 122606352326799)) (node (lf 105015911276699) (lf 119853479051318) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699579551) (lf 1022421579084578838) (lf 140202699579551) (lf 140202699579551)) (node (lf 3244301) (lf 1153009475603660822) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253509) (lf 3342661) (lf 6936768496512700645414) (lf 1253509)) (node (lf 11342766245) (lf 117658348191830) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 136353804124246) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 124808529903672) (lf 1941613) (lf 1941613))) (node (node (lf 14027071633) (lf 3424633) (lf 936856487383826494) (lf 14027071633)) (node (lf 97318524477583) (lf 1035922479812231212) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065127054) (lf 126451354222676) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8389566565) (lf 1153002877862707212) (lf 8389566565) (lf 8389566565))) (node (node (lf 1270046982567772170) (lf 8926298166) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 134702322458773) (lf 1116991671688134708) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332377) (lf 1022424876948422668) (lf 53332287332377) (lf 53332287332377)) (node (lf 14020088513050675347516) (lf 936849887092736014) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8191210140627843072142) (lf 1035945570965700694) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12685107381) (lf 112162668904506) (lf 12685107381) (lf 12685107381)) (node (lf 57731139018789) (lf 124808529657882) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211543) (lf 1153049058022850582) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 936839992695898144) (lf 1138823)) (node (lf 12013887651) (lf 11544018988) (lf 12013887651) (lf 12013887651)) (node (lf 105015844126878) (lf 1144016568389894202) (lf 105015844126878) (lf 105015844126878)) (node (lf 62129454243941) (lf 1022408385884373028) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403045515) (lf 3277145) (lf 7231952435987167510576) (lf 10403045515)) (node (lf 11745452195) (lf 136350046027888) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 17046683748) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 140754334236734) (lf 7449927727) (lf 7449927727))) (node (node (lf 46732801155093) (lf 8925921287) (lf 140751985573976) (lf 46732801155093)) (node (lf 11215841098488869093392) (lf 11677859886) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308436063486623812) (lf 1135024762163953750) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114800375) (lf 936839991353720844) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805797005) (lf 688135) (lf 10805797005) (lf 10805797005)) (node (lf 31339772813337) (lf 12482723894) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765696389844703002698) (lf 1022435872199081998) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 140203773386943) (lf 6493992585651732906004) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1155205) (lf 3309873) (lf 8560172043696106668064) (lf 1155205)) (node (lf 810742502202318980) (lf 918836589168787514) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 46734412161093) (lf 1135009369001066554) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117020816129196200) (lf 1022421580158320678) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13758734477) (lf 3457381) (lf 8191327243009885143088) (lf 13758734477)) (node (lf 103915728511147) (lf 918828887084285996) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082829) (lf 9371927886321861476428) (lf 114912724082829) (lf 114912724082829)) (node (lf 958515) (lf 17181728976) (lf 958515) (lf 958515))) (node (node (lf 7895918115861830975622) (lf 11678031918) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959873587) (lf 1144009971320258606) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 1117019159478976608) (lf 122610110882003) (lf 122610110882003)) (node (lf 141303956283609) (lf 936857583540027404) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1220749) (lf 15435874309) (lf 1220749) (lf 1220749)) (node (lf 1116994424494424216) (lf 1117004865827602486) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332690034775) (lf 1022435872601735188) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326211) (lf 1153030366190682132) (lf 3326211) (lf 3326211)))) (node (node (node (lf 598023) (lf 3506491) (lf 936849888569131044) (lf 598023)) (node (lf 1035923583015338118) (lf 112160790052940) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736550504451858438) (lf 786516) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1941707) (lf 1022435874480783408) (lf 1941707) (lf 1941707))) (node (node (lf 2214731791) (lf 3457393) (lf 8560262128882793775160) (lf 2214731791)) (node (lf 8707709976289488486540) (lf 9371864818334892130348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730823) (lf 1117010363385823316) (lf 16040730823) (lf 16040730823)) (node (lf 2056419) (lf 6493893502061884063756) (lf 2056419) (lf 2056419))) (node (node (lf 10805780631) (lf 98965107015732) (lf 10805780631) (lf 10805780631)) (node (lf 93091568025196665124454420) (lf 126455917625396) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571222) (lf 127558583541864) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1040507) (lf 6493974567954688507918) (lf 1040507) (lf 1040507))) (node (node (lf 122606218076311) (lf 17046757502) (lf 122606218076311) (lf 122606218076311)) (node (lf 9224227824150619963546) (lf 6711672886) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 193520556818520) (lf 1022435872735952918) (lf 193520556818520) (lf 193520556818520)) (node (lf 3162383) (lf 936845489583030294) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384593) (lf 3260743) (lf 936849888703348774) (lf 1384593)) (node (lf 11879653541) (lf 119857371414618) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 14630551642) (lf 7047159881) (lf 7047159881)) (node (lf 7584194605) (lf 140752723574840) (lf 7584194605) (lf 7584194605))) (node (node (lf 1543675923) (lf 3187075) (lf 8191327250706466537534) (lf 1543675923)) (node (lf 131403519221903) (lf 11677384750) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912656949392) (lf 139646433362004) (lf 114912656949392) (lf 114912656949392)) (node (lf 7852564533) (lf 6789077436038792790028) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671579283) (lf 136348368306230) (lf 10671579283) (lf 10671579283)) (node (lf 9002839869819446395028) (lf 9371909858729212428340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103971162662587912732344344) (lf 1022439170599796748) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980484285) (lf 1153029266276384782) (lf 16980484285) (lf 16980484285))) (node (node (lf 1297089471455625232) (lf 1117010363385823239) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16980091067) (lf 12483035194) (lf 16980091067) (lf 16980091067)) (node (lf 107598382910851810972958756) (lf 140752723329050) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3326231) (lf 936845489851465754) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 286727) (lf 3178785) (lf 1153030366593335322) (lf 286727)) (node (lf 10805829785) (lf 7516979207) (lf 10805829785) (lf 10805829785)) (node (lf 1135011022429913260) (lf 138550948364346) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108203214782563847118798886) (lf 1022418281220735008) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7379454317793767374980) (lf 3490125) (lf 8191210143922015158310) (lf 7379454317793767374980)) (node (lf 15637881001) (lf 10604019808) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 139652607492186) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 124808529936444) (lf 8389500973) (lf 8389500973))) (node (node (lf 10134659219) (lf 3441021) (lf 8191246189211708604484) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 95665028251694) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 9371927891819419615318) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 1153006176397639692) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 918836583665713157) (lf 14698111123) (lf 14698111123)) (node (lf 34638441930791) (lf 98962758172724) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043033) (lf 1022399588314824718) (lf 136903762043033) (lf 136903762043033)) (node (lf 14093884496544902529118) (lf 1153043559927758862) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335435) (lf 3326247) (lf 7305703374689027883040) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 918829992099020846) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 9150548933142830039098) (lf 1597507) (lf 1597507)) (node (lf 62129454227529) (lf 1022424878559035428) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7453250302387237781643) (lf 3473755) (lf 1153025970023153712) (lf 7453250302387237781643)) (node (lf 6862972516324592599178) (lf 95669054717996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663115) (lf 16643981424) (lf 1663115) (lf 1663115)) (node (lf 2089199) (lf 1044959921273897028) (lf 2089199) (lf 2089199))) (node (node (lf 12147925139) (lf 10604306544) (lf 1153043564893814872) (lf 12147925139)) (node (lf 797232803100295312) (lf 963865983540953134) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106587207) (lf 1144034160576036954) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 936845488911941644) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269909) (lf 14630469637) (lf 1269909) (lf 1269909)) (node (lf 11511025036863824265240) (lf 14362001462) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14967070923) (lf 1022401787740766228) (lf 14967070923) (lf 14967070923)) (node (lf 9408965512754617893054) (lf 6936768486617095995412) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 122887) (lf 3473719) (lf 1044949473497514016) (lf 122887)) (node (lf 88858040197222780681601030) (lf 13691502668) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 117661435084876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 892971) (lf 1022439172344627238) (lf 892971) (lf 892971))) (node (node (lf 1215997189231337478) (lf 3457383) (lf 1153049059767681072) (lf 1215997189231337478)) (node (lf 97318390243469) (lf 11543412780) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 1117004865827799116) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 1044953867785887832) (lf 811059) (lf 811059))) (node (node (lf 1677910037) (lf 98964972421172) (lf 1677910037) (lf 1677910037)) (node (lf 12550824099) (lf 981883680853508148) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 1135033558256894052) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303956185305) (lf 140751448145932) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88521357615247) (lf 1106032) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178124558541550665770) (lf 136347495596086) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202699612375) (lf 1022401787874983958) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211529) (lf 1153043560330412052) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598057) (lf 3309885) (lf 936853187104063524) (lf 598057)) (node (lf 7046766631) (lf 10603987028) (lf 7046766631) (lf 7046766631)) (node (lf 14430036163) (lf 16912449620) (lf 14430036163) (lf 14430036163)) (node (lf 1958059) (lf 140754334122032) (lf 1958059) (lf 1958059))) (node (node (lf 9731956877) (lf 3424627) (lf 972891881338503228) (lf 9731956877)) (node (lf 26941189316623) (lf 8043744281021662281772) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966939791) (lf 7516979284) (lf 14966939791) (lf 14966939791)) (node (lf 1728691) (lf 5682263784414951669772) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 1144013270459334708) (lf 14563877013) (lf 14563877013)) (node (lf 99517816152213) (lf 918833285667848244) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 1022405085738827788) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056411) (lf 1153011674090078222) (lf 2056411) (lf 2056411))) (node (node (lf 122606218043535) (lf 8926298196) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860085) (lf 126450683117622) (lf 68723570860085) (lf 68723570860085)) (node (lf 827491) (lf 1022407285701640218) (lf 827491) (lf 827491)) (node (lf 3178773) (lf 8191210135125922136086) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548875) (lf 3359011) (lf 1153043560733065242) (lf 548875)) (node (lf 2617548835) (lf 126452763508836) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 9150503897146556252218) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407143297191) (lf 1022425977802244128) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812062219) (lf 3490133) (lf 999913477626380326) (lf 1812062219)) (node (lf 3959791659) (lf 139648580960352) (lf 3959791659) (lf 3959791659)) (node (lf 15638077641) (lf 16643981408) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 140752723607612) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 3359103) (lf 8560289157077627813956) (lf 10403111059)) (node (lf 8781505959233624260750) (lf 112161863598126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569875) (lf 1117010363385905238) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 6789122472035066576908) (lf 8121147447) (lf 8121147447))) (node (node (lf 102815008776339) (lf 1116994971095728186) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307680295) (lf 1116991671688265780) (lf 34638307680295) (lf 34638307680295)) (node (lf 1117012018962432152) (lf 1022408384407977998) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 115457101795695841518534718) (lf 1153003977911222292) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597603) (lf 3522861) (lf 8560118000500578123808) (lf 1597603)) (node (lf 99517145063587) (lf 12080889908) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161584323) (lf 981886980865081402) (lf 14161584323) (lf 14161584323)) (node (lf 108807751488355205353373736) (lf 1022439172210409508) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9887797105876965343236) (lf 3408225) (lf 1153029268558086192) (lf 9887797105876965343236)) (node (lf 26941055082509) (lf 8043591158634331406380) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 139654620758136) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577312605488510992432) (lf 1022439174492110918) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10256632912558071889926) (lf 810742499986800684) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 97318457376912) (lf 963865985285799982) (lf 97318457376912) (lf 97318457376912)) (node (lf 65426915254343) (lf 9371981937213971415130) (lf 65426915254343) (lf 65426915254343)) (node (lf 13872496543863466164312) (lf 936849886958518284) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805747853) (lf 1089632) (lf 10805747853) (lf 10805747853)) (node (lf 136901614280873) (lf 15435874358) (lf 136901614280873) (lf 136901614280873)) (node (lf 9224371956382669815962) (lf 1022413882368851988) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249059068) (lf 1153022669609173012) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1171591) (lf 3227961) (lf 6789194542823244169252) (lf 1171591)) (node (lf 127004935774371) (lf 1294432) (lf 127004935774371) (lf 127004935774371)) (node (lf 109964384813188) (lf 126457528238156) (lf 109964384813188) (lf 109964384813188)) (node (lf 909355) (lf 1022418282294476848) (lf 909355) (lf 909355))) (node (node (lf 96217938911371) (lf 3391851) (lf 1153025970560024632) (lf 96217938911371)) (node (lf 130304007577741) (lf 11543543852) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758931085) (lf 9150621000632472748108) (lf 13758931085) (lf 13758931085)) (node (lf 2056437) (lf 1044959923018727518) (lf 2056437) (lf 2056437))) (node (node (lf 2214797333) (lf 12080021511) (lf 2214797333) (lf 2214797333)) (node (lf 31339638579221) (lf 8043618184630142189620) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609976631447) (lf 1135043453861691492) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445854497302812360920) (lf 936830095883141134) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 105014166282391) (lf 16644104312) (lf 105014166282391) (lf 105014166282391)) (node (lf 94905178124557991190806554) (lf 1035945568885194806) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202699612319) (lf 1022413882503069718) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326217) (lf 6493974572352735019030) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384583) (lf 3195205) (lf 1044949473765949476) (lf 1384583)) (node (lf 3825606697) (lf 139648580960340) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 14362116182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056363) (lf 882806688678707256) (lf 2056363) (lf 2056363))) (node (node (lf 11879456909) (lf 3252619) (lf 1153040264479834172) (lf 11879456909)) (node (lf 105015240155307) (lf 9371927868729675431980) (lf 105015240155307) (lf 105015240155307)) (node (lf 999913480043151502) (lf 7517012052) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8121131109) (lf 6789068428839538032652) (lf 8121131109) (lf 8121131109))) (node (node (lf 1269787) (lf 442375) (lf 1269787) (lf 1269787)) (node (lf 134702591025317) (lf 98962489638964) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348761) (lf 1022418279878557708) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020088513050675347516) (lf 6936768483318561112078) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8191075032088930599054) (lf 139647037456468) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11658900734477227950124) (lf 139646433361974) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1892579) (lf 1022421579353014298) (lf 1892579) (lf 1892579)) (node (lf 3293461) (lf 140751448227862) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 6494001599448057430048) (lf 1138821)) (node (lf 12013838499) (lf 139647037456484) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866543) (lf 102261292957754) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076843046387410583718) (lf 1044959918857977888) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403029131) (lf 3178841) (lf 8560262118987189125158) (lf 10403029131)) (node (lf 11611234467) (lf 139648580960356) (lf 11611234467) (lf 11611234467)) (node (lf 6107521091) (lf 917604) (lf 6107521091) (lf 6107521091)) (node (lf 8523751535) (lf 1022435875420307518) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161240211) (lf 3473791) (lf 8191327255104513048646) (lf 14161240211)) (node (lf 62125695688721) (lf 11677728814) (lf 62125695688721) (lf 62125695688721)) (node (lf 46734814781461) (lf 1144031961552814166) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 936838891842076684) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073901723) (lf 13691314252) (lf 120409073901723) (lf 120409073901723)) (node (lf 93696104730988573316399126) (lf 9371981916323250487348) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232909905947) (lf 1022424877082640398) (lf 52232909905947) (lf 52232909905947)) (node (lf 141304358887647) (lf 6789122476433113088020) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 172037) (lf 3178801) (lf 936853186835628064) (lf 172037)) (node (lf 774711505958748292) (lf 119857371365430) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8338874188302428700867) (lf 1144016568389992506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355080093864) (lf 1022413883576811558) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 11610988683) (lf 3375461) (lf 999913478297468976) (lf 11610988683)) (node (lf 90673421238059478307651596) (lf 9150395803058917769260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124496039062568972) (lf 981896875664425036) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974965) (lf 124809469624414) (lf 974965) (lf 974965))) (node (node (lf 118208171548823) (lf 810743599498428462) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959857203) (lf 1035923578652753966) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 7517012064) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956299961) (lf 936853185493450764) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1319053) (lf 1089636) (lf 1319053) (lf 1319053)) (node (lf 136351858458776) (lf 17046683702) (lf 136351858458776) (lf 136351858458776)) (node (lf 2072781) (lf 1022424877485293588) (lf 2072781) (lf 2072781)) (node (lf 3195139) (lf 8191210134026410508308) (lf 3195139) (lf 3195139)))) (node (node (node (lf 57349) (lf 3391803) (lf 8560081973902582349860) (lf 57349)) (node (lf 8486285992611741450374) (lf 16644292728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027664485213765386246) (lf 139651667968076) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 109412288176133264657432618) (lf 114361021259824) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 6420178585566483398790) (lf 3375473) (lf 999913478834339896) (lf 6420178585566483398790)) (node (lf 6936768500368374268044) (lf 138550008840236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966989003) (lf 981902372551442516) (lf 14966989003) (lf 14966989003)) (node (lf 2023651) (lf 140754334580840) (lf 2023651) (lf 2023651))) (node (node (lf 5972959257) (lf 98965106884660) (lf 5972959257) (lf 5972959257)) (node (lf 33538661720085) (lf 119858847760436) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116066455) (lf 1144052852273938544) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302006923448) (lf 936833394418073614) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 122608365609119) (lf 17046683653) (lf 122608365609119) (lf 122608365609119)) (node (lf 105015911211163) (lf 1035947767908483126) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114587295) (lf 1022424877619511318) (lf 17114587295) (lf 17114587295)) (node (lf 3260685) (lf 6494001593950499291158) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384581) (lf 3162439) (lf 936845490656772134) (lf 1384581)) (node (lf 11879653543) (lf 117658348290134) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 138552827412566) (lf 7047028807) (lf 7047028807)) (node (lf 7584194661) (lf 972878681226281016) (lf 7584194661) (lf 7584194661))) (node (node (lf 14027202705) (lf 3449251) (lf 8191246185913173721150) (lf 14027202705)) (node (lf 131403519221927) (lf 9150620983040286703660) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978770662473870) (lf 1117019159478976596) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8389566549) (lf 5903633720499123699724) (lf 8389566549) (lf 8389566549))) (node (node (lf 1270064574753816586) (lf 126452763508790) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 6936804533563976614036) (lf 1144013269855010868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426865737) (lf 1022425976460066828) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249050869) (lf 1153022669206519822) (lf 17249050869) (lf 17249050869))) (node (node (lf 8191210140077751713934) (lf 117656670568534) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021045) (lf 12482936890) (lf 139100906021045) (lf 139100906021045)) (node (lf 64328208785445) (lf 1022435873004388378) (lf 64328208785445) (lf 64328208785445)) (node (lf 3227927) (lf 6493974574551758274586) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 8560036935707285307424) (lf 1204359)) (node (lf 8338730055520019054755) (lf 918828892587393068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139650796044462) (lf 8043744288718243676218) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500755045) (lf 1022413883442593828) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476787339) (lf 3342681) (lf 936849889374437424) (lf 11476787339)) (node (lf 12550791339) (lf 139648580960368) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 15435956326) (lf 14698520779) (lf 14698520779)) (node (lf 8523735087) (lf 1022425980218163268) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182836929063844724740) (lf 8926167047) (lf 1044957173300133982) (lf 10182836929063844724740)) (node (lf 11216124826914795094032) (lf 136351119769646) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308436063486623764) (lf 1144031961552912470) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16712130791) (lf 6789194529629104635916) (lf 16712130791) (lf 16712130791))) (node (node (lf 12684894363) (lf 1106004) (lf 12684894363) (lf 12684894363)) (node (lf 66524279136309) (lf 981886979388424246) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696389844703002650) (lf 1044959917650018318) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445881521099734106334) (lf 7231862348601457147924) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1220741) (lf 3375413) (lf 1153029267484344352) (lf 1220741)) (node (lf 1368103) (lf 963872585442574394) (lf 1368103) (lf 1368103)) (node (lf 55530505183301) (lf 1144016568390025274) (lf 55530505183301) (lf 55530505183301)) (node (lf 136355079848104) (lf 1022424878693253158) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 7527046280383705464964) (lf 3506533) (lf 8560262124484747264048) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 963864884029079596) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980293) (lf 112156897706060) (lf 13758980293) (lf 13758980293)) (node (lf 974947) (lf 17181573243) (lf 974947) (lf 974947))) (node (node (lf 963853893275631750) (lf 11678048302) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3691405347) (lf 1035923579323858990) (lf 3691405347) (lf 3691405347)) (node (lf 119311441748167) (lf 136347495825504) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283577) (lf 8560181039900245147660) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1548437) (lf 15436128358) (lf 1548437) (lf 1548437)) (node (lf 1531963) (lf 1144026463994478646) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 1022439171136667668) (lf 69825498701915) (lf 69825498701915)) (node (lf 3416479) (lf 999913476418420756) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204817) (lf 3522875) (lf 8560118002699601379364) (lf 204817)) (node (lf 1384489) (lf 1117004868378099788) (lf 1384489) (lf 1384489)) (node (lf 13490512067) (lf 819284) (lf 13490512067) (lf 13490512067)) (node (lf 1941675) (lf 1044959919931719728) (lf 1941675) (lf 1941675))) (node (node (lf 3288473615) (lf 3482023) (lf 936853188714676284) (lf 3288473615)) (node (lf 8707709974640019669132) (lf 963864884029325356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027382927) (lf 1144031961552699476) (lf 14027382927) (lf 14027382927)) (node (lf 2056403) (lf 6936615359831718608908) (lf 2056403) (lf 2056403))) (node (node (lf 12416393367) (lf 1035926879402246196) (lf 12416393367) (lf 12416393367)) (node (lf 103916265447603) (lf 12080513076) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076770979996205891734) (lf 1022395190134030348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007707) (lf 936836692953006094) (lf 1007707) (lf 1007707))) (node (node (lf 105014032031887) (lf 963882479503720524) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224218816401005428890) (lf 126450683084854) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401457315872) (lf 1022439171270885398) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211535) (lf 1153018271696814102) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646737) (lf 3293511) (lf 8560118003799113007142) (lf 1646737)) (node (lf 12416524453) (lf 119857371447386) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 126458467762266) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 140754334187576) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812111379) (lf 3219847) (lf 8560262132181328658494) (lf 1812111379)) (node (lf 105015105904807) (lf 95663149203502) (lf 105015105904807) (lf 105015105904807)) (node (lf 1728595) (lf 981902372954128470) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 936831195260567564) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671579275) (lf 12482723845) (lf 10671579275) (lf 10671579275)) (node (lf 9002857884217955877012) (lf 981883681256456244) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048106303450790821912) (lf 1044959917515800588) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 9445872513900345131196) (lf 1153030365788028942) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 158336117121048) (lf 1117012563281772634) (lf 158336117121048) (lf 158336117121048)) (node (lf 12685058221) (lf 12483067962) (lf 12685058221) (lf 12685058221)) (node (lf 107598678076771388835266596) (lf 140754333941786) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162395) (lf 1153018271965249562) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p38385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a0645d88f7105549fe1308e48a4c34984034527d80d2498405a48a19142244493dc8ad0bb946a68d484b0917b237c45e52799cce38d41578d828b1b16fc2c647dd808e23f43ee80c2a4ef1d943b482f908451f2647787c900d148fe034923f044d49d645d88f7120d49ce403810ca4e3057c043526f85e6095a92ac20324aa1602936c8970fe723f43f9524b82d2492a472c90511ca1b2a935d26b15860f9c554526b87d20fac5a552698a321f2e3e58068a4a707f492987f6a4cf498c090926591321fa647f87e8a4c711e42c15261a4a21f1a92fc80b0409497607e81308fa7058409d417b82f61f4a422c8f71089496e37e88e791ee239c365489b91de226a92cc8fd0fb9495e0fe92559136494e477880aa4934924603525191fe1f4a927c38d233549360b5924b81e6021a924c40d1769491e246874ea48b03d404352438fa623fc3fa52418b7e340291fc8150f8d1f2e3e5812111aa1fb240bc8ef102d48f60768086a477070416d523982da021a1e5c28f07d20f2a91bd1330dee19143b65235830244de1fc9136a3c71d9435491e2a4671d9439186a10f4148c63b0840d1165482e079820aa38f482c3d0489391ee224a466c6570d5a471c466522f81ee021a8d7c86d10bd211e42388c791be231a487c761081a46ba3c4c90f10aa1d743c486c3078d48b645785dea457455c48052298a0a16f42ce522781ee13f4912c0850661488e3728672a4431da43bf86d507b1487e48288ae9e430acc790521d8e221a6c3c3521b8c6e486614183bc8fff23f43ff5217901a18263048068a42b202c427c8ef109d484e33c86b090a722ac42952118a0a14e2907c769082e1e92906c60d0c751f0e34b87c2a4171b6c1ec52098d2e1e1a468c8d10cad481e392879e89531da43738347069212a42d747bf8f7e240a902c769053e105c35487a70db60f828e9c0d509e51f0e3af88a30f86474a901c769053e105c35483d90db61e9a8ffc68f23fd480614c83f923ff02f416e47c391421e1c3e186b712021db28fec9111141474e3af85a10b3e19348e9478d8eba1e32459c7150f15228e3ad890f12261f0c3df8901114647f23e0c7c1116546660349199075947f62d0859f0c8a1aec3b651fb821e050a8fcc6970e2a1e1a8fbc3f9065147962b385388b1b1a1c8f287868b131624041858ca3eb1da420c87a6865b03341934329865a01f419451f38ed2065c8e7456191421f0c46b86b08ab7158436c855aa3e31a7c3ae871508221e228f7c4a7094600c28f6c75d0eda46e48f5c75d0e221a6c3c451e98bde1a8c23687270c31479e24d91c4a3cb46e43b951e3882e1e828f0c5ef0be6095a441c4b52356220c36291df8f86233432b48a98f8222a28eec9051145476e25584a9895200c224ec4a1093a00c28a9c78722a6228a8ecc6e9014a10d408b8030a3af0fec34682d8a3ab187430351d38d821e1a8e8c5f10be600c28e7c5070b9216ba442c8df1109473635791cb9206241446c51c9a25e235a418c67d236e1abc41891c79222235a8e2c68f230d470e24a875d12261efc451890f0f8624043b686bb0b39470634b91bf8eba1e228d3c769234d46f610d825ca377035414f8415061546e68d1890e906720cc462c8f7118946de146831305d90ede1db8656a36b03bc19751b38cae229c46f88d0a36302f416f51af867a0f1a8d6c293067a0f3a3c3c75d0f0d46ae2ce84b5235322844888882a34f06041f051a59142468e4888900906b237c41a51a184aa1a9412c519f820e04aa8cec05304aa1a948b5519b875601a48ccc8510c1323543e542f780a6182417b8256a32f010413a821304710e0601d81530a3204921bbc3770daa0e028cac14f01fe047c0ff91938fd205ee47f880882f305ec0058178821b03840fd410b821a042c374519186820f628c7c53d0a8a1ba28c6c03f02ca021a8bec60d090a45f28c4c213046d410e13b827505b140f68c49046a07340e48218473207940e623b847b2071462e17f83d704320a9a8c4c47b2075461e3b482990ce54616351849b0ce545f6029917ca307014c13c8086a30310743548420a2ff09bc1d3449f852a1a3c24f8672a2fb0964017846ea2f701542428086a2f30b2c19851778bde1d9439186e8a2eb0eec1d9870306fd45ce3a491718776020c31e516f891e1d2431e481591fe20528b5c27522d500060068001044e1a0c115516d82d2082a8b5c053042609628b4c2f300a609dc12d5167801e000c000806908ae1f1443bc8fd10ed45963e1877592021dd28b1c29905be06ac1ef5161891e021a8afd15f0eea24043e1885511c60f1c32986caa2bf190c32386cb078e239c47b8858a2bb01ec2c5515b8d5613da8acc191032a00c28abc91110a945568a285dca2a71efc489512da25a16ba8a8c467006144ee2f386fd0d0644ea8a7c34106fd4536450850308861f0c444851ca297159c2ee51498fee23bc3f051358ece44d28a3c4890e9d451689788aca2871d9c28385c5094a16ba8a0c6f90d0e0fac3b7513f9226215e4828856a27b0cdc1e3513b844a17fa89cc75d1142228c3e187bf1202244c3b686410f0d44de14c83dca26b129428385ae919f195c48983b7920a233a1dac3b701020ed2899c75f0a061672898c42b08fe113a897c911121d44b6286850f006118de03d8081066118d631a80850c6d) (ReplayFast.packedGroup 6 0x4976221925ca603027406b52ff8e0249f42488752a5fb041c09d52fb8f7e23ca97cc10f25ef057c09d52f582da164a979c2870c714bc6377861f0e614bbe14c83dea45b159c96a922ca5db22ec45252eb87ea0f7a974c6ed0ae64b544798732a5cf0a0c1d952e586160c3414e8258a5c7099c3e452e1853e0f6241ec7c7107a0c7a96fc61f23871a048e1525da4ba458a96ec91325b747748b152d9a34a1dba96bc6870edd4b568ee87bf12094b4e01480d6a5a3110c2b385010df61472967c71d0f3d237e24a88dea59b17e4965c51d111e22fa964c6850ed94b1e8d2876ca58b1a2c3bf52c38d4e481a960c56d224d4afe2b985dca57b1f042ee52bb892a167293ec7010ea149be1428638a4bb1474925c88b114948de087813aa4531bc42b9872e86431f1c41e8320a38f156c2ac850b0275470e22185f8a36f15b439751b185260f3a8d6c71d23571a9c3cf44ef8cca13ba8d1c42b08dd0ede1db88c2a2f322a42ce51738ad21cba8b1c4952265220e3af8882a2bf00d493e513d8ebe46aa896c76922c524463ad915e8143013c050458d8eb61632482c75b246d20c6189883091ff1d9c89648fd8eca471a47bc679238523d6141917291df1d8489e48ed80924972475c05324dd23a6141924a91c71d748d143cb8ec20f2a46fc75f245123760af83b291ab1a648db48d38d1e46c2460c40b235922ce3ae88b2917303bc8bc45f98bce17e208fc037023d18162f48604845300e4114422b807208aa113c039044d111e01d8446888b00ec222444980761122058c035016102ce01a80b2815b00d405640af806a02ba05ac035016904ce0248132826301240984135809204d2097c049025d048e01b8122818b011c06240c3808e030a064c0470191031e02380c68493012c124424b8096092a123c04b048d049601b8124889700ec225422d807208b2126c04b0499048601b812088b3013422c445b809a116a22bc04d08ad1176026845c8f171d743c546078bd2181a45ac90511711f3e48887ce8f9b24443e6487d922223023ddc8d50f7521ce46a887290472354411481991aa20623ebc8d50fad20ee46a883a8fc723543f1487b91aa21f23dcc8ef0f7121c64778870904323bc41047f791de1fda3f5c8ef0fd521b6477887a842321b4108484990da2122417c86d105d225645a8894911f22d44474887916a221a468c8df11a1232e46f88dc917723dc47a484191ee2102445c8f7111521d647b88ba90d721ac43a489f90d6227a440c86b110122ae45588ca90d322ac43448679156219a41ec8ab107920964558824903722ac40d47b791fe1eda437c8ff10dd200647f88008f6b23f43da481d91fa2072365c8ed0d95204647586ca901f23a436547cf91c61b2a32bc8d30cad084640882108f9b203c10840698f9e01a23e3c7cd00d11f163e380688f7b1f1403440158f7a00523ddc7bb00291ee63dc80148f6f1edc00a52b988861a0437d84b701520b7c11085fea3ab1a542f491d4878f1d841e343cf8ec20f3a1e4c76107910f363b083cc8edb1d6c3b647738eb61dca3c7c75d0f1d16863af85a08b3b1d7c2ce459f8ebe167a2d1c75f0b4517ee2f385fa8bfb179c2fe45ff8bce17fa3e9c0510fa548063479200a26f1da489b52358ed248d2907c6a9241d481e3b29206a37b014c8de42f784ee0bda8cec2752339468602991a0a33f00fc8cf51d78532475a8ddc6ab237547ee02891faa39f1d9c8e751918ed246428c4c2752311462e051918aa2fb09ec8be516f850e45ba12ac05304a9095e029825684b3014c12c425d80a60972237c05508dd1e8e3b287a28f431d943d047a58eca1e923cfc7650f3d1e9e3b287a684b7014c12d4237808208da1f0c76907c116be3b385ae843f17cc10f44378be210da30cc5ef0c3104f6028813c827f014409f414380a2050a0a0c0510281035e02780d6817f00f405f412b807e04aa09dc0510275185e2f786168c2b17bc30a46138bde184a11ac041046908f6020823c8473010411c423b808208ea226c043089911460218450889f010c22744538086114a1ecc76907b10f6e3b483da87bb1da41ee43df8ed20f7a8a0c75b22811dfe3b1877e98631d6c618528580824a128f0c05323c144c602191309e330ac41568f188f6b1ed400a40a181ae027c0508672a56f01a408f87e90f8d4ad66548b2106262b5a959c46f0be210cc37452b18dd2046495552af8cd60a9415186e9255b14242858030a55719ac955526782a600ec93352ab8cd2029c8e852a98da21b5c3a752a7809e014c1844c318ebe1d8461852a58d06089415a4a83951a16fc54152a380aa156a3acc5f30cd608e416d47578eae1b343ac52a1894e0344053529f8e9e1d440b683b2a53b126c279529b8b0e156a942c06f004208e242fc28f081a243c42f886d250921563ad8854a43f17a434e87192535240e90f8902a537091430347898eb61e228cdc15123354a6641982ec8eeb1bd433f875b0ee94a5e37a867f0edf1d6c3b752958e3a478a421c843105b237c4165293a0ca3ecc1aa90caa5230fd4947c03f00821c0c8a747718eb61dc289ec29322794a3615e8672a34714142e1859e8f131dbc8d18788a2cb170c3c34855a2ca2152933c51924cd4a2e29f86e8a5130d2c37452878ec20a4c20583c6a50b246c8f55283807e01041a083f506fd)) (q (ReplayFast.packedGroup 6 0x1cc4a6ac8bb11b5534e468880ea9a34fbc8df54cf917a229aa66c5f9299712c4a64c887117d451e229848b228d531e19a87cea98b1a5c33d86aca9870a3c1e354c18c360c4435748c98d2e1c2431288c9237d52fe36d8378a97b22d446c54bb8c4a17eca5b8730a97318942fc54b7916a23caa5ac16b296703d410554b1a25e46faa57c345024e0deaa56c2e105ba08c414d8030a95718742fc54a98db21d52a53c6f907ce1dbaa52d1c90f0d4e0e3b493829193472435648498dee1db21cbd21f048a23244248396a94713f407684f6a943044408987398e821ce4374549f85d6091aa4ec355044d526e09f949982260444374549789361aaca33549588ae1f9644087e4a92703f409154918cb21994269548f8c724dd431f44c189a21304339548d868e0a8c1ef548b823e0e9ca44c8530fdd521e23984290242519422254858c060922a41c15f04f20ee2413c603049211744408826a9031fcc097547f81c200d402480fd0f9551f624784fca8f70db4095544589225112a3cc8810ff913d608d83550a320df45b844ef89de13d2a3bc6a10f4d51d643587daa8e718f4a38c0810b2151be07b84fca8db132c27e53bf81024efaa35c12f0022091aa34c283065d4a76353929ca8cf1a3c9c8546590d61fc2a31c1b31f55518630e8d18a8bf03fca0e545d8c3a111a8e6c6792399516e23b87c8a8b3021419744cd8cba19c416c44bd897a133433952fd82b64bf2a2bc8c7101d50260739408a8ab1fac3f04115822a1ba2a29c0fd0241514607e9436a89f085c11c544d84ea0952a25c06500c6019c113881b0fde1f64a24c11f001602b2a1dc06500c60034008943aa88f152c09f54458e9a18f2a21c07d0c7151063068638a87f14942c5543d8faa02b2a1dc0ad27820482a1cc0ff024150de47694358fea50ce3f48120a863002c057542f90361fbaa16c43d18bd50ae1c6820f049550a6215844ea83f022ca0f5427a4a21f7aa12c11f27aa04c2a11c08b0189507e061941f0fbd5086082817702621fdc401541fa4a202baa0ec08d015a05dc3ff87d0a8371afc3639419a37e505e89f83c6a7eb12942e685aea2a34ab49fa855902724542a0ac27d047147368e6876ca7a347bc9e8541384fe08daa08c1d7281f03cc8b6540d82924fec08287e10fee04c2a05d26b16c62b5c1f28c06a813025405f5407883e035421054058a221ba25bac6fb0dfa1bbc5ba54038b82170c69154018c8246fa85ec5bd21794ffe3e788f0a7fb49d42fc53fb811e030a7cfc037007600e47cf53f982ca0dfa93bcead1c8a180c76448ab81d60be493b80a08c5f1f1c455862ea7ef057c1dd53f5a55a15729f9c11900614fc603d83baa34711fc8d153ef917624529f6c20f044d4fae1638236a7d30d5c71553e79b820d5c71852419a2e490468453e585f203ac19353e38f1a45168a285e0a4471da414f86ab24460f7a9efc29927be4ed29f0c29907b94f7e36a83dea7bb46e43b953db8a024e829ecc5010a3d4f5e08f93d58fd21fd29e9c31101520b729e8c6a30ce54f3e38283f706821dfc32f83dea79b16d464053cb866a4dca9e4c29f27094f1e1368608a78b105c14f91e30db60f8296bc6f725ad4f0e3409386a7831f5c3f653bf80f60cba9dec29f07c14eee24a84b6a773182444e857ea76f1c043a753b58d1a0fec3bf53b3821e04f29d8c6c10c9a16729c0c29f27024b829d7c29907f20f629d6c41d0f414eae346877ea663159499853a98e2a2ec29d3c6a30e4e11b430953a5892218fa9d1c2250dfa17ea9d0c33511cd4e7e2f388e691df0f9c477539d8d3e1e329cdc6f70ee14e66382877ea6bb1e6c18748fda6ba23f43bf53978e16239a9cac29505b94e4e14a830aa7230a54339538f81c202d29c6c22506b14e2e281859ea7131aa420b87a6a70f110c2ff538587ea46429b8c3f526e14e0e1a092af23214e060d683e0a6ff1db48dc878aa6fb4abc1ef533d89361a8c99e537b8ca216729bcc09500614dde343876ca6eb1c7c30c4b738df21bdc5b945398ad214e2423c84707254dce2f4871911cd4dc61a083daa6df186c30a536d90c61fac08f536b8f9e240290bd21703f54da63e487e0a6cf02140408592a6cb091484452e98e1e4ba28f2c50123c94d8e33882dca6c305840a0535f84f2096a47ec6590cbe23f29aec6cd0daa1e8433383d8a3b31e643ca91d9230d4d6e0b483baa6b301ec27e535786820dea977c3f925dd0b4e1698672a6ab057409d53538fd21f129a8c07b0b254d3e3558672a69b140428e534b85320f629a4c3410dd14d1e44588bb11ce147c1a78732a68b244c3df876ca68719fc37a876ca6830a648c8533f84620b62999c50326654cf623684eca6771c8c350879ea27344e42ce86450c9a1db48dc8786a6731bfc47353338dee4b5489c859d12264cca99bc8af115a1efc897876d0c821e1a99ad12f0b3a4cce3268786a663186c3a7532f8c361154309532d9152167a995c61b0aca1cba994d1b90edd4c9e3528612a64b223c4855323a57a242a990c6810ace1bec280931f88861474258931d910a223298dc6a10e46120c2488612a6331a8439186190c2609ec31f53178276157a98ac27b04a94c4e28c8fc6a62347742ce530f8dee4b22986c44510d601a2985c0a109e14c2643e88f0a60f23944895305853e0c3a981c8a91021) (q (ReplayFast.packedGroup 6 0x55b6ab687c4aae303846bc556f8f921f143ea94498fd25122ab6c7e9024955ae2678450aad3336c66e5567806e00ec6db556581d6558e17c832ea56f00dc95b553586da27aa4fec0550cd617bc2f8848108de282c16f82dd008209fc07b89fd2a6a021aa6ad4d50d5d5586ab08e5f04c63922ab0c27104ce38da500c04b14023922a36c48328d9557e708955d9d6a176c75b555b82da120c2c955598ff204c2aabcdb90a623692aaac0ff24cd554e04180850779232633b88c8aaa317bc67d8cf799e2187467b554f8c3a3282aa6c5ef18ca317c30f8c60973318745cc554b8c3e2e4aaa4cb5316b6110c5a85547a4b20312aa2c0e1011a02b4aa1c17b03f95506a408806aa7f17bc143863b01060ef24f5c5f313d534ee69b8d350c4a34ea69bc61f0c4634daa9ed157107d54ee2fa8e0caa7305240985537809a01246ec553582be54ca66dc5ef19b6187c66c55338dae1b8c2af84db0ab954c676a8ecd0e5a39f2a97c0cd09e554b62f785f304b154ae3cd87b08cab19542d155298be60a0411c52cd8d02110c966552788863a82a92cea90a323b32a91ce0d0a32384aa41c5bd0a0a167aa3fc5f1089d51b62f785f10a8611baa23d251015950a626184870899491e1c68dc892b700fc4ad520d9c6237041aa8e7a98571ab4a5e85f89843121c07884c709f928562f78cf319fa187467c4a078bde01c40378638940738842fa8e70940317bc5008a030c3a281a505c0f128d927f60b68087050609fc16d49f181a647420cac6d70da2123c9234191832a06448e849eb84fe08e24f4c26728fd0a467038e0106aa36a2121ceaf1d8a14c46ef42118522090c11183390421273614383b292b7042404b91d0924317bc48fc083010218e20c3c18b030e00c2439c6970e1246fa3a1c5c30b7e3082308cc1f0b8230aa02ec04900ba3d4a307c21b06950dd60b09446822705842a584830b1d01760268f7f1242548c1ba8f51124201347bf860f0a963e142a98f870a4a044c0258f6d0a32247c02e895510e618448cb8f670bea0d547c48f770e86520a439c0510bb63d847c1815d01ea021c8c182751eee0d547b3405d8a323e1c2928009000a016c02e834d0e0a048c3f687f110e6227c222857d095a176c7b085b9034244d21bac921009a3dfc307854b1f0a044c0258f6d233e0dd41b887031ece3ddca148f7d12b63e2413d920c92b71cb42fa8a14924301347bf84811f051846004805b00ba15f422488731139183e089804b1eda01347bf917d1f1218447c289210106021423f813f1efa00ac08382591ea2183c28c89eb0e5a0eec7bb49218c223e140268f7f00963db48be8f89124204fc0af8f770eae1cb44f589fd0ace282a490c113009a3dfc016802b020e11bc7a8860f1242113c7be851913d627a439685f51eee0dbc7b3492180963db4a418f770e5a27ac28c844f1ef9183e0268f7f00963db430786cd0e0644c4a8b8f7d1ece14642fa89e88c2301347bf804b1eda45f47c4811302c2120c09f858f020e1c0c89887451ea23df47bb91971ece0d542fa895a8227012c7b6804d1efe368c6d0811302c2152c241813f005a5264308846e8227012c7b6811304f209ec3ab8f77139a3e12089cda11b4601347bf804b1eda044c7b0815d12423ddc4f8813f00565264308825893e3012c7b6815d009a3dfc6d18da113e2086c12c951d077524860898f61124203d47c1551b894a13ca490c1131ec2057449049cd939a3e22490c04b1eda01347bf8da31b42248412c802b043627c409f49219f0a012c7b6804d1efe01446d18da10c1a1844a8e8f8929321cb409f892108ca021a4f8c5510aae1ba2089cf8500963db40268f7f1b46368408985510aae1ba410d89f104b209ec13c8f890e9e3ddc4e6c72d139927c60268f7f1b42368c2ab85510dd214947c2951b00963db4002805900b61834a8e8f8913e21cb47bb9483069a0d8c7a89255840620243f4811e93e3016402d805d24a9044e7c2804b1eda01347bf89f10c1a1844a8e8f891b42368ca4c804b1eda01347bf81131eee1cb44f5813f0106056c7a885192a4750a47be411382be520c09f834502261ba24f8cf8500963db40268f7f23463df4a91916b22fa3d9c7c485f513d227c42b48a14aa4745f4a91815f0ead548e09f917d00561d5ca90c27904b1547e083815b027d547630686110e9d546e0268f7f0bb63e0c26d8f86a33f056c8cf5519842608d283ac2eb20e9185e13b82850c2d545e11c919705021852a8ac34705460f62a89c619262a184aa88c68f05bd52e637794b8aa1f03bc07b84d28e7f1cdc39f86e8aa1b014402781f6aa17065c2549506aa130a941ef5507832e0a941f044a98dce12a2152c67105460a9447f550588865332a81c715237d4ed638093b4aa030fdc9cc54ff91e21ccaa7ec7130a0a44e2a7dd3290f0d53e635385d723e953de386856d29eb1db497d872ea9e711b49d394e90ac618643e9827b00560952a78c5c70f4d53bea6a86aca9db057c0a054eb90fa2402255c8cb0d5912a62d784ab095153a623687270ab145963899164a4bf1f2492f54e78c361ab2a72d1f3032e19c41f054e38c4a1cba8c2c5ef23094c4e8889313224d53868d7891b237d537ea5b85fa9073038c18e80ad24a220e2a6ed4b70e5d536e8df864f078d536642088bb11ce0d6c28a8732a9af) (ReplayFast.packedGroup 6 0x36c19782f91b1527c636b85ef0da21d54937848f1c21158625787d50fd617c4228866b0dca1b446d4856103560b7c16e9585069a0dec3a58e132a46054c09244af8be21144706866b0dca17bc36884af1b5215840d582df05ba56141a6837b1c2245ac47a874b13fa380c70b8e132a4640e47078153024a10a430187e710ee11622b0cda90be211447068e090dca1b446f281c301fe1584700837f06ae27c470387490e96385ca91958a93e338241ab866b0bde17cc154815104d6047c3f688192b32564470145619b5217c42288e0d1c120b1cac98e051c06012c131856113d655ec70345619b52379407f85f108a2383439486e50da20d341bd87490e96385c709952308f6054c1c09267142a4adc3f880df113e38446c5857f09c2170470a44af8cd6563c15481a7037a379416f82dd1ace09f4ac2808d024e02b470880d901b651bc1978d8b00e227c21f8c68d080a1b5c371866b0bde0aa42db856107e2554425781a7037a379416f82dd1ace18d4ac2808d1c2e0db40568e111c0e036ca378d8b091a12042708e131c1e38542ac872d0a565182257c561080a554434685b50b6e36a4ace85f108a2383433585ef02de06ac16e8d67062218d470b8e1128de3334257848d2a4633bcacfc62319d956762b095510bde567431a8e16ab3b554420281c3016e158434685b70be21144335958f0dc61b94ace959f0232474403895a380da164aacfc1610b261234708559d9b52548caa6558b8bea2dc2aa8c68d0da2101433586e5036e06cc16f82dd04fa56149ad837a90cb3a9c6e083811d910fc62b0868d080a19ac154876b0fb2219caa8958b05be0b7413e958507e24d6c43243f1869a0fc2ac5c1ab036e3792aa8c7d50fd6158434684052aa206dc05b81bd1c1236a407f958b1c0e56561a98151023d562e0b7866b2b1e562c4f5959d05b1562e6d480ff0faa1fac37286d1069a0dfc119811f028e4fdc6e45551aaa21f6443385610d1a101433582df05ba359c432827d26b555460b787d910ce1a34202866b01520b7c16e827d2b0a21941b6935b038549a60a38cf581fa04ba432c68d0cd6101416e82df2b0a0d3436886e50ac20aa43b5837b03660fc61f88e088ac31a3436884050b6e17c422885b50cd6563c3bf85ef0be60aa43b592690c6a567c16f827d2b0a15840d3836d024e21947468ded1d0635c4734803b08f60384ac4815504e61f543e4804b008a38ec95582f504ad219634684050cd6567c16f92692b0a1dac368877f0b6e16d413e8561034e0d342f88451055233d44324d35870e0e9a432cdf11aea038404683f1015a1f5c4324cf58ed60aa420292690bde1a34368877f0c6a19acacf82df04fa56142db85b50ac2069c1b695512b1637ea2b0c34d0bde18d40fc85f108a21b9436882a903860dec0b785610f6234d467a8d752aa333342f7955099eb17c422885ef19ea36dc66695519932325c6a5c623192933d667a814f01c202b4005936c9a6b1b5c3308d7f01c233d4056808b1d72367c07b832f09c20be43d34cf5ab2a1f622b0c5ef0c6a3a346d98d710be2114474183110bde333425785611a6a33b42b98e871d12334e246946e8ac317c42288e83199a188c69b8cef0ae63a24743816d091a164a257cccd0bde55446a28d2b198e352c28b8695092a168c2578560999b17bc66695510886334c667c61d199d3336312861f199a110c67a559f8bde1a34368840524d218d42db85f108a219acac786e505521dac0d580b7037a0b1c1bf959f2b3a568cabe95a51d1a3a0cad385f51c45569e2f78b8cab4b55f436886e506fe563407d895123a1568e2f78e691cf638845018357171b2e2c5c786231719568671d8de901fe5632acfc5f108a236dc36886e506fe56746d8957d2a91567637186e505060ef4036815f2af304648e85575aaea3ae293fd57924fe38c2accc35727d949a634686d1080a16dc2f884510cd6563c37285ef05521dac16e82d9035602dc0de959324d254a4140917106f555fe0ab814f1b7949a6abf95812ac256749348e7b1b8209fcacc559d828a055c0a78dbd0b2612346dd5269aace49a46d88db71b5a36bc4f5847b009603941a6959b8f92218e43183f0a4d3559cacc808500de020413f91d10b26393c7388e3901f649a473c55998be608e41a6959926da03fc07e8dc6ab3301448e880fb26d9565e3f7959590ce0fc2ac9c66b0bde17ccac8d04304b15606ab385ef0be63a347288e691bda36cc741827101ca09fc4f5814f01fe11ec1a6811f0fda182402582591c7555feab386e50be61b441cc815506f608e49429197010a020412f91d10b2603ecabf8e8d1ca236cc7418e3b1d1249a6072847b009649a2abfc15507325644ac9957f14165602ac9c3f110c6213c3f583ad023e1cb46de559182aa559c72f8ea71b82392476480e506a6047c025847926a5563e020803d05bd56360a7957d26db4db41f8558b9d1a1b942f986d1069a0de41f893eb10ca35fc3eb958981c2561e04680acab0b17cca0a558382ce164aac0cdbb0bde18d41a98e8d1d061cb428c9550aaff39e474483531b7951862f78d1b28c234525ccc1d5061d2e565cc8b94aafb55f46d983511b5555f61a983551c4555ee1a99548a7f30ed49fc83baaaf309b41338e1caaef00ec01c8e26aaeb11ec750523f841e48faab9c7eb10c5)))) (q (q (ReplayFast.packedGroup 6 0x1d140855543aa8602baaf9c73d0e6a5262af8c4ad089957be1aa83ac85c305ac2c942d785ae197c17055ed8922164a099c1332bd751e422d55e98afe50cc44c460d8c1a0962af3c16d07755796242846eabc706f416e458f82da1d34248858eaa8355040fd55c7ab8e047a23fc42b08fe1132af0c4890b15577e04680aeabbb1c942e89592abb705249298130abb30a1c04355d782d6082aaeac14b04e604bcae9c3ab286b214c3fd4cf5828e50d467a55d184f20ecaae7c65d09ed4ece0e293b2ab9b072c10555cb8116036c06155c982c204fa90ac1fb242a0eaaae3c7e92b8b20240fd55c3820e079409e55c1850245ea3d2c6a70f4916462468590a8b70134a2d40198032007c043436f842e0d2a00bc017003a021a1b0c36f06c21ba2adbc1dd2b6d51269289448a913522409255bf8092485a216c42d089956f631b8295277d56ee1b0823886e304ac1b183710dd156e63518614a873053ca1c40998132026c33955b78a8e5682adac48d02c2151c2c555b38916113aad8c2eb0189546613a9518ab5f202c0fd47cb806e1f2aad6c4290c061162ad5c1df260156a61668328ab4b1324acd55a182c24ecaacec4d909c619caacdc48d09f9564e35387a6ab1b106c12a558b8ba24e22961c5d1258556062178450aaf70bc417e8672aaf307749d9556d8a6204c2aa8c0ff06aa047a12bc02f08d2095a69ac2651a69549e0b0854702791f1e3e38853074d5186412824aa8a301fc03e844f282300bc11c540d80720534024847d278d499609092650af94fa608787d2a2bb01fc8ae536d804e035a95bc261041e08aa933c14728a1493e0fe9193024145863a585889d2f03dc8b04d89807611e43044ccd811e031250bc5311bc122d62fd88b5118527be644861d191527a64f092770c06176c72349e19d92176c7674867813a4742257d3e71d190fc606e940c870319ac433422d87021a3436884050efe0fc43d4866b2b1e1b942f8876b0b6e1144257822d05be56144f481a706da04a409392ef04fa19a433585ef22d633344f091d11d2e296a4f0c5f108a201c403589ef13c2285c27e9526999b19a43358d890e8e333474b895723a13a5e05380eb019e0cba666cd890e521984335813b0842369c95580eb010e11c42419537199a3a646b98e6d1c7a3754139803501c205549274da7809e01ac187832e9b131b5c2f786d10eaa49bc503807f25564744069832e93d307e437285ef0da2070c1bd87490e960ec48b5895312ae36248e8818902fe27a26c4c18502fa27a621089e919df296c666ca3b081a28c24f4d57f1b6a3a646b98e931d2e38f46ea847b0a3227a24f8c40d1755255e330866900e2013c02a806b09fa13c24a9c051021e47440bf813a845b17c422884af0cd6563c37186e50da20aa40d580bb016e06f4163837f13e2564c4a991d1023208b414188dc92a717c4228807112ae25744a98a0b2a4d08b636886e506fe33340a785f108a201448e880fb023e1fb440c8cef24fe08b4ac695a127da388a116c22d1c4133be36886e506fe33342f7926f091e3a1cad28e74999b17c422895491b6d08b673d8a0304da08b24f8c2c70bde17cc50a82830e9209644f84a15aafa388473483571b6127c6163957d055249fc4f88dc11b6e36b46d88dab0bea083c1418229065e204c171881d290a36e44fe8dba93e31b44372837f0dae27c45058083010a12341d9875493e34fa474344af8cd6563c36b86610cd21b8c37285f30da20aa416e82d9035602dc0de9593095e27aca948239250a1d54042808123a2282c2c581190a96151c276486181ba366a257d5670dca1b441a6837b07321d243a595812ac255fc43284af10c2394c6f88e3f01ca03fc02592b690cb11c4505957490c355fcab384af07de37dc6f48deb0a32012c072956c895f36bc6d680e50096566a1f7c0ff26d90e0634684050cd612bc0db82dd095e03cc34684050da20fc43bf89f1069a1ea4394866b2b1e1b942f785f105521dac2db81a1036e06cc22892ef05be559c1bd82330e921d2c8b6916b065e0e047468ded1b663a0c6b88e3b1d1211eca3080ff0096099c0a9851924ce047c50a87e70fda1ffc304817701b616fc6ca81d51d150e06079916d0be2114466683811afe37ec6e08ec9011a219407f847902a614643f387f124ce1ffc44f817702ea15fc1e085bd1d32504476743818be21144ab3847b0702369c6b28df71bd2054c28c804b04ce04943f6860901b603546c4438188f60b8c2f884512ace51841c08d611b7a36b4025826707de496443080ad018a1f546c287c9039a05346d2486181b603546c243ef8fa2218405683ef01b60f046c294071b690e0607f8cef0fce1f441c0811f1af6017c05654618dc61b94044808f011a357c02781cd2af133be3ff925901fe05d41e08cef1d2e35ec0e98d9d01b60312677d59707013336ab38d751be236dc7538ea31c7e03fc046815308fa012c133811f0fce1fb43ff860902ea036c1e08d9703a63a4a4f8c66b036e219e16f958505b915866d481531c2512be2028e090d1a1b443bf83f10f5219acac785ef0be617c4154876b0b6e1144706803b095e1f6492888670ac2069c0de8de505be0b746b3827d2b0a0d341b6812707de381c1e08e0b11d6380c025826513e21d1c70b847b199a1f140a58dc900a255949554ccd81b2) (q (ReplayFast.packedGroup 6 0x5bee1a09310adf31c7c30956f78daa1b6c3aa45138e5e144ca5c56f580a6015430c56f38ce20b6a411c8230ff15ae634a96b8addf1c3cb7756f1892a12d2b77c33529b15bb612288d48c0f1a54311870b0c0d550e04680e12a854f5e9eb812eadd703fc08f525581fe053c92a56e9a32607f2b73c03700761482b72c6230e161cc2419c5e910654a26016802f25115b8e22184950cf6221425856e18236147ab6fc0cb01f14eeea6493baad0b179cb4256dd8a3a5b6e4478810a2e71bc48b9569f8de25a7ab67c6f12d9d5b6635584a50ce55b5e22194b8a2e71c348b956d58106020431f56d3a97a1ab2b3bc6152cee1862419c71711cd0bb617688330c0d535633b862529aa595ab68c83511960bb4357936f847e4dbab67c5e90e165a0ab33c3432ccd5b3635087230c29536637894d8accf0a5cb3356cb8cba19c416f56c9808200f416b56c7847e185229cc70d0a71332633d867719915b160168198ad8704540cc56c1882a4f229d0c70f27415afe07780bead7b0a0c19356bb84620b7a9a0c3f326814c261229308a7e301f49f856b98c461aba152c2a509520f7ab5bc6251aa55ad61f086670ce21e9cb59c6d90b5d4ef620b93bcad531bec22196a92d5f140cb5756b1917a221495c54bb8cee52eab57c4950b455ab633b8625297252f435756ab8f9e22dab54d4cf0bfd5a9e14183baad4b122422756a38d321abab50c71f0c295a7e38685690e655a760b3812a88d701542358030ad3719942d751b3a366168ab4cd189060e0c3c13e967c90fb21f446b530b8cce19ac338930aad2f0a1419856958a06168ab49c051009e07d2b48c0f706615a3e21a8510ad1b1f4c2b1568b83020f72b44c18107b54c2638586950c46181c9848730ad0f39dcb42c8f32d071d7c28188e4ad030eec1be567f861e59f60758330acf70a9425483e0a3a71aac8e95311853e10541f05165a2ca14142e19311122559e68ef88d6acef121431f54bf8d9a52fa99fc297267d04f60af813ca9831a9418394c10c2959d606684eeaa13065ca845673820e04f2b38d4ed0282056c1bd4bc78e121c545e3566f8cfe1bd42fd51db8dce0d148ed85aeacdb4fe41bc566b80620154b225669805e10ccb2256678462087ab32c425083e598e0c0966186824bbab2fc29905b14a6612292992ca95976143863eacb70a3495256598c3e487ab2bc6fd0c4a593aa0ac68f2a22505416e54d78b761e7aa53d4d70d5d48863468299244122d633b861d116a5952417c3eb051a0c4c8a092a5105e2432994d329237d211e38c8245108e5952477d4a7245623bab2ac61d243d530e19b83e52985567e312959eac9f0e7c387873093d311544f449fd8cb627f29e8c5ef27a145462e99150a6fb1da49be4883892a220a467c75d119d029633680a4a68b19e49a2564b8cf2592aaf4c1532bd10dc60b283709b4f01bc6d3524f829e493ab16c4810b15522e0a8948a904f11dc41352af8ed24aba959c055256544f624a913ca9c31c54a70560988fa58b29a6c6f72699576e08295da8e871c24b0446118e861842a22c287288951ce2489472872f1c641cb541b8c92506a916c5bd2459497637d925c8eb3196c3ac48318d3220c28cac0372329593619e964eac8b1a84b2655038d2e540ab13c1512c4d58862439620a48b0144922555182a25542ad6c47b2b5955b60a6956cab330984acc42118bce0842a4ec14f0241507e06d941ea90b099ca4252f184d652723e6c70b25e117b62f687ccac871c8cb22563d81de590aae1c1612c79131624784c4ab7709fcadd558b82b6570a306c27b0c19551e392958aa7db09849f654b98cee52e21c0c65b070151ee0b2947aa7bf0fec9ef53eb81b6508a476c27d27d523ae0a388ec918309dc47548b98ec2230241bc28311710c7e06f831f2a8e20da02ec04700b9594e244947ea8ef1c8ca3b519d842646728c4c0412311594635580d5061d538620694e1121d593e147840d078d59363919512919f17a446791ea814b04540528198a68b4d14a815617868a585ab25d3292a0549960a99264ac9308241038086a73310049cc56478c82191ca0c56458baa51da91cc2832471590e13e82c70661590613e8234ac7f0a1431f563d8a9a04fab1dc08501060954015813eac73021403f8330ac6f099c2fa820f045158d62e9855aa8eb019c03080b528ea111ab19c65d09e558c635584f0ac5f0a0c9df83baac5b09cc0ac87c8ac5700ec43887c900121112b14c6670ce213daa25c17b021950eea1d944aac4f0d5409247dd900e002c3ee562585ce3332b11c3010ce5588602180f1098e021c011844cac3f20ec406561d843a0a9a262c4c508a5586e3908562ac0703c4b014e97850a3a5a051c0a5014619cab0cc0f509f9585e1a18030a89b084ca26442b885650a2b0ac685092a12c2922c15d24894d263b49348ac270d0c1a291eeac234bbc8c3960f831206148e8560da3961ac2186d2590fe6030c005812e860b0c3433383049237246c3c65507a46618e2a55c6772955169637385a52a0d582e33c94a6ac131bb4a7d56078536029a67ac0fd19e9514e0a39452a34713bc8d1847f09361a8c2795605a4a2577ab01c4c7017d5806040807d0415045eadc846e822b045c08a55ff8116036c05755fd858619caafdc20f048d57e62418086abef0524adf55f58e76) (ReplayFast.packedGroup 6 0x421e28385c5210e450a100c9071202239c8fe937a83ff07fc02f8200853b0a74a6055018e4e172428385630ab2184ca72c1372bd953760af813ea9731a5c9a249af8a0e17148a18183210d195632a83ce8a271bc431285128b4b0a3c1f4977d24560f1a2bcc62529ba52e21edc57907b614e62ca978887b714e42bc8bab0b4a324c4d783da9d370fdc8c8865f2a010f6e2d28c9318f614e42bc8bab0e1e1bc41ed8c890bce23f6b41891310e632322d2c5a50a7215e41fe88fc935f10445278b17053e0ff4b4545a598f61ca42d287b087b70ff419983da8b4b14e42bc85a5135e0ff41ed49af98da15a4394858917561c3c378833306822d641da839f2d0e5a7a1edc3db0302293a2d2cc8d0a7215e45d589b3135e1bc4392979d16b20e7c52796432e2a322c9848b168a7316945fe8bab0a72324c206833d0e1e1bc496f8c8d10e63a6cba852df8e521ec2881d231122a239c3249758a2031bc496f50878e4e11b4a7493e90ac516962d28c7a9a6f193c1e745a58b6a15e229ccbab17fa0cf429c85bb28ee322c52785a518da5c54ba48b1718f6323412296cf2eed169629c85bb28ee322c2f48bab067a1d8469b972c8a732eac52785a518f614e42e797612c862c5c6458c8d081609143119103210e43f613d825a9023091430345a5949e2eac19e8761191a175ca3b8c8b0bd25b3c31188c32e5a487c6369715162d14e63b087290b1214e46364579936626bc2bc85a50b762044a858a4e902316942dd85791022324c5d58a4f21fa104458b829f01aa06041ee81b903e543f64088c9318f6293c2818c910af21ca43d68bab0e1e1bc474d889503024dc419a8b588b4b15e4648881119262eac38789b3135e4ccc63d8a4f032e16949fa4ec3832e172425494e4920b0e7c86745799922204464987290f5a2eac38786f117fa0cf42068e9b0af2241463d85031129241652788a58306450a44ac75b11ca239c4898907220120466488bab0de21ca4bd08c6d0a0220445fe88950b761e8ca3b8a4f0db6322c2f4875b275e5c8c5668b592282531c4804895912a31ecbd08c6d0ad21ca42c48c9117561c3c37892d5112223cc9088a4f0bae5e8c87e489590222ff44d789b3149e173ca854811af4231b42808c910eb62eac378833d102216eca3b8c8b26e6241c9a18c889023204463d8bab067a5e84636850119221d6c37888950e46322c9b988a5120e241244ac729149e175c3d1481197560cf4bd08c6d0a021ca42c48c910eb61bc429c85bb28ee322c9b9977e8a732eac19e85690a021c3c3788a4f0b9e3b0c87e88110f9e225447885392f470e2439957a18e521c943d185d5149d5e7e3849208af3b1c141fb9382aeb31d7c3c389152eb2244ab96c6f10a025cb2bcdc5ef2f3318d476a52818cee0c4c9d19281254954f619b828f044a0f34a9e835ca833103c34f829328315e5eabd915aaf2b239c452859ca497147c925859caf2718942f387090eba1bc448b8915117a22ec28988e6af23035435591d30ce20c2abc7d157116d5e3633d9786af171c14201877eaf1316d463d57878b6e312abb7c3e92ede4b5abc2c6a70f41500633382dca20350043b645798e5216243d68c6d0ad244021d2c6f10af20e94399532ba74e4caca744a738b8629cabc1d32f1149556e2ae955b0ac55e0619b829307994cbe38685690a02224c45d8537265e45cabbfc907259216cc625577d87d24b5a8d2d1a527155dee33b88d0aef31b448c48378aeef230c3035773831a4bbab12c0df2c495d26bb99386ae835d24ba0977383065dcabbad0ef21e61cb486545238d02148abb9c6652ecd5dc639286e8ae935d248c09740aedf48ac1e5576d86ca1ba2bb5c7b30f3d5da60d685ae8f471ecc3d157678a0e171c2d75765831a450abb1c041007e0dfabb0c6a9270d53c62e59592a70f1c94a7845238732110c378887511164e1c8e182210e5a0ddc08d8522ace7056cb39575f88da1c9c3519512919f1a6c46741f5833e07d28a9d15322c55d764549162aeb7065c988575991ce47749bd57538eba5d4ababc5c326655d5634f91bea96352c448054db90b2536aba9c6530d96239c8d794db922a536aa0dd1eb2d9e244a329c65328355d46b418912ae9f43bc87185191f6502c604580db01615d363698562ae9706349b857498e4a171c3d1545980fe516224fc7650d52127aba3c5cb23555d162dd933aae87536448357418b8e481ab5ac5cf0832065cb5a573f8f360f82b9ec7250baa47d2b9dc34107ea4b82b9cc48708a55cde0f6879b03dd4f5e07e814727ad5cd620d97338bae564a235c46b2a254d2e1fd934aae630a5446952e1882e4b82a63c70f298d5cbe3508612ae5b1c349ff9172a7231a341169390ae57122422957158e4a1aa4b8a5729919622c2b93c5d728ed5c962b986f12dae1894b8e88bd0d8223e439757158baa5c52b91c4192e115c860fc81c2ae3f1c942ac571d8de2110c96596d6ae37106491a57198c364e9ab8bc6a92e2b106c3d3571385ae5c460de8376a4bb140c92e52f5aaa64bd2a6ac69929a95c3e2808538a72f17a49cb570d83021092b85c15f24315c260c09370ae0f19a437457058e421c0c1a092af25d5476e1a191da90671bdc3ad85011065530612994c0ae0717d422354a98da652a2975c34125d55c0635584f2adff0a7cb7ec41507b9))) (q (ReplayFast.packedGroup 6 0x3142223c62327410e862328c8725721bc4232870f067a1d8428183db0ae64e7c2dc84ad1aa2190c32885eb196221244838901111622ec8fe851f0a3a48a439985a308f6111c1d0839f02e221ac3f8811e9aa31d8419e870f08ca15cc9cf85030de21f3c4808d51109219e46a64d5188ca1c3c19e8d50a50f0cf49434d518de2355c6a8968529b54e7e28186f10bce4dacb418d5711e6536a96ecc9d11fa315a95cc465190e0f6c232870f067a1d842db86f1257248a447c88f311965a0c2f386430c921ab46a652b98a0615cc30d92b91a9a188c9d38d48a5731bc431288fd19a939ae2f393ff29b533ae64e86251955232607e942490e70a4c1e345238e4e591a232c523081a119491888730d3732342df8c808b9331742df8c5a8a4716d4206870f08ca21cc19e85230de2172434d979319011a6e2e48465119117262e485230de210343878465237e190419e869a8b9310343878465237e47ac65186930e5217245b3d501210d23269188895992216fc6424523881a119443985230e1e46fc3209231067a225464085bf18b92256633869b894a2252291c6ed1951119623286f10d76148c48991dd0b6e16d45b344658a4611941ed94e30b6a232464044658a4616dc232891512321f0448991dd1176245c3b085b518b62d9c5638c4518ba16fc27f86c50a0a0a3c3448495149234dc62c88d10aca174c34d94e918c12d9e62d8c4524ca3172232c7290f02148c23289058d1a1ec4bc544658a46244c8ee84650d761bc437985b716ce16d45b6926516dd119667585950e520ed448a88bb108a244c20687810e1e0cf43b083bf120a4e7ca0d9683073e593c2f38e6b07265a7c30d8c6f192a107c11f8464920b22ec4824ceb922a22ec3878ceb18b62d5c1cf87330ae631ea675c5b50a4524165a98c5f2cae318a291c5230dda0cf4387840d12261efc482979317334d0c62f490592261efc482934318f924162d986ed12261efc96493431899148e482852329c6319a291c523120b0f6c67545238a46172639487810f5a31dc96e8c668a53075c5cc4523993632144898857081a0cf4291828f079e05bc8a145238ec20cf448a86ef0e1e179c47384ff122e221445e85290a4617240c185b30b5e1974249867118ce315495c8ad68a471ca43c087ad0a5210341df8421120a16cc377891511761c3c63385730e66148c62a49058e520ed44828b62af1b19ec358537f8d2e1ab269bc70f0e5e5e343994895912a13fc9bf876d0b7624042d7912f22ae34dabc6c72d0bb95d4e99b85dcac3f587c0fd4d37a37e05bc69b4ce18bce1a0467054e38e1e1bc48814ce18ec21a7c14988d09193103446494e319c1232633d88c899c316dc65b48c990e624643e0891711961a5c46486ad19c2186c31185731a525d4c2ee57618ba653a2baac6f32c9d5d4e2e093a71a01590e3b0828f0cfa2342a71c40d1191440e19e87610b7e140c88154db8dde538aa60c0e5242d4e663b19760a5bb14e42b986f10e1e1ca419e87610a4a170428085892eaa48c23e6d2dd0f1d194e34693988a530f8c29496432982194cba98b628ca70f8c206833d0e1e536c45d884510825064329839f0de6593c1ad8359072a0e4c13387cd0fde514a3e6c20f0f995e1e2b685dcaa0311b4a80577f88fa1f22ba9c3ff15ad5b763388308ac871c3cb214123a6a6048ab21c6ed0c9d49962df92ba8a5314a437992648a530f8c206833d0e1e536c45d884510825064932839f2c9e0d6c1ac85290e660e541c98267041e15b4a6088eb0ff61f36412881b04921f3411454c187c6194c14794e10d2e318a932c4030ca62d4a294c3e30e1e103419e975329b622ec42288410ca60e7cb27835b0e660e5407e847d0a524992329c65307c61bc4b21840d067a32a4a608c9a8ca7100c37883e3081a1c3c19e97530ca6140c2da8b56ac8f11b42b1539f96ae2d6c281939ea8af0a3ca2b56438e1e193e19e840d2c8e1dbc32797a0a8af1a5ca7044658e4e1a9430a42c98e4e11942ac42bb85760b2433953a18bd2515c90f48fd8bce110cb6e453997560f6e1ed88fd2f0e14e463d850319261d74bbf97a511fa1c3c1ed86f11912293c2f38415162e590c48a93a116b206049e745398a725dfebbf978d19255e9647e83db2f0e4b7abc6c8fd07b65e1e20c8a4e8a2722ec37885e70a2523f647e83db149e106c58b8c892f4a323434c8bfd05265e9c63d85032f1a0cf43b0870f0de2179ca6984952f0d5e9e2da97a5949e5e8c47e97a518f63224648850317fa0cf43b0870f0de24daabd2c18329615e8e39487b291fb2ff4bd18c931912179c19e870f07b6102437885b511fa31eabd1cc932eff0f6c378977f19215e86b239328af27140c44a464f9202193c8ab890eaeff1024a5c8c8c9063188c1228830aeef0a4c42a57618d564e42289c51311cd5b3e8dc9342ad67007cb6754b18b961294b599746822304440a1485590aa0f1a44ac8950c861924a58876c8af31bc42218578aeab245476588e6aea319e43ad86f10eda4dac4848907117a22ec289564b8d2e592ab63c6a10e465b1aba4c84106b15cb610096ef8cf21db2b67c06d02555a2e141918ca6d7179c9b59342ad0f119c21b564388225d52329c39f081a0cf4384876129b6194cb7754c1af2621ca9bdc28f29c133fe281850119fd032e03e80cb25c9) (q (ReplayFast.packedGroup 6 0x354c62184ab122e47ac2068bf089571a5c2554bc78e0a2f1c3818cac97db18d48954be3847e56e25e3c5eb2fca19dc42497db2fca1a5c480912f0f0e1c543818bb296cf1c0c5b3438fafb61c0cbf3838f19f634fcbda871517d90e3ebed87032fce17ac33f875d0dd61b4c5e385bb0b7e170c5458ce91a1e140ca7293431a7a242438891ed118e4dac8ea838f17c52f1ebf997db0e065f9c2f59343120244bc5e39208afe75f9cbed870326661c545d957f18cee110c24a97efa352458a881c71522055fb630d861d274e354ababc7132ead5fae34b878cafb75f6c3818a56afd31ecc8f149039206452abf3c7030e0a32b2bf2c703194d5f8e19e9372a34b469442457db8e06567c65757618c3a4beaacfc7030e0a1b343d991ab8bae46aaa89c0ff2657053cae34adb88d2544a2f5c7030bd63262549c7150c9d17ae62f959f0e061b54bed8adb0e1214e4bda8c970cf221244838901117644bcbdf92090b764cac2f58c7d2eb62d9cbb045eb9632567c56d869f0e122a4c8df89130f7e17ac4244a9395b614e42b9959f0e121bac204840f08225d4c56d87092b3e14e4bda85bb2fca23cc3df88490cf22a4c63e97e317fd5f9629c8adb0b8216ec384959f2f6a5f6c9958ba118fa5f8e4dd89b72a154cae53a86eb0da64caabf0c4a50b5d5f5e24282810c7d2b6e56d8538aee719e4424576198460e845e654e5a74e5d84a72852295b75f5c56d85bb193a5f6c381870528371ecc99d4adb95b615ccacf8c7d265f4b54a0d4adbab3e1b34bed8c9d0d421bacbb9932f120e2b6abb9cc6f0b8e5f7256dd30f26ee2b6aa79c6a329e559dea2682332ced2b6e36a97730b662b6abefc4670ac55f7636a86d307ea06341ef86710b5d5f5ebeb8bfeafb714e464a86eb2b3e15cca7a8c96afb30e8460057d787422eb2a7ac70b0cf2188ca7a54eb8cf2181ca75876cab3f1c1464d4cf7ab3e33da6a7c6230c3a353abead163299e4f0abe9c6a709d95f46241846eaf9f0c4416b57cd907a09bc1388730a58f1a1436086b7258e4aeab61c0a32d855f2e0798330af9302740cc55d9891e5762be3c69722c95f1625294e2af871c743d491aaaf83175c8d657bf8b825ef63899208ae8b125c24c9744af77060c9fa57b98cf21774481876caf6f121ca5157b58b7e4ccabd9c3350dfe2392bd8c7152f5f16fc8a957ad8f1a4b5448957ab82d6021c241848d09dd5ea63df8772af4f1c743d3523f84c248faa35c7f7104251aabd2c0eb065d5e8e256847eaf43050409d872129315e4e3a285410dd15e0e8608fab0a3242babbcc3f92df9048e0a980ff02455d462a484eeae9303bc19853bb83024c4290fd1c308864eea1dbc3b7243d5c0e1228ca4a6071d7c46f850526054b76a5b8c0925ba060452d52ddae0632c4a5b8c090e1e16dc6348c930de215cc96f85b5190e140c3af93cf16ca0cd496e57458f7620140ba56fd853e0604b7e5741a2820fac1129749120d5c369d7970d25dd5c0e376970318ae4b2448488bd195631a4b6b8c9cae5f32949d38c78ae071bb4b978ceb2e055cbe3b6867919555c0e37694b718121c3c4848907117a231c45d97550e622d941cc83f52e06197c9758c9d2cde08840d38376ae0752dc604975516ca0fd424d876913ba2764b81829f0d56488cb078672ae0752dc60487691646487c652918505465d7c63c917318d14d3e14f934eadb359bc93a9342ad0b1254468565795b208945b2564f87ce2d92b23c6e52ef156ee23d9702aa031d9cb6c54fd8b7e53f29e1c6fb27854e463b19390a3871bec8e14cc98cf233229d1c683274548861fd9220842f085cadd44f5873213d28ecc76923b14d1e3799346a9df01f427e54b7874211946344d37829e1f2a435c40b14490f6e391972e874321ac2808503074231aca778d37296e1bc438783db0ae616cc62392c9120e242c45d87c1245231cc31185dd2e8a31c2a77cd370ed65e8a95cc21904b934de1d0886b0a02140c63b85b518d521ae69b931d0ed60e84394858910d61ecc765486b8de234dc3878761067a4dac473890710d539ae3508723289a185269bd31d0de21c3c19e876129de0f6c69b8ca91cd6326a69bd4b70b6e16d469b85e70bd2313463e8c950b7a237c35087232f0534de387833d257216f469b54efa63a0e84378870f067a1d846398e6b18dd4c762b98538896f4c7425b54e98a06140468354b787421bc4232870f067a1d8463c8cab0a0215a47358c9c888f111c9a1542580ee010401f807507760dda1d0c3a1284a0efcba087290b6a1eca880c61f220252dc9144b678d462d9a223c61f088d4d4603f9350a9c703548ad47f18d2a188c3f85425a84a11946588cab0e1e0cf4ba88c9ca84b16d41d0541b915e17729cfd22b250d4bee34a86ac888f4bec91443a18742111c3948c811aa20e84223939f18f94ffea4c813aa73f0f6c2b9870f0af216dc62452b98ec21bc464085731cd631f269bc70f0de215cc19e9683115e23cc69b4447888e1dac3948d518f664b0a435c76d0bd719e464b444787b61c3c37885030e520cf43b085eb195229643d985d52e2a4cec5908447194517ae387833d0ec216dc2f54643961e0c4c56245eb8bd6179c2f486430c92325c64a93a70c361fc6a7792288bd715cc28186f12d0623cc914861b0bd6325c31193a7192917ae37888fd0c4a) (ReplayFast.packedGroup 6 0x300a5f8cc030b76564c25286d917e1338e0cb96b50db61b9c671499b9336267c043535b89ba1354339534d80aa57e299cc6fb11f91996bb38665270d243e0af9578856b244c42b89151082245c41688bd0d060a3c19b83e50dfa08949d1890f056a0d646aa835d0bfe11ec138919a8b07226c2c1451d8462147295fc49b2e014846240846ea3db06cc1bf45af8ece5c1c2d751b78a064ce2307c5ef0e4e11b435185230dd21864a4c860e9a7f129c06884f69a7b179cbbd49118b36234235cc6c50d721afc3638910897303c4a3e44b389721914259463b8bde18ea608d1ed12012f0648488bd27451e263c48bc10d7a505a5e0d1bf0d6e1e225b3c40d2a052ca6201837895ff19e43b74a3f871e513412a827906f128e6140823685470d1c15183e0946b09e49fc4a29871e0dfc1bd827f26b5235638994fa912b14142e1871322711ee634791848f47025c018476d871e010401f837c8e0b13eca974703871e01dc020803f00ea5a022f5ca3f074228d228ed1890c325f5c30a4447afb22eba21dc6990cf21db44848835062623549b791cc871f1bac2f5838f0e0628a438685010ad2111c3af87050cfe4d0c9b58909120e22f44458893117617e428e851f0e661cbc21d810102a2187c3d185bd0a711e8e29b921108b20e14a3c812e8e0b1e8c69e44478f720e3c51487030ad21e8c2f58705088e16cc44a8d3f1aa628e244ac38f14521c0c2b485010bd61c143758895269a4b3430f8ca2912b15a4386867f1aa61db448388bb0e5e187c62744478b662bfc1c78a29074222542e58703071e1c3451485eb0e0a14e4bee8c01088e44046084aff871e28a43818569112a17ac38286d30b6634fc6a985cb094a16bc0c68d0e8f731e8c526453b8e1a1ccc39783850a75016e3f587b900b6047a3d1d59f11291c0e5148895071e17ac38187050d9a46dc29c92bf088e535c1d08aff0f46506c6004affa36e225457f8bc105c653942f5838f14524afc29c94d70742111c5b38c0095ff29341c78a290a724afc44a87030e0a1b3457f85bb1651535e51885eb071e28a495f91b7112a1c0c3828539088e2ebca0dc5d528352d9e5b391b68f4717543d152bfa36e225438187050d9a34f42ea92bf0f4710643d152bf94520e3c3828d0ea3c7189430f8c9ea36f292c44a9723145229041c74d51a36e2ec2520ca4117f12f066a88bc1145222541c786cd257e2cbc5e891e30742309295fd2c3112946de1d08c0294830e845d34a3794820e8451b4d518e061c143d94bc1945222541c787030e0a1b345e08b212fd2343e60383a117692f065e0838f0bd6189451488950e061c14366853919d2241c45d92290e1e5b5c5d44bc18e0a1c0c3d98bc099f7001c1134bc1871e28a429c8a29071e225436686a729ae2bfa315c04b247d17e6220862b0bf12bfe96a88af257d28a61c78a490e061b4c514870b0e1a33ea514cd0f0bd60e3c62e8a292686242c3e08aff0b7a5e1a57fcd0f0bd60e3c9a18907117624244638a49112a1bac3698d510c3e1cbc2b28aff2cb23164b8a8b1095ff2f04b8a85d515fe5c7c22a968c9aa3292438186d319f7316467d8c6099c75a6c3d34a299452225438187050d9a5b5c6714a2998ba28a4687838f0bd6189433f88950e061c1437586cd29ee5cd46a88a629453317437585eb071e343c312867f0e061b4c9a18909120e232c45d91b714521ab2594c6a72ed528a634a869916522c9c67d8a28adaf1eccba343cb87d20f2c915d22b252d2fb699d8beca36f1c348db56cf87d22b62b46c69d0c09111e385844691f3470c45e88f90ae648a436092cca7fb19fc9fe9342ac2b070426953d9a7b2470a44ac38f112a53ce96e8bb6a6e30e845d14d3f988a34fc1c78ba307422fd29a6c70518a934fe3828c55112a315c2f58c45269a4dc4a3b85bb268624048fe8d3f2715539636986cd0ba253ca9a6d34d26e31064523453b8a76186c22a83daa69b5d2c6244d3f82de4dc244acd3f0da65eec44a5335881e4cd269fc8951a7e16ec1c78a3108ca5f7451d4895912a58545264895ac2a0e3c44a84651751354e221930f264a4d3244acd531a7e0e3ca728bfb2d82225458a9615871e354c69f94e58b7e14e29fad6d727b349d498748959aa634fc1c785eb0e0a14e42df93d919d222529ecc901225e47c45d4533588222e728f6d12f23e1354e6878d53162217acb6791f11749354e1c78d5308ca2e926a9cbf72d82292269fcd53071e34fc2f59343120244bcbcf8c62a2575b3cbcf4d558572038c15a42b78bc2039407082b69aa70e3c69f87090dd614e498e97529a8747f499a4d3f8e0a0e3c63385eb263a346c6544d3d8e0a2962699c46709d9348618d83190f8d346e384979f27de536a687c70518cd33ee2e994e499d319fc4244c438ace4f62327c3e90c9d2fc60c685ae978f4d0c4848885088658525b3c5c52fb92a8628184430a412a7624a868108865fba545c81910a112ae36986cd2d1a15621c7c70318ca0e3c3818c830b662f1cbed8703151617042558d1b114a2a72255c4ab0bd619fc5458849121222f4bed8bc70b8216ec2f587030da612942d7818314f2297c5b391c31533187454c4a8b978e16ec38186d3094a16bc0c18a8a89572f1c38187051a8617ac38187051aaa19dc1c78d332fb61b4c2e08aa11a424fd45b397ed032e))))) (q (q (q (ReplayFast.packedGroup 6 0x5f9c0dd920d2ed60c7c21081e50611374e330866b0bde45ac1849407060d2156147885495cb38dc59148fd803e100c47e4aa3ac665a5a47ec01f07fa007c3bd822d0f561b5c5b28c09193a32bc56c978f0c3649f218fc5ef0be609ec12c401f9c6e57e400f831f1d010e765b296d719390c7e3d58e6911fa1b94368839d1ba60c7c3b6837b25fa041c0e781e523a238246ca808902aa258e06e895bacde031218fc31f16c90e7618f87ab1cd21b942f785f30da201241c6814b1c76096412e830322d245ac12f827b1b2a39441bc8e8d01be258c5c88ae50c4220f218fc7ab1cd223f42f785f307360e7471d825904ba0c0c8b4916b04f636547288e23142a3a3418f8ded12b635c4157808b10710c7e04794ff063d0e763d58e69073e0e741a685f3071a374c55197f30102056c11c957c95470d343d58e690dae17bc2f985f10da2041cabe952904723a3404286031d0a11bcba981390eaa2a8abf9c13b03b6073c0f28ded1c12365406e8ccd2cdf49644b3c80703f523f60288053304d007e3d588fd2cde007c036928512ce04ac50a566f91fa584411689d916ca2b641f2971f18115846b088cb091fb57e438c87ab0cd61b9432d85f30da20de41bd822113ba327447e861b147208b4658867f2fe659bc16e8875062232ac46d97038d2a1aba47eccaf193a1eac37286d10eda1b5c3a887550aca5c7c6048c690ec20cf437d87af0b6e16d462b8c870a0623f2b2bcdcd1bc2180c6ec52478c3a5b6271ed2471c0538de2f785f305c6097471b841f301238f271bc2e30cd61b94c148e3707be535c2f785f304ba3274b818e1d07ea4bbcb2b58298bde17cc171825d13ba2764b818193084a38f271bc2e30bde60242f785f305c6097471b94e50dca5c32c13cdd3071a38eaae0c083010a0eeaa72d5c119551eaea7287ab0be216dc22851ed8dca1b4420191ecb0436084755581fb03e383ac12ceb908fa3ad2c11c5f12851608675c86031c85607e70186031c2d5af6b5e8ed4b03b11ec23e8ea2b037389c95b8e3e86d705941b5581982da1d2c1dd58178bde17cca9058159d3e17d47144dab9c5a14646d557f59aea35ec28c8d60ad7b392c3018eb28f5717cc3d5827f046e08b4a72d6bd15e72b743d78ed495bb53fc65547ab995653fcc0a94e52d7a38c47538e8d0f5608b42db87b10e963b24c0b81bd1afe0acc56e8af28f576054b5e8e8d1d4e38c4a72866b0cb61eac3a58ec9302e06f4bfa58179d1a1b94368837f27ce370428c8b76b02b5394c09c77b0f5d60461419690aa47548c6d4580f9daa3aa42fa8e32b01b110c62b580baa76385aa72d6bd1daa3aa4a728e328327063c0c991d0995f53cc6575809ae062c8ab80d7011cb9601e6e195551bf937aeaaa8deaae3f19ac372971eae075c0c5db57ff8bde5ffac02c1d322d9600e604840b176d5ffe24792f2ad7b5ffc3a496bcb00317bc97957ff8bde45c61439170af1f4e8cbc794c291f31bec47c57fd850e4e1abfdc2850c75506e2f9941aaff31dec71157f79c0a0ab470457f59afe0b7c1598ad8afe7277401f866b0dca17cc2f8895b07be30241f48ad9024e02dc0185525aa4a370abf7cd671c0a0abc70057ed846e0da416e57e99bce37ac1578d64afcf1b8c33586e50cb617cc2f882db037602dc0d493f2afcb4e8c43a890722815f7605b82deac232d944ec86610cd21b9432d964f07d63024b088ad8a4d749ac65857db87c2101abecce231ca20abc6b8577b84d609bc70f576b9c4a39b41aa8db4aecb38e43018e72aec7387c2fa8e52aea717bc2f8854b08dd5d1e70e85f51c7d5c8eb0783e0a7034e04203571fac1e0f7aa9dd53b1c012b962f78ae4940b0a045028491291d549e0f39526ae0f0d547164ae5972218745cb4add95ca110c56e57019b5e146472956d7844a2b62b5ec5ef25e6123c75e56b59c66398c1578d80ad37073c105568d9c6639f41aa8dc2ad0306fc1bc56598dae1b8c37286dd0da2073c0e492b0ac6717bca21c07f288557e62f78ca4ab9f0ea454593eca9ff17bca7f8c9cab832c8c1898ad8ab3f16f4643552f8b7a34b2a7fc61d194953962fa8c9ca9af17cc162941b84fa08da675ced519d632baa0bc753092249ba433c10f10cd4a061469280a70f123c31d5383871e5d8c9c1536f81c248f60a781faa20303ccb5e4d57891a48f26a0d0151e260abc8154d1d8a72323a686cb1506262b2a681c6592c652fc638485bf0de24c746a194fe97c34c74399436b86d60eca5e8c6592b9d2dce37694f4965f1a9c24d84f695131a8439196f4865b474c1964a09890612342764a05808257024fcc9f90b82170c69249f99a1a16fc68149f797e24dbc5448b2f16e627dc68e85c11a8127de1fe818d0b7628142e089f713f20a92502ca0514120a925b9c5b51aad2cd63859100965f12948f98a5495134dbcbb28a8895c7014402a856295132fc45718cab14ee17045444ae397e232ac9b781970b762b8ca86950b165e450c4fb4b2f8b76065ca86950b0b822812571d36f082a065c2dd8b2f12261efc59a8a0514122b8a59ac5bb0b822cd2571c2a507c62b8a59ac19722862b8c4fb89f907c60a92597cb350b822dcc8f89143165d2dce8a18bd0966b2cd48f88be095c7065c3b8877316e61bdc343966115c54dbe5f88c41186a170461288a514892fc65f88a550832) (ReplayFast.packedGroup 6 0xdc47a8a8b0f8a053cb4d8e0c951717bc238961125e63a9a47ac15f00fa0eec71f800d1d26057c01b866111ea3a9cb08881d029e054c7068ea3039e1d2c0a084250a8e481a47ac7491d5100660068e9302be38fc17180191ca60b9c6cb81e50276009406b83a981da3a8200cc2e3001a3a4c3ef801907521e6c75443a9850638fc01b86d70cc217bc3cf88f52c5660641978ea71d4603640a9881c80330b8c21283a903ca076c7068d971be2559c9fd400d9c7e00341718ae505ca365c72980eb28d100367508ea91c7e006472982630cc210240af804b006e1b5c2f7916f1d4e584400687a715161f1406c80e501be38346cb8af3839a082a545c14f02a63834751874b30320ed43d6827f23d9003640f87df09b6138474f8d97290a037c0068af28033102471f804b006e1b5c330866b0bde0a0c00c801f0f421e9c47a962b1d4e60641338ea302a61f1406c832f1d42138418740199d520a0c204815f1c7e012c40f80370bde23d4b158ea7076660641338ea302a61f1406c8ea130220cbc00c93411d3e180c126840d1801006633584810032594409d424b84ce092c753484b8a4a17bc2f8852d0a6a3a8cbe88e9e903b012c13387c4849717bc75487490c69091e0798247071a0e1c6eb957d1d25091e123824b280e3a9c3968ea302d648ec90583a91bae4f5c0d98db68753073c0e68e9315ca365a125d23f27e63a9c713820f04ca0e6436b85ef0be21b44545808517d21d5491d83a910961fcc40e824b0c063a7c23797530a4a04d46eb4be98bde2fac0dd8be8951748fc713820f01e6091c1718265064e0aa491d83a91516089a9f9c0f3048e0b8c142832ea6d306e43bf523f848e0b8c13e80f3065d091eafc8ea7048e17bc5d68baf0c3a2ec2123d23f048e00fc132804b0cd219ac2f9838d070e375c7498051020e4bf48e893f303ca076c0538e0d1b2e37c447681552ace3334abb9368abf317bc1428639091e3a8291fc2650bde11c4b158dd7071a49bcb158dd700ca018c753957508ee3a7c26f8d97018f031ca3587e0848f0e642f794ff048e0e346eb961f247d559e06e80e11b2e35d40f282f9012a036406b523fabf238341cc94ff048e0e1c7498db71c4e0d5437286d106fa0544ab38265009617bc57c8b5b16ba0be46cb80dd0c1248fc42882a9075a2a8c30f8ea6ac5717bcb0fc4712c2249bc753561188e2607423b97531d3d57e61cc94ff048e0e1c749838d1bae03ccabec15d2d3553fe37286d129ae0decac242479b6e05441328e27041e0d54123881d10960e9aa0bc1b31c1948ee1a695851c4e0d5491d54078e523a6a9f9c38d070e375c749815d039e04ea91dc3511b6e06c474151a7836a3a0a8b4c1d324153a6e2f786349c7b053c08f4e37a5663a7a6e9c2b327d933ae187883d06152f060bf91d095cb17bc2f982e305d62b92579c5ef0be60314ad882e315cb097471f48fd98fa089456547ab82aa1886072961f06390c86567861d0c420c823b6c0dd01ca36421cec66b0cb65f720ddc61f0c3a329a00fc01f14b5064e330866b0f55007e0c9876d003e1024330866b16460e740dd87ab809e014c187439d8cc219ac2f7916b2b0a0c1a0ddc1bb0eda58445db801f0cd6196c2f785f30f560e1c47e8e231c7656441ce48fd8eda23f460481bb0cd6196c203923b037632c464e867f0eda2bcc5b247ab837632c464e867f0eda58445b288fd1812064c00f840916461eac734840715ca2bce1888cab2c16472c5794ae58cc219ac32d85ef0be617c418382db04b20c7c05e80851cf6113450148fd803e102433586e5234d064e5db801f081219ac372840b14b630244ee89d903251db65db801f08121eac33586e50eda23f42058a5b181227740c9c19307c123f659181bb003e1024330866b0bde23f48b583070f5e2b9247ec7ab0dca1b44b40837c83772edc00f84090f561b5c330866b0da208b40dd88fd1812102c6578b230ea20c7c551830691fb17cc116801f081206ec74d823b0da22edc3d586d7195e0e743a8861b11f92ca61c88dd0837706ec59483fd18112ca600f84090cd61b941ec8c08837706ec00f8bb7081608b420487ab0cc219ac37286d116465a6459448fd9c4238c41c3831f1c3906ee11685f304762b645b2839d07ca5fe200fcbb7037623f400f8c9d196219fc18883e3252e24244658cab15e717bc65294ff2e052b963d585ef12ca18d467549658dae17bc36894170ea120f62f785f304ee09621b9ce3d1c0d06ee57288fd0cc219ac0dd8309063e2bca0ddc01f15ca20f437287ab037625945b28bc106e6374c210866b0cc24a9c2f985f1019e049c018437386e620f60dd801f07ea2d921b9c61b0dca1eac0dd896515ca007c71b86d70da22d941b98bc1193a32bc9f98755107a45a29f9c61b0f561b5c3688c9d195e5d8cb298754a2d3594c0d8953a92cb1db44b24bc18f561b94368837306f92b76b1587d4907b0394138861b0f561b5c2f786d116ca329464e8caf13ae276c4ec94ff06e618843aa883d2ca6055450143738cd6198495386e30dca17bc2f985f122d60dcc18483070842033c0f281df27e506ee47e8cb115ba007c1f181bb07f2327456c8bc1252d3a0601f85f30be2027408480309ba719843358307063e3a620ddc34d0cd6198457292a711fa007c3d5865b080e2b744ec8dd305b6)) (q (ReplayFast.packedGroup 6 0x41c6eb884b2a7108ae2be931d0b0100360068ea0835317cc2f8803d0f45040613b82f523c100360068e7102a2046c37285ef0da204046f880ff03520d341be811f29fe1f9c72992590456365c8b596251c7d08ae07681011be203fc0068e7102a206a41a6811f0fde214c08d86e50da20df411585ef291645ac71f8d35071a3a4c6eb82472afa3832123c1011be203fc0068e7103520d3408d86e50da20df40a8811f0fd22024a7f8320835304046f880ff001a39c40a881a9023e1fa440482471c1a0c7c190ce5301ca07ea18fc00d023653fc0808df101fe39c40a881a9023e1fbc42987ed103208ac2f783ad280e20f4753981b0c4a552a123c00d1ce2054418f8247107a38fa18fc3211c4e04046f880ff001a39c40a881a9023e1fb43eb8e53063e35d4157831c863f394c1908e27020237c407f800d1ce205440d4811f0fde214c3f68819045615dc18f82ad234d0c7e2f78ab3156a4fb41d48e3f063e3a9a2bbc3210cd6196c0da82d88753003473881510c3e0eb2190c0f5020237c407f800d1ce205440d4811f0fde214c08d85f329fe08e48cb8e53010238fc8bf838d070e375cb4d8e92863b023407180ac835304046f8800d1ce208ac0a8811b006e1b5c37186e50dba17cc368835506a6389c741804129fe54a4942823b232e0b447298ea7055238fc6ba80e30096561c3ea87c928b6584474f84df2561040608081a11c1904060068e7102a2046c08080e501c203747298d751b2e53fc01e81a9009e13844338a151d4a375c42588c8820300347388151020207ea115c5ef04be09cc753848f0c71040e1548328820300347388d590bca202c406883b044e389c081834d0201040e0068e71023653fc729826f02a200dc2f995290476465c75382a91c7e516c18e8e9f05ce137c6cb4101801a39c408d85e51ab2089c71394ff1ca609bc405884f10121fa40a88037023e04941d683a7000a03f408181010e1e1bc43e48dd711ca15dcb0888f30e5d089e405884f101220543f48151006e09ac1aa9627023e0eb41d380050022040c080870f0de21f24113822b0f9e1a0c45b85f8801b0034754419d8d025332006c00d033a38340a783a91d4200dc2f7916f1d4e394c13880e51c7a19ac32d85ef035606b46ba82dd103e0c845684e37811602b25f4c2db080d06760d083a8801b0ea400687e90be62fa46ba803d012e23b40d48e271d060d5c0ce8e0d029e047c07d80fd23a201446eb4be99d420034928923b1c6e365c0458be9015938de71b83a9001a1fa4027809d23da38340a7811f01f603f48e88dd700ea076409d523b8752038406d8e0d1b2e47b60b481c72415440617c95aa9c6f0d344f58e2706ae3a0c0d683a897d30aa4c0843a99c6e2fa4706800d24a237c41d48d7523da394c0b480ff1d421fa43308669023e017c0a981472b0e3a8c6eb95b505521234ba984f72202035490551ed81c6207cac34e3797d238341a689eb1c4e0d5c0dc8e8297d337c41d48d751d42003492895890552207cc088e52875337c407f8e3d1d4200343f491ed1c1a053c08f834d13d6389c1d48e3704da5ffc75343a99d42018c1d488f51d4e584423b8be91d3e1fe43f184df27f6365a1d4c0f1007a3a8cc0e83a908ea3a9c0af8e9f050e45ea71ec04b1c7947b68f68e532476469c07f800d0fd2047c1a6835713d6389a91dc1691d4203c401e800d102a054c0a38ea31bae12348c192451c7e09fc71381b51d060ab4acc51ed9d4200f407f800d0fd20a0c8f6811f02a6051c7518dd7091a49128f6c5f311da389c1ab91a69c6f37c407f800d0fd238340a7811f069a27ac71383571d0638dc41b8e529c6f38340a78df1006e03943e487e11c6e365c66682e71c7b605c71f4e37806e38340a780e50f92202c01e8ea102361b8c37285f30be2013c04a80310232057c2708ea503fa176c7548ea3091a1d2c2c9481f8be60aa415794131c4d092e07f8e3c80330d5c08f400db02e3a8400c82e31c7e00346eb8147049600dc02587f517d21f1406c80fd103e282c6ba80e328d2394a40fc7f5091a120471b8ea280333a8400c8d750fea00345f48dd71c7e207c43c8a0b091a12042478ea31d3e3a9c29894850c06004c22d4e37aada3a7a5f4cdd70bde17c42388ea1075223d475384771d3e11bc545c52511d523d6143874d270d0ea623886d70dca1b742f786d111ea3a8a00cce3f001a375c0a3824b009600dc36b86e50dba17bc36883a90032020c0b681691d46383407087c51d4223d623a95331c6d0ea63ef80d91d4203b4a118d96803300346eb814701fa006472983a91b2e1fd4098884b1d4a138475043a981c61f7ca1140198fbe00649f58d96803300346eb80fd028e1fd41d48e93003204c40f5884b1d490ea671f800d1bae1fd41c8926880330a0c17c83b327ca1074ad59660801b057c0068e930752394c47a8a8b1aea00646cb81e505f2035c012813a95170ea4729828302be046c37285f311da20dc8ba40198fbe00649f548f581ee3a821d4c6610cd60c4447a83090752057c0068e930cd6198418888f5061207945f48e3f04c6012c01b91ed1c1a053c54587c4a3db057c0068e930cd6198418888f5061207941054be981b203941058e0c91eb003474988f501b2038c07280df1aea38346cb8095039e035a47ace3f04c60034749815f0096) (q (ReplayFast.packedGroup 6 0x3ec3b681010be623b402c805f00c6002c21c84290f6e36b4ba38b050fce21dca018456960b04042f988ed1c3a013c01e809523a203ec08f955106ae38e441b8e3a8f6f002c21485ef0c0656b460088790f6e3894207840d16091ede005803b0bde083c2fa87b702e634a261cc6e50da21b5c37185af0eda040402c800b007619ac2f78e471c5e37e46ef8eaf1d9e083c21485f50c0656b45488d2910f207943db83e102e630e2706c48f1c193a9e04a804f007a474437186e5025a3a4a660ccc102613a96214845699831fe443d84568edb039437186e50eda3a9472c804f012a00f48e88cc1025a06ac749c1bd023133066e784e103521b9436886d70dc616bc2659409045a16e2006c25f04e209cc1368cc11c9d002e006965300153a0607094392782577a713c0ff249d376623b86089a335ba4092400b801a37640058e2704ce0034c118e43302e3462660c66b0cb617cc70f97ed13d50306075910080170034c118eb5001a608c06085f1001655acab8400b8182330468c800d304660947498e3d02ae17c474080370f8a01a492887e91102114400698231d26030475584ad099e35e4057800b001e52742b384569d03030468c800d304660947498e3d02ae0e642f8956b08a23a9c7408d79095a3aa6b0287c49983003466084ad0be21142660c00d30463a4c06085ef1d52039443095711cb2133c080982119813aa60069823304a34647498e3d0182055c1cc8ea9234e3a048a487c524a2577cc118ea6a34f00342f8956a9d530034c1198251a323a4c71e80c102ae00dc3e4880b1d51452600698231af13aa610280c09d0300dc01c80351d52358271ed8171d41389e00698231d711f2e07f87ca9a3300347138d19304617c422884cf1af1389e335865b0bde17cc12f8e2704e209cc13682671c9e388471c823729ae5642713c25f0bde17cc73d826504b2392268ccd1901823a040069823304a389c06080e1006a00348988e3d1d61389e00698231c4e346406080e1006a3a04c1291311ce638f6026925e9c4f346406080e1006a1b5c36887551d0200342f88e271c7a36f42289131095a3ab4a2d87d522913a9e6dd81a71be9389e68c80c10dae1b443aa8e81001a608cc1291311c4e38f63968c8e9c4f389c7564d1981823a040069823304a3ae47538dbb1a3239e471391311d59389e13980c101c200d4006804d28b61f5401a87c50fd217cc2f8947f08a2021425680af22be002c154811f046e5c1a68cc0c1001a608c75c8ea71b76038401a86d70da21d54740982500861b8c2f78e750e5a09cc71e8e931d560134a2d87c50faa1fa48d385671c4e51fc6cd8071010a219ca96855f304234628d3c6610cd2514c6ed805110ce13c2749d131001938f6060800d304603846fa8e3d011a00d42f8945b0faa3a4c0574ea78182038401a8e81001a608c2f88451226212b40d38df5011a02bc3ea8ea728b63aaa8bfc5ef0c7145be138826904de38c4a9a8e7aa29302bcaff808d1b3a15f46fb4ea99ad254d46b74ea784e609b473a95351c551e8e02887a29d4b03940708d6c9d47055c0a48ddc9d4301340258e409d3f347462e4e8182ae39b60aa8e7896df323c29c8b6e9be3198433480d703d613b250bcec9142e3ac2594ce39165239b25cac77b0f6503066f8800d018206840db81b328fe020c7404b938bde569c5ca81bb0c4a2e4a740c0e9009e010c33585f30be23a0410592a100610306060800d3046366a6f8cdf100193a4e25684509d071b8c37281cd038e0462740c04f0dc61b941058bc1039a04625cac5ef172a569a738c40d003d394e1ff82369c7f051c4644bc182fa082a060c0c1001a608c71f417d82fa2f0271fc00d1c7b44c475540c1801a608c33484550cc203042784e278be2114425684cf2bfe35e2706c5ef24dd37c6c118e109bb317c4ad945218a0214826ebd14911d536de37a93fc8487090c6db852b0a5a37626dbcead0a6a3772572c15d276506a6028810f03510c7e3a38634848f509c056419389065d4a006c00d1b6e00fc123819315ca35d418f815b020e069c0de92ab03ce04ea6cbc0e12bb535d636b86e300a201542af4ae58326091c2a3831e903f207c6474193801a36dc0c99673063f375c0068db7034e06cc18f8df08327091c0068db7007e19a4335819300a2056c083957903ce47440de80a68327375c0c98d751be1064e123800d1b6e00fc084857d02fe078c8e88d971d26014c0c98e3f15ca24ee1c8893a9aeb00346db81b3063f0c7c7064d59809e4de24b3c7f312cd0c7e0a4800d1b6e06fc0de8e831aea038418f958915674944ae2484b891a162a41dc48d2b05207e2f78d3a8f47041c8e843a9820e549a190c1e70abd091e0068db7048e06f46ba42479d423a940068db7064212340b385930e5206cc70680e11d521d1c3a58ea71ce209cc0aa81fb100e202c3f9884f048e0eb41a6812a86430c84752800d1b6e3a8c2ed9416864300346db83a91d46069c0df81b3037a37c47418e0d1aea055c190457d809e3a022bbc5ef0be248421d4cea1001a36dc36b86e3091a059c2c58ae3282e00346db81bd1aea059c246858b0a4a069c6f88593007e1b9436880e12bb6375c083919f255606fc6ab8e83075e39c41bc815504fa55141588e528643551418fc2a905660ac4713941b1ca5091e0068db701f6) (ReplayFast.packedGroup 6 0x13841e2c5630b150c9e00585ef1b0e367c6c78d93071a25e45f389770bea493413e8d8c849b05ac10582830cc219a4335832f0a52538a0d4c5f51b19040e00a80e301b600046c58e0509c2137c0008e0d0202607c70b8e0f009e372424680d9001610e436b86e30bde38542b185351a2627d4a9d923904fa53fc0b38d56802b040c6bb801528da35e4a998576802b06a40818d7700aa358c0008d6701b2002c33086690bde17cc1268525002a358447587fb0ff2206c3f183c51abe13cc06f8d6d1c1a35fc29996590392230403b80411aca35ac6b4808f2c6e032415482e3064d14ce0d081f6878b01540008d670be617c40e98e8301a203546b9803100ee47846b5839112d906a60008d670366040c6bb81a9049b15dc6bc41a9801610e40818d77035235f4a3697f51ac2358c29280fd00be50da0d4c1031aee358c0008d6700c6036436b86e30b7606a4aeb855c8353358407e800b08721b5c37286dd0bde17c436895e5256635fc24197f51af614b40d441039ac600546b080fd020614d40058229885205e2081cd791afa040c2708d5e8353336caf44103802a358c08180011ace037c6b68d6100be06e46b888c9069a0d5cac28d68820735e40008d670a4a14c46bd801982d6212a00ac0010366359a000c0630016038406e876d000255c46af8e0d020235fc6b584df1aee10a430180151ac6040c6b28105003206a422d94792a7106a626f8d770a4a14c46bd848d012b059c2c540198002038400a8d6300c655c406e8d5f0eda04046b58e0d1afe137c6bb86030032002c214804f01b21b942f786d11ac202542988d7b091a48e4a7f8d6f06fa35a41aa838d1691040e00584df1aee10a42be84e11ac235f429a8095abd623aa00ac0e100021db4ab88e0d1afe03746af81011ad6137c6bb86030032013c43380148033002c2f78041012a283a00ac00101c21db406e8d5f020235acab88e0d1afe137c6bb8603009e002c36b86e30cd61b942f78d65002a00fc0ad80191ae20f7c60083c11ae60794ac584e10ab2355c13e8a91012b17d46b44019800203843b680dd1abe04046b595711c1a35fc26f8d770c06002c2f794d71ad217d464a401581c200046b2876d01ba357c0808d6b2ae238346bf84df1aee180c06c800b0dae198433586e50bde5c84a6b8d690bea00545828d7307c2300454881e70f4e39c45f34015800203843b680dd1abe04046b58d69041e002cab88e0d1afe358407f84df1aee10a402c803b0112005444095ac80031db402f80d9001619ac37285ef0be61b4401e88ed000221840e08e2b009e02540808e8723a2390c07d81030bea3ae40d58df507be06a43d18b0500320dfc6dd8e950fde0d5c1e08853232a28b469a81e71cea5114aae41a980022184027803d012a1edc8e840199d0e00f400c41038be61db447680011c5621840808e43009e00f404a91d101f60704743805f0cd61b940818e9507b206a440988190fda08a46ed80198f4600646dd422980be0e44a4041a9841e018406c92b704520aa41f583e5017e16dc61e41038eda040c14185f311da000471588610202390c107804f007a02548e880fb00be018406c86e30dca0be458293e52b56035c6f88ddb02320aa40f5918d04523adc24188131d6a1fcc2968130820700043b688610202390c0e08e870be623b4715805f00c21b942f786d11cea0de41a88b8b256e205442683a71a6a091474a82f915f5024e3968d448003037400081030eda17cc4768d8d007a198433484f7049a56d401e80010be61db447680dd1b1a040c12681a91b32002c7068d9f0bea19ac37285ef0126605c41b8d8f1b2a0f7cad6860310f2300440a92b707ca58da049c0dd00023674005876d1c1a367c2f988ed1b1a17d437286d11b2613d4049424d81ba3664005876d1c1a367c2fa81f90dae1b8c2f785f31b0e0934038848d1b3a157c2988d130c06363c53a88c102fa07b2126c0dd1b0e002c3b68e0d1b3e17d42f7824d1b3a54cc2988d130c0620f46c7424d81ba361c00585f50eda018406c85ef107a363cad6860310fe284441292392856364a0bcc05f00c63302081c4811415024e0de8d84800306ac0004091801610e4c0a86032e8d0006753804f007a02548e880fb0eda040470685f311da016402f806300c20364005803b0dae19842f284e109be30e40818eb11bc239246fd8e311aba10a43d18b05041e37043d38e99003e1e0c3c2824d023e1f9c3f688770ffe1ed440c84570126024400092b70a66170c46885f702f20f14407424d9b8217cc4768e3106ae483441b8e8c820717cc3b688ed012a3a9c27084df01b2040c080800b0dae198433586e50bde37a46f38dc71be656b41078b050c0621fc3d383e11bde3004412801f081e5212081c5f30eda23b47068095009e00f48e880fb1d4e138426f8c390dca1b4436b86e30b5e040403080d9001610e4330866b0bde1edc58287a707c2040c00f80d705c629fcba385f5302a56b4712860310fe3004412840d049929fe53f85bf150d2c160f282f901ad1ede37186e51d25040e06a85f30eda23b47068095009e00f48e880fb1d4e138426f8c390dca1b4436b86e30b5e04040fc805f0cc219ac3d381f107c2007c3d187b71b723904714810310321fb408f955106ae39cc41b8e848207002c08196368f6f013c01e809523a2)))) (q (q (ReplayFast.packedGroup 6 0xee64e283b90a270c9c4e943b98bce0c2c37f80930eba4c3c9ec89070c3618744df93a712da268438a93da874b4a444c0435b8dea4b2202dc697138900ce185835b00b62134343809313961bb438482e300660ee448e870312d20fa4bbe8909120e22f441688bb0bf20e944bd86970c4a536c39891cd02b234821d2c5f911760a3c384875d066e089495283a50a263554be6470387720d6c426805b13961c0c4a39141121222f49d1862512f50ee604989cb08ca214c02d89cb01261c241ad85e70eba21344a6914107d60e7c19a974286b72134049805b13961bb4384875d00ea010c03b8855120e22ec43083b913ce25d44ac839f07d61ccc420839f066a53641ad85191cdd21864e5870313ce25d41d0898a90ab016c426868713961bb43b783e3284a016c42691411299213649889c5052a024c02d89cb0dda00f402086970cf2213416d958f06220f8c57f890911961abc31289b6909b0c2c02d89cb0d1e26dc9fa899280b7274c02d85b71325016e4e989b713960c2c221807700ea0eec039896d0742016c1548331109a0e7c4a688538e062602426c03d0082010c82d8f2b055e427202dc093088600f402083a100b61a5cb56893106220a5434682da80b7263402d8934906f12548b2470386821c0a412c6c12411206e2df979e8ff7179c92d47ef8d0a5ea23d1c6790ee5024e04987a313b11ede0d691428f47248c38e97348f0b159c450478387ee4a3a274c0d52c525942049c9cb01260c2c4c083a112d90f7638586232451024e049830b80f201d403b80731335016e1fd805a8127024c1fe89d9035a1ecc9e2409393b2105c9e4829f07b20f7490186db031a16ec1858d1d12da26a44a6809313950c2e185805b13a50c2e3548073003601dc03c83310c7e0c2c18384e90c2609623b6c6ed29ed0fce1f9928e8bef1a1c42a44f58116036c1239422878b1bec9664373a63a53d2196c44322750c9e202805b852a1a34ac74059885201a4440943f08ad015e13d84852881001e02b8009000e0014001805906ae016ca1e418f831e0d24988424d85ea0cba0d4d2f1285e5542099d1a127260952081c1492a8102ae38c93a081270e7c97440158d025412008c001002200540db8dc8802b00440de801103560044000805f001610e437186e50be6046400a80931b52362c07e80df1c2238144768e0d107a3804c058e03038238241ab811f285e4ada049c1b70021005601e85f30be23562008c00100be002c21c866b0cb600540718103049a54cc2bb80111caa38146e78e5d0a6206cc0dc8daf2e020b7407e948701562b7a008c24d020654cc2bb801501b6000406c800b087217bc7068093002220f41938dc91b16384c70b8e03303e383c1c885311c16344c17c953b2b56535ca9a81c28023040c00a80db0002002c00881011b16361c6ce813303663612099c51919e90046049824d1c1a040ca9985770002017c031806101b2002c0d483271c26380cc0f8e0f085214c422d813310fe0044a3043279c1a05a419392a92d4d0c9e8b682830dae19843359811065e08b429497170f5d06a6049824d1c1a040ca998577002a036c00080d90bde37246c3965722da07541218bce8127093470681032a6615dc00a80db000220f404981a90dae1b443aa832d1c0d06a641e8e0d2a6615dc19381b303510cb62f78e131c2e607c3968bea864f06cca7f4093907a1b5c70686d10eaa54cc2bb8373065a13d4049941b045a1ecc6f1838d1c95024e36b86d10eaa17bc1938ddd1bc2595c2be8092864f1b5c3688755078a0c9a27ac83d1b2645a459443c5801610e41c68e411c925d1c298872d1a290cb641e86d71c1a1b443aa81632a6653fc2bb81a909ea0c9c1e2832d1b3e3664298956889eb002c37286d11bba37846d28dcb1ba215f427a43c58da21b5c3aa8327065a0f14299ce49071a39ea1e2d5690afa090c0ea8a68865b002c6d58519263a3704aab85f51a290c9e73c838d1c8906a600586d10dae1d542f7832d1b560c9c93b81a91d910cb637286d106fa17bc5e18bc5168a024490643278016146498e955717a50936081801501c6036c00080d900161b943688e111bb6366c72c8eb50202390c1938e75071a09340b18dbb29fe0df428c8e2b06aa2d12126ceb51bb61b5c371820b03aa0932193c1011c863ad46ed86d70dc605a4c02820b1d2a07541c8824d9d6e15742968ba68207005407180db0002036433486e5020638446cd8e5902d6013c126946d09060c9c1419239231a082c0209175065a0ffc1d943278dae1b94368824d0dba17bc24192b30a4a0054081946d1d6e038c72c80db1b3604047218ddb1cea0e340008e1102d6036c6cd805f01b21b5c10581d3038e04d474a97331bea1fd400f8105011a508440085bf13e205d2126c01501b6040c6cd80011c2205ac0718e590cc219a427681d5241506a62fa8be68207005407180db01b2123408181a91b22137c0b586d70dc6082c0ea83c48353005406d80d90206093426f8e0d1b3e123402a85771b0e0c9c6c9883d1b1e0e340d4816b0dae1b8c37286dd0da22f040d992b08353002c02081a912e90c9e292816b00be0364141918d1b0a23241a683b2849b0934706883d0a66367c6cc86031b1d0936706848d107a093429983268afb002c21c85f52e8e280c1c68dca8a6705ac24686d70dc6) (q (ReplayFast.packedGroup 6 0x2c12003c2b3000d299e2e697c4945b03746664a198832338a509c5092d0d283e1c7935694070e3c9a447f1871e52ba1bcc38f06f10dfe1c7837e86f70e3c1bd470b8e161fc24ffc75b26d508063af820093f7197c98549f58d2a4a624f3c38f2ce1276637e953c93a71bcca6349cb8dde52ea052c669014927160298da6904f099c41349bf8b7e44e24dbc67708e630aa4d4c01b09220a1492649a181fa047a4cdc38f232d24c60a380fd0a6a24c4aac499394b228ec1f48a1c931f3044964498d803619acb91498b80d6007420280be9303196432e84f092fb015402885072c3525ee036806b041525e68b194cf238525debb991b92f7d25d610781a886fb0e3c1be496d8a8e4d824b4d257045525664ac931d191e159c53c495994ce298c2b68a6c929b0e3c8cf414182be04ec0a085552931251e00d95d8928b14d4aed493d88ee0fda365c5030e2a1a5c20696830d96534c48991af0f1e16641e74939806a3aa249ac15101c2089c08649318fc621ec061800f08ad248e13482e52bf5112621484730891247601a80db0f7923260b384890b26162c39d95f506e2142422748a181c23d1a31ec07f00fa18f243fc0d50d561054982486780361aac393846d0c32538c69f825323de4ab409c856290c30384aef4855806e00d4774484d8e1a15b4a6d4847871e28ba1d5c3ab286a04d23c1c8df0b7a47f445697868c7f006c36d86e715c65a1c018440183b64be21fbc039278d0fce1c7834506fd0cae98e8d1d0ace309a193c14d02610c2e15080d3014d01e61fb914e80ef006c0439239050a1d4203ac01b01ee3a5c91c87508083006c0289270807f152c1ba802d08dd00f61c4926880671bdc96c969480370c2c01e8033127a260401f801b00ea01dc1dd401b936e0c2c1f98033003601dc12a8327138a276449e896d0e3a0cf420580410732211c4df96cd0d421d243d091ab083901061938033127a00f401fc96d00f226dc01f804106ee0f8c9159286864f2604185c30b007901ce189965a807b0fcc4ec892300e6274c01985d7007a2714353894d0cf20c9c200840913961c74195893d0cf20ef44c0440180665e9c4a2897d077a263a193c94d0df21d6c01991f508325cf467187070e461c744fd89ff143225144be85050bd20cd412288e51426230c8ea403d80f200cc49e89c5064e0c441898679129a1bcc01e804112620b5c1f1876f136e241c31288bb2eaa25b21dec40b11dd0c9e4e28079129a0ef420083270e3a19e420488ef130253e4491440180f2253401989cb127a19e437c8033003601dc34c825512da0e7c3879309294e26fc30d96cc877b253401983bd0e3a271449e896d139653544db43bdabba253403c86f90eb6564ca7885bb138a26844d4896d0a0a0cd438d972c86571a9c01985d723ea24e4477896880f3274c039c4010f0600cc039807700f21c043bf868d065624f449889c5062618fa03cc783284a2534200878300ea010403b834d00f22154426906506aa0ef4865484d80f20d34200807500ee213242ac079069a10043c18075007e01dc7d9884d877a213203cc07300f21e0c20087010efe1a2c27e803300ee1a341958041127a26dc4e28931044a0c4c82a48538a86162a426c853109918fe2008783007a010428bd0a51e520acc82c44018f0610040198073007a010403b87a9284a0cbc16b807700f218fc019893d136e253449889cb138a189428b478388061e0c2008033003601dc03c825510aa18fcb6648558f060f8c20289cb136e478c42a478387fa1e0a42ac033127a26dc4a68931250227123c4c6fd27191e0e200871d0f521c04019807700f24a7c3c1841d2a0d1e0e200864f8f525f0228bc03300e6010403b82a9062608941959056880327641f9c32707e60c9c3278401138a00cc0398077065e1a7c3c0803d0082145c49883130f121e0c4c0896d083e4dec79090528f1326dc019807300ee0cbc0208079129a08942db84fd20a9145e193864f006601cc03b832f0d3e00f4020868d2d92475c16d83e313020a2ca70896c8803272c3848517122e232c019807300ee0cbc32783270d3e01044e289b70cee1894357831312621004b6491d7129a26041f187888a2f145c1934853807e01041a883531f45213601f804120c20d5c7d74789866e5062327c64f13a51cc61aa8faa880300cc039807708020cbcb64464f864e0fcc32747038f7e5bba327c07500e601dc03c899b138a1a5c37b934512d917e637b94b88a2f47c44b643a58e260e921f9c41112d90ee61f48788874b17043c34327806624f2185c38f2505024e19a87fa80b74824021d1b92ddd00ce19380330772010c1f982950616024c4b689c51302274c5b391b900b50c9e193804280b717e401e804115fe4c3c1f195111325010e01983b90616024c498896d0bf2010c4e983a50e2a193a021c931061601cc01e804300ee26dc02d85b71326145c22182b3055a0cc4791405b80660ee44b687831302024c498805b26f517e637d89b68a271a5c35743b9929a0ee44db8931044a144c4e985b70a2f0c2c0398041008601e44c9844309fa41a2289c931044a179c185809307d64a5c4848907120222f4420913b12da1bfc3ae8715066a1f3c28b835c87732534049803d0036010414a89c5136e0ee44c9868f282a0b6c1f183110a2619dc34b960d252d) (ReplayFast.packedGroup 6 0x41861499060a3671924bac51ab848a2a1a8d3c48709f9465660388b91769463624e91c4a30705a407a894687730a3c1dc4d57871e5db2436c6a5272111660278d56846b10a4436887128ba116210ac215046923e698e88f88fb716e4288968f037a10bc269448b806e55ba216c8810fb50bde10982f700a6122c8c482bb093a10b209ec10f027945fe07e9538a2f714c407e95e8a2e705ac2c55149a89a09ec74b421d8dd208743394aef8ace5efc2e0915495db086c12c4aeba56645242374ae98f022b9c57440cba5ca032c04284fc95d32ba45764ae795d616fc2e08ae695d72bbc2de8aea979f1c543888713179d30a606a81ec94e730a42de8c3294e303ac043434b94e229cc547421d843a0a9c012834aa2d3014c13d8086a2b3438cb9c90eca2a347248e045218a025b6c29046cb867a1b2a8a6c5bb259d2e4637d910296ff1bec8a696ae96f74554bf54ae98b862ba25bccb7b0b7e17045bc4b7b96fe170c5bd4b8597122e142de8b7c94fb1bec37f8b9094e729cc53e4f638df617ea76fc71b2605304615985f5159d0ad615a97be94f730447b182af1dbd29c65388a850b7a29ea538c5c10b7e29c28a7cf8327d63d1a88ec5db22394526016802f069518be04280810b1513662fa847b0c5d0c0618084d90ce544ee1a18236a2730ff4a46512b8b9a36aa880c7010f524b1284ec07b07651cbe30e93a28a4f1c3446288bb272e1814293872ea0d74f0c6964be18de22f82834c67b0d69416e82d8254a0c31a648ef505b84f209ec3a85053892a110ca6593c29f9f221c2584f2b88864b2c9e14f218ebe46ca4dec9bd0c7d3b6e80b838d1f9d3b0e04193589d6f0a04143837c99e319ec97d420783e607dc103813e8087010cbdf47fb866e1fea5c7cd4324f52dd65ba8b8f0dfe33c2755c2ad06a22aa2754c2af2b113a9e245842f089d3a9604681749d330a0c13f82d69d2f0de41a182549d2703f4aca4e71898e1132737c0db2b0d23e60a6858124da0c9a3b6c7090b7e1e1a2bccb170c4a15e43b685bb162e1ca459087b311f24b0c99d8b13163615b45b948f9964616fc2e08b15144a2c4c25291f3161252dc57e476d962e189433b872911f22c843d9876d22562c8a3b6d2c30eda2c4a47ccb170c4a15e658888f90af22c3c2d88b148af32c5c377931d0af23a4c7388b23164239bcbdc4e718c4a2c4458b931d1d2639c45914e938b7e346a738ce6f258639c48b98b129d0b1ea49614e718a0623cc8ee92bb0b6e2c3a737c5bd16262894aee841915fa0e8458445799cde2c742b98e71161e15e458c4e718e5216dc3d94e6f8e1e2bf2324c64d0c925e526e3d33515fa1034584418d831a371a72acc5106262c3a723c9c90b7e4cb23c6c9c90b7e5d723c5c5bf13921e2c3c688a9276137c64bc933124b9031e13180c693af059caf0478f83ae482a328c715139222a42df875d0a06167432686510f1e5ecc48949c98b7e24643c589190e2a16fcbf58bb093870ff42dc49bd88fe5604b9585588f8f05643e34247ab96022c1234099813202fa4dac29b016e05fc950460b8c1645aa4d6c5dd2e521ab24d3c3132d4526463af968482070e34081494b8e6a382a2fec67927ba5efa25bc9bd1392270c73789a71be227444d685fd0efa1dec2db899113325e2c25b86ff129517f638089d70efe26d434585fd1321275e3d489d70b7e487448b88851c8e3952737cdf10b6a27426f8cdf1138616cc4c88e47110a2424bb989989be3269c4e18df1133117f62fe94c91c8d39562db89909c8f00d401d84b29be31bdc6f893252ddd391613f83b2896f00d401d84950cf612dc6f84e43806a00e401d906b2c7a3cea720d2ef230e0d2461e45fd8cee17f2712c6fb29553856b6e96309c17042cb4e45fd807200ec30e85fc9c0700e401d86fd0bfd37c628196e690870d7442182b89bdf19fc94b9275007200ec37a85fe9bd32fd41f38b509bcf04140ba4a2d85d228b26f0c38d27ad0c76071826324c20c720bed59906ae20643f689a08037006c0be4d578036355a6efc01b2c1d377600d96589bb7006cb8f4dcf803659226e5c01b2699371e00d967a9b5b006cbd5446b803611aa6d5c01b2a150a9600d82a49b4f006c8ac4da580363b0a6cfc01b2f39365600d97049b27006c8ed4d91803659aa6c7c01b2a11363600d92449b17006cb094d878036585a6c2c01b2471061e00d81869abf006c74b49538036254a0c8c01b0321357600d94ac8953006c2544d5980364f426a2c01b22a134d600d937c9a43006c9564d1580364762689c01b255d1d6600d875899c7006c9584cdb80364aaa660c01b249923a600d88e8987b006c8f7449d8036127261cc01b23a123fe00d88fe9857006c8c14c27803645ea018c01b0061021e00d808698230ac41568eda97d70ac41568f1697cf11cc02c49d39e6a0abc83248f1aeaa274c4784bd38eca5dc25e2c01b091a48ba5e1c14b025d2f06390979297171d7c8db4103820a040a5a2c341270518ae01c862a93ff1be4ba049fb8dea27fa337c66f13f524f6026893c9193594c46448678ba6219a594c769269d2c16247917e95f703a4c02470589361c12550c6fb15412b7e340921e950f1bb4a7549d987ca276253fc6812d5126860a389a094eb03fcaca4a6d88e63a92185c4a7061501e61c78078807f120c01f4a6981d6))) (q (ReplayFast.packedGroup 6 0x1efc1e48773180d3ce62f886691e714d165ff8bad077a326a99ac28514e111be2f885ef0cd211bc998c6a729465f4a996ca530c3a2942986c61d175d4c2e9b9871b18e146660aa9198a61309dc57643a9ab6e0ea466d53058cb619ac16f5303857e0b3c33952ff8cb619ac16e4f8d8cba4d8a7c5c65928013316312862319890b4e7c68f8a85830b04169525b82c2496a93ac5e70bd23522377c6770dde537ca6d45798af22c6256ad27515a9426e1f58ac4a0a330f42784fa7a0a2426c1aa8fa685ab0b54afe52f18cba5bca96cc76515d64b24597959aa32719e433b8c9aa0c7300430e8bfea0bb02140388dad03a6564a1cbcc0519422ecc58f840b072d405e0a792169f5b053c0aa8fac9f6348f48c994389f433e8482e8fb106aa418a808cff71f2a408c8088975202d3e8682e835306a23e82966c7d52bfd353e7d4909f06aa41526a3cd4f2d6e351a936d02d06aa404a90ad2cd1f311f2e0a787caa193055490a505da0ba3eb41ab90c8858b0b141944ef1806e00ec01a8ef09fa308e4a27926c9f2f1e0c5624f279e4e4bc27c5cfd11f16052c7cb4d4ba5b2352c64c4af78c4a2bda12dc25f04b641ca79cc46f2fa53c5e82f8f3890273bfc78b88131e893c9e0728f26a5e33c9c0718f109dd700dc01c80351dd541f601496c49fc30f543744e1f944a0c4c50e4d6db0165fbc5674a9980160b5c6b68e511cbe304470f4a9195322a543118a909fb73f6c8668fe5071a42127edd07d1fc20e1c7ed507d87120e4483e4a998c4a2a62804cfed21ae4024081908ea5d3023c90f52e5823230e2944c5f125114b66312954e905f294450e8a2f14b220bc51252cda03a40b47fc897520254b2e10d8030a5931a9c27984ef094611ba7ecc0491fb14ab6abd8328a47f259ca9c4f8d829e3e322fac7650f2a0f44374444b88f617d4225923ea0bf09c4134826f20ae417a858c239005e084c08b495b811604344ad88090626511a856c08b006a1f2495687d5062602b2854d0a9215a11cc85850a988f611dc85452b181b213f47934f39a0ae3ce2936c5f30dd1415e8cb90729e7309ac13990569e3b09ac936481382aa3ce47828f1d2c6e04141c6948110254abe5ae861d16b549b61aa926ca55b247492c93ea9693180c5a44fd9809a012c7ec50b780a609dc043444b88961f5285ad0b52052176c85b511da23a4482225c87108954aae06d8f82a54b1a9cb9996c2a03f11a4b225019813a077c0cc4f5ba07a3d6c80c87c49fa305440a781471fa1406680c901ea533399c73186e89bc337847d44e379e8e38dc7c14a71809e29c2855c0d91dc2013c0434017802e02fa779c053010d3bbe85c847b21553b967c68eef1de23b947798273007611ecadf51818f5e1ecc38e97329fbb4604b11841c9bc3427c7ee8de120ed3c6e891847722293bee7768f291df63c6c91c8de11e3d4a5e7b9941f1e514a4613e828306ed4a3e1c783af0ea93c9e81480e11e4d4a1e61e915a9dbb3b747ae80db1e193b867708f1101b63d7a770c0e101ba3b82941cf111fa64faca2a89a09f1b05540a48f8c81cf013c0738086a42303747c1493d890e4842092c125127a1fb276ec0e101ba3b7235aca570c4a2942359c6b50c821aca940c30b1b0d48460789210a4f71a9cbe093ac9cab3954562527586262c7a938c93f062624ca937c6a52de949b60a89489075949863a387b2a4b71d9409f87952931495e8058f451d5241ba926c1e12f9148be029922ea48b2b3c312861d15ed48fe15780b49db3037c0718ed8a4772b3c1898b18a4731d2c3d9522f9b0e00c4109837ea4575e9c3d9521facde030a908c0172c0547d62f986e5046e0df2787c5f5055e2b3a77ecf0f1dfa053c8fa4dd9809a3762906cacd06262c5a68cc14f1a3147d607e95c6a3e703c427e4af390124dba074c15d01d22bca5c2cdc716452de65bc8b84a3df012401b87bd15171fcc545858aa3bf013490b4ec1a3be3b028f6c03b261947860b595e0a3bf1d943b187ae960310342078b00a3b7196c33484d2a1030e3c83fc3670dd141e616396be9eb7012c0238f5aa0370134025901aa0e741e4839827104c641fa839d07920e6099c850507984ca09cc1379078a05f420413190a2a033099c1399018a03f407c132902e87db0d4c1f644bd897a02fa224d465089147660b08dcaa39309acaf74f0b89923b0a1d3c147071200f4a1a83a697e3140c5f84a27946610445134ef78a06391a063c2e7018d3ba67858ee91dee3c3c7848147071a09941aa95ce9eab02340458f54a36f0ba41c880c6a31f1a3419849cd8f521c7438089cd236e274e3cf81d70f4127368e489d302d206843d4871d0e021d8c105940f036606dc0dc807f00fa01ac074877f0cb2196c32e865f0f3e1e84053918f0e9e4bcc380877f0d1a197c32e8659139a4f3c20e8309231254748ba86e7086e361a8c7c06b00fa45748c7853d0a8610dc6c383b2a3931ea438e91c893a706843d4871d13a6472638085b7228d274e3d487010e3a274c8db87a09e3309ac137905893a71ea4380871d0ea605ac3a892ff0ec64724105920b037206dc03e806b01ea03a43bf91730cb2196c32e865f0d1a481c053918f0a7a150c21b948f1b0e54648e845178a2e3c644e951d1a17641c486d8eab21d947263d4870103ae4b3c8dbc65926d134ce35385d11a65) (q (ReplayFast.packedGroup 6 0x7bc02780d1088e1ba4b0e86729ae7175c8b9915d0b121cd482e4d6396962d4c5a183a116c1343e1fa841c99d716a42dc4cc98dd200bc2884aeb837a476a250c4a1014d275eae481ee938b0f6cb668251060603e46e5494fa2d62bb41be494b86f644ec1bb40058cd633aa001c003017a001241ccd0f18cd111e37286e325c906a66c3837a800b00142c4409b888e3182002c003000a1d9439a915d0c5e566c24f81a92512564c3cc81671b961cf439a84ed09de1974334809b0946558c4a5810b267e00c23cbcd8b06f10a967d3835706a6413a0d4c49f22ba566c31787a90e7a1cd43a58747000600143b280b7054a17bc98d86a107b65b348b9858b2e56051494494770fb611a40d48115245e00c48588253099a56ac27941a9816e0aa43b285b92a361294181818b05aa23fc7cf8f17041a06a47d0954916b62be44a78b631b6e40ec3138317242d0a9600181ab2512000c24f915d2b361ea439e87350e9600143b285b9054a1e5c3cc84a50316282457597d28f2f1cd4ac945e3801612fe50a9548893f01c4036858a879f04fc0f7418b86f60ddc37282d48007000c0b3858922ba062c3178005097e5e9c6e5858b091a1e5a001c5890e9618bc8ae80050eca000c246959b0b160f3c19795bd292e53fca8843cf800612342c58161028a01b48ae959b09361a3c25691730b12062c002862f097e5e9c20487a90e7a1cd43a587470e520aa43b2856525fe0b5c16e9467238a0884145829b052e070c0b781152b56130c2d98199006258a411c958d08d20d341bd90730666464c92383cf10b6217446587c125f6178c24f80e51db9127e0fd88091016494442780b5075a3bf477240038b12062c002915d0c5e12fcbd3873d0e6a1d2c00188390386271419792032e625c5ca7f849e938b00142c4818b22ba18bc25f97a7000620e40e1868f23fe3e3414a84d32b56468a41cc68f0c5e45748f0816b0416134c20d832f1f19000e2c4818b000a457431784bf2f4e1ea439e87350e961d1c1548765138a070c2dc81830b5a5684b95951b2ac656ac16b82e306063f441a690731e4e3bc416980031072485c3108eee90733c9c81e8f9909163c42001c04b0092000c7eb88391df127168ae917302d6417410547db85e60cba3cbc4ef2fa6558c7c644bf8d520cbc7c5418b800a1e6c3cb915d0b1218bc3a587a9097e196c372866b0cd2594c97f8381138a0cbc1bd8167178a134c3f88c390b72062c18544bf8b121cf48ae87970f261e6c0028765097e1234acd91730b161a3c2e591e7254a059c0e144bf8b121ea439e8793000a1d9425f894b13ae042c946868f0b66134c3ed907f2d9512fe2c487a90e7a45743cb87930f3600143ac85b90d1e33240e18f2f0b721a3c3b284bf238a4a92664c68f0c5e45748f0917302d6134c98d820b0ce23e34b6581d5065e45ac18747598b52173caeb81c2823305acae64005800a17bc3ac81c102311d663a394728233001433086d702321e9c2f785f12fa219a48ae862f07fe1d64197881385f2456a08cc1bf000a08b4b2986690cb60464ada84d30b72173c4b641198c5e45743cd80052ca61b5c33086690dc619ac32d86d105521d94a9683ff0eb23f444e2832f061e046427084d2823349fc2f785f12fa254dc2c4874b22ba594cacd9575035a0044005803b0dc61b9408c8c39011206e416987c90c121f543fc80ad1ac235cc6b7803d1ac516ae8398fd90f91127e35487650d1e127cb61448984aa045a002c1ad03820012160c49b094a16e2002c6a70c5e16243d4873d0e6a1d2c3a3872922ba0aa43b28489269e1e9c92d8005091a566c8b9858b095a1a3ca4b91e7093605140b3832f058219cc14b83ff1e2e16ac40980e501c23b74664958d0141204e8ae85890e5218bc24691730b1605140b3832f0b56204c20e49b79476289451788ef14b1204e246858b02ce3bc4317915d065e05148b985890e5207bcac684df1fb2204c6649217136e3cb423b8f30936f464c0fd87ab10161a6442783ad268a189c37e89b71e7d332677d8eed1e2a0d5478f4813956602d22d5c7650b56204cac680a11db23b72409d01101c63ba22d5c41d03de563426f8fd91dd240e48af400589124d342c4873d0e6a4d3c3d3925b0e8e1224317874b0e524574154876507fe252c2d581b9000a0cbc17182f305f2332440984f51eea3d3c7b28f5712ea3daa664cee105a63bc47748f5b1eaa511a002c5890f521cd43d381b90b7216543a582d307f20ffc3a38cc90c5e1ca415492f11e2e3c9cbb4850d2a362824be9811706064d2420e8ef12b1a08340d48fa9242e01240028fcb283a3bfa7d4cfa921b211ec8684fa983f61eac404880b24a2213c92b83ad0c4e4d120d4cfa9213e41540d48ffca6933c9c7cc8f1128be3fe28c6cab3015916ae1ff862f0eca0b048c685ab26914d3e2c484890f521d9494683ff07f24d3426b94670bae28c45129193147628bc1de8a58a69b1a3c797c49b09a5204e4098f2ea693463411c802b2d1d4a362c492898f5242862e585b8a0bf0b349464f179e2e417c827826d214146366ab8fd08913162439a873d09121d94b95858b00da113c017842f005a46341ff9288a48f3004603924717fd215e04294708793215c46c9349079246bc486877319465d8464d534998025d845ff52fb93de4bec645485790ae) (ReplayFast.packedGroup 6 0x6b42dc877f2756463c4a5823d0a2e3e8455447598e3a1d043b28115252a0f5439c85a7acd21442063d02b1ec2262c7ea80c720410d46001805703c648cc04e80a5892218bc31c409d80ae06ac2eb871d00ae05bc2dd80030eca1d6424d97850f3a127c317915d035a44042d485a720fa0294368838f0e8a282404e80c101ae525c1a84a09871e457431784f1090644c408b84d30fb6465c33a868f13ad169e880816f0eca4a546ef83d723ce169c980867309e219d46e5816d129608f44ebc517158e2b5c8d28aca8eb3457450487591412457431789d70f3a175c38e805700061d942dc87010efe49f4052865d02da4a546e5930109e102963a880a502da372c27890191d7a0452504c1ad00ad275e38e80032f09262e8188fd5071a40824c0c21904a90256403880924b249449fd88611dc5015e2c480032f8252c402b85b7012905ee0fd817b10c1256e24d9630905f1d944b29497066111be23790c686a308f48e842a5854a3e941a88f9c8efb1a5434c8a2a8e6b1b4437286e319c5197e0728ed88b4f1a9c94a91e7065111be83d860321650bfe347829705b5020e1c8838d219d015e2c482ff000618bc8ae80570662020c1e5c7012755020e1e5862f22ba015c197936106620a5435495d7093e0bfc3b2808302ce162c248876505fe127c1e5915d2bae015c3178331065e1aa414a800326c2020c0b3858b08e21c743d087db2ac6566cb9585b90b2a390c824900d1fde424c8918f8324220524082881d011e20040bb4083838616e405b82cf0b4e11ba02bd15d2b360f2caeb862f05fe16ec00190a10e021dfc9d593610cb2197c39a84910e9a162c0b381c31296502411e898100ae0c2470f80828e6b000c380877f0e3a16d49d5862f22ba566c75e95d70eca49f40b68dcb130250240e1810b28f6145c5678a23143e5fc4510463386ae416230ac06f00ed0bfe17f85888b5b3f6c51842ff837e0bfa2cbc26f242d122638084031c1503be38080ef131601da17fc0030c5e4574a5882ff066210142dc42ffa2ba566c38e83cb000652c4bc28ebd0b72270c0dc877d080a07049b0848900065e2c380862f22ba566c38e927b253e0b8c3a6823d0b2e0b4c79382ff2175165e7cc8f5f24da4a0a244c76509ce3f72237c4470ce50d7e374875106be4a7a1e5c0032f810bfe7a3895b1f05095e7ac895b1e0d04260758076820741247f7900d2126040c86d40839a9e378200dc633010d000e04181671096006c04181670006122408481a502560bfc0b386a70b16162450484a504ad0bfe1c7915d0d4e172c3cd87930b16127c317931b09060cc417f924d014a13c217fc38f0d4e464430a866e84af059c35387650e6a1cf42c5849f141219a425184a70216382c6c394048107006c35380030eca095c17f816f01061234772915d0c5e162491c84fd2b4a1cd439e97a7081211bc0d6894b047a165c50a8b4b15520f2cbb78b628b2f16ccb61446f89361a9c3b2938907aa0f5c9809185256613da1e5cbf718ce2b1c1e58c5e8107006c17f82570d4e000c3b28ee522ba165c2c4926101061cd439e97a7081211bc4eb809d26020c0cb668f39022a06642d68d73105d11be9c4846f26024a724ebd51b014a13ca417c7650dd245dc79c42ff84ae006c35380030eca3b948ae8489091a13f491c87b3093e18bc2c597a702c2132417f882f083a034c2238300905f1d9490280a123ea20ba17fc489091a457427e8ee524c21ecc39e84c914161a9c12b97a70812000c39a849b0036575c3b28b2f0aee19cc4eb841d05fe364a4ebc3d3038512268ae8ee504ae006c35380030eca49843d987350e7a5e9c2048597010612244eb849b253a13b466483031b275b349598d7386661692664c2570d4e000c00d8ee524c245743d987352f4e165c04184890839275e20486a70eca16e4a8d84a52fc24cc437384332566045c1818a4914b2287451286f70875122631786a7240a11bc24d929d09da035c0148027091111be35387650b7211bca8d8691014116965248a59143a169451d46158eca377c0c2829f060e09645768cc884af006c2e58ee5012b16ec2b28a49149e29649978a4c8037006c0d380948037457477280950bae1a9c00187650b2e127c31785892302498491c80830e6a1cf40ef8419035a060c00d85b909364a7426486731296462c30a92d8812b095c04a84c1891a282a04ac00304ae175c35389d72812126c50480950bae000c12b8d730eca1a9c4eb9409093613b46c981f108321e5450480d501a2013c7728447098249841538219005e045a6c9c1611b2604fa4ebcd730bae1d940f789d709de364e08981932be5095e2eb86a71dca095c0b385978b160b0450443c9893616e212bcee51ae6175c35380030eca45742c491810e6a1cf420c841b04ae123427e95a50b16126c0b081ef1b6e03443718673054e00bc01585b30a21095e77291810836106420485890e7a1cd4001915d0c5e0cc491c9261093e35cc2eb86a70eca070c2038d930b66126c2768a090792476412b43c98eca0df473592b284af07bc068849b09da101c1a683e31e4e0ccc3738d8706ca36dc12b84690cea3ba41e48de12012483495a8d0d247616f42cb89fb174e1c646384ee99e2240a490a82af2025364e24f85b92f7612942868d9309da28241be944d022d3b963d485889b6f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16e23f2caf315063ca485990af0fca3dca579cf4d2232444c3f28f8895073bc41eb827115062bcc0a78ef51f763d443f2ca6d01161f940614af380ba1f248b387bd0fc221dc0618a6d1ef92a0e02e8fbd1e823dfc0a790ac801316141808a0b013e06fc2618ef1095a05ec2a5858700123eac79490b3215e42a40a780e1009a4a5c22c825f00b100260df84c31de2152c2c380091e9a3f2488c9113029e013423994c104be0c5418c845909ea3e2239ec8610ccb49445794009898606fc25681ad001109d6214945d08b50026778854b0012053c04e8f931b8a3bd47dd8fbd1782218421482170faa3e8c43895ba801309c42a583d701ca161c8ef83d7200e3d04884886112721f54025800900ba21c484684592b7609d48364301813e05ec2a581bf038208a678d8fc3029e00dc7939123217609c48ef911482f706b404f81bf0b0e1614292817b1faa412450582291e1a3fdc7ca88eb0fea1fe492887e310f60c0432f92b10986137c8128a6d204d0c06aef84ad2b3603b49fd8f5c84533fec78980e310aa3c4c7cd904d11d6051c13887f50ff247bc6ec925108f64114aef97a3207d05ee04f85850602282c292817b01b20384072865f09fa3c0478184df0986041479282291e4505ee0df85850602282c0bd45a5900e20243f99251286204c225bd59b01da174c0f743018512039485d417b8a4a05ec780825b1e0d05ee0bd852504b605240fd88070fe623ac7c9417b9f9a023433a817b095a566c076921f1ea50a268248525201a3fbc12dc149020a48fa04fc1b9013e1cf43a5877b0b0e16140df81c1035a604c2d29715150604e42a0854b17a60f6c8de825b051219942dc84ad1e4e1ca425b8301199240b481b8387203933267d68cc88513014420c81e501f20a240434cc983f612dc404880d24a233246ec900b2bbe3d12664d0052bbe3cf2541d8130b4a027c0e081ad037e1d2c3bd8525138a16e42568f270d723e647fc8fd31e2226de4db88ea938b175489a46b985a63c9c35c81fa936f490caef46b9900e20243f992510d7221847e588eb1f211ae67828eff0beb0414a9c45a5b0261d9439e85870e424ffcc0985d13026027c3bd87210b4a158c28385b909365f4a2d2d8130ef61cf404f81c1035a577429f8bd30bea0ccc204858707c628ec52c8a490b4a1ae433c877307fe26dc4838a2f138a294c89a8a310e322e2c5264301a0e60c0480d8cc886033eb40fd90c910164364a2d90d2813f06e42c28a0b0e7a1dec0d6809f30261d942e891430d4e57742dc84c90976130c27d867314260c041e9962900aa14fc5e98a83080e4a046874a83a92e1072532ca831549027e0d681bf0e961dec2c387210b0a604c3b285d522861a9cb9994f90b721c1426484bb0ce6353c04f804f03ca137c2b18d211dda0a5c2034a3794ae28dc5324efb81ba07f277cc6ed239937760e98ddc84bb4d7c12e47db84ee1f6a777c151239112de39484b6934f19f44d3491d808e2472738c1472925001633080049a67128c6994d15890e39c24c6c6e5131928662e78a189427128c50946c98d325b4229dc6c90a750f561ea8d1480eb123403a460f8ba6183a091c037024524e6070893886e71bc41b9446b8e4e11aa776c6e706fa348411780869d7f0c2c2234e0b810e361c75b4731a0b2382c39890a29d77161cbd046638cd219843318734844f3f0c75d90db1d7e41c4113923c9a9f1a9cb9b86638a9613da1e8c6630cda13da184c3d10612353a76cc5d5240d3a9e2e984ef0a9607ba735c7211db21d447538e6a9dd35a9489885090ac53b963a395ec9dbb56741e9841e83db07b42a381f28d9b1b34ba64ed98e421b4c735d1310ac518860fd8621100e09bc92c8f3327d63dda721d0a71fbe0e248514e0b9fbe38fc7d54de189de4a2c334866109e536de82b8f1686cb174c277428985120d941b74d9391d61fcc403923c816302c418993ea818f40ac7b080df018d095e13790c8812b095c04a81fa95e33d84a0f8f1295d33e1ca0f8f4a8bf75b4c2fd4ae795d22b9c5784cc5a482500ca978d3893af33144eb4d7388ca2f526abc3250646021a184c6ab2c524a1c10d83089a9f107c0f94cf5855a0ac4784425da89a09741a18378999f129cb034cc9a08240b47cc904708ee28ae01b919a88d30154adc84692595288e07a959a943f52943584a098cee19f45674057929608f2001c00300ae46b42c449d7999e331a4c5c7010efd20be07080ae8f43525c2034301860202823cec491050218e2217cd57085e5a923acc6792c1a2bfa32fc65f1db900ce24a80328ceb053c0a48f8e87af11ec23b9108813b053c0aa8fae80af015c0d3809c854b0a947d342159b0e0dfa04ec589013a1234505821486a303740708ee2842b000c38e809d091a162c0b683d722ba1a9c2e597c12b36126c31780570eca0d4494a882f28ce3c2c0d6910104290f5e36889210ea1085638e80030c5e015c0b785bb0eca5b0c339838f042a464c4eb43518e3a000c04e915d0d4e1e84be0959b093612342c5849f00ae107438e87a10eca0f5c6ef8f0b0ce5066667a8faa813b015c0d580570b521c7404e874100ae1d94248858b12420454317835102de16ec00197850d4e1e740d691010eb25b0c0cc86750d1e009c31b823713ad1d6624887590c711e76001809d0e82015c8ae862f0e9a) (ReplayFast.packedGroup 6 0x12ac01297970f5e0c441f1832901ae417c57486930eb2299215ec1b900121234a37849b0a96151ca718329057a0b3416995dd0f5e05840288bc50a9a185c07b8d5f061256740d681ec86131b3c76b80771a950b4e2a5854700121234a37849b10260ca416983018eca4b0c3cc905e85a7204c19483f90846538c8fb841e8513137c366807684eb19e43b989091216232c3e086b10bba1a5c547417b8d2e1a5454d40098012196c37186692ca605ec3bd87af04ea08a42e3976884eb06b40bd877b0f5e0024b2986d70dc609d42e88ae3043509d60bd8b950ef6002433487af2ece06fc2dc84ad037216145058587247217bcb29831f001600ec36b86610a4a151c0c987a705120b4c22c825f060238146b38e171b5240e47078e0701c6054413a430185fe17bc99642ff8002002c01d8dc11d62053c18042d3801205ec5ca858514161b5c2a38051037e1b74331428980a204e40f28cda845358542dc4227801611ec05787d50fd608d47398df31c5255446dc421d8dae1b44c0b875082f700240dc817b035a00442928dfd1c32096c6f1417b801205ec75e81b9091a282c005803b2ca6198433485250a8e064c0df94a3095a398c76a8e191b863acc072800d07ae053c13a421b8dae1b8c37286d10b5e086c2dc417b835a05ea10dc6d70cd21b8c36e865b0ac606fc0e0961509be1cd20bdc0090bde2484248963322d219845029445037e070473e8e4b1c6637f46e196b512e900260dc800882070d5482c409f9f86453c6eb8fee812b428c7ef8fab074e429a004c1ad001202545ca40098382002404a95ed02c2027a063cc8f0a7232ca058c6750fe63fbc09888eb020a3e4a04fc00909220254ac1809f2bd902862ea933a813f05b429280c7095a3b0c05040958382025204ecdc730062e1204ac1ad00121d1c04e8095016203e48244095813a025404f81bf00a200243a687470b0e1ca424880b103ca03e40818f2704520a0404396df289a436c87d9093070e095a081c09d016203e40048747217503e6076959a8163025404f81390a96151c2a0805100121d043a381ed0e424b0c1e883090dd102760048747095a040c5788103013e152c0df80090e9a1d1c2c384910cbe12b402880f90986027494b80b106320c5431040b19de201740fd92171012494416984731efa02c479d40f981f2021c140865f044d040e2568095013e04e40df854100121d043a687470e421ca40818ffb20563e6c8188f131c36023407f815104de038caef86e90faa1f4442787ff075a3bbc0ba834d202a0efc1b741038012025404f81e50272152c0df854100a2161c390874d0e8e1d04248817b099212ec26180ed08b2138c21b80d501a245a41408e0b0062040c15182ff043905ee3a3874d013a12b43a084911e4e3b0437490bb03f62024405925104360a240bd8ef105a601343e4847322150b4e80395df1e8105ee3a08ec102f61ba2144c26f205d086e8b4821b2dbe416a0bdc7470e9a3c9c0bd82270dc210bca27417b8e8e1d341408226813f06b404f40b1900e202492c92510161031e1698525018e40ac78980e306bd031e0638fdf1e523ffc070825a818f03940bd80c703f505ee0728f8f1f9a3c0433295de818f201c3f988eb026216940828ee6813f070404a80090e8e149404f84b70141027e04a85d3001202540e081bf0e9a1d1c2c384910a4a07c40f780a1099203b422c92c301aa45a414081031db902560d680090e82025404f8587018e16e43b197a0818f1d9cbd04095813e05ec8a185b90806101400487472586566c076874d037e0b4c0e0861b0aca025433d80c70b76293c4d685dd0d2e22bc53792db1509031e8a189c32b3603b406c806b00fa1d3416987470922149406395190e62387c31c830b04a6348429140c78e8e4b0c3a68525018e10841828e1f051105ee0048747038205ea050cf271fde412412d900c813f027c00484910b0e028435c805109f6021a35cc09f0142002424881ad037e282c256858708b21d1c3a682d30129028604f80090922282c0df81ad0e821d343a3828104f6028475d81039c9a37fc6e28e7f1c6a49e44ba40a180121d1c04f8491141606fc2db81ad099212b43a682d3012a01f403787410e42138427184df0ac61b7c373959d01423adc68987a0813f002424881030c72027c2a3933c813f00240e08f27035a06fc256874d0e8e149404f835f9f363c4c7fd89b71fa90b868c483ff232d027e256809e820700240e0807d0206151c2a584ef093613b4a4886ab25a656ca081c0090e8e0704793827b035a1d3408141138226412a144cfdf04b63ffa089cfc71e961cf4807409f8a4a1ae2004c09f0012044c24695830b2605849d382e10a4a352c14440958cbe4a5c04a8af08513431c7fa904d1f9203946c942299e4e089a089c1c105120024089809f037e06e411490488513070404f81ad037205ee7938288813f2e54004c1b9013e161c390858502f615042a3854b001241241af81bf2092282c25684c30fca40e4789904d208a40fc7b0823525991f96824845904be40e442a8f131f3641348159045207e038c11a83010faa054481880b504fe35021afd59b00fa03b41e887b70e020d7a13ac04d0f8a01a4437888104e90c060268be6801316141808a0b02f6152c04f81bf0a4a0024acd80d901da5cac3f247b78f6e)) (q (ReplayFast.packedGroup 6 0x159c5984545965615b459345438dee1bd437c8b70886f121c240843689d709e44c044e3967a2c0c5868465167513666448c5d0886312a264c5c12b3d12ee5638acf08862b1225bc7610ff512262448c590ae631d2255d44328f912262b6856718c910be56383e917ed07d61d881f488475bdc1bc442184da13621ebc29700610f269df92e6874f0374974436f96ae0fac565435f99222ff41f38b58863f002c21c8e331c965a34c0792b685df0bbc653430b975652dc5fe4309994e2ec41cf8b5e860332bc5fd8ba908ca320a17fd7511bc10bbe6a88c6285a716fc28191b2859705b490c42bd81e212f2126c00b08f611cc758423598c6325c2218c50844f16a44be421da35e246a0f6c04f00aa13ba04fc009013e32320bdc5032495027e10e83fd013d04263d49294813f093410e809f02120fe415e4109843a0fe404f87af043a07b420a85870e4216140c093110daa05ec08441ed8652027a084c10903d908761138e85049a027c11382bd00120ffc11a83e3043a318a15ed7150651089e0048c63057a16d41658227057a00242018c8116be1bfc166d10317610b2e0048c02858b10345d842bd8012318c1f1800919521bdc1138c0315262ec2113c0091955027e113809f0e420024a7c8a54844f027c7428227049b002452a42278012318c113809f0306271211ad715163a32a46018b5f0b66314434283bd1761089e04f800907c608766188c031952320437b850325861d1c5d8939b274e0cf44839373193d086e3ae8711260e48720fbccb9088634a20fac3af010d027ec09809f0f6e16d40048c63001232ac38087210012320434d8c511be2325a04fc00907c616dc04f85b314aa32a46318cab191a4e6c480912f2376064c5ec91f11665064e37b80ef8a064ea44df409f8b66002452a85b7001232a424d8c630012320400485d31956027c20480ef29c603542a581f4813f32342df809e81df300c2078b1c813f4b54489878a80ef16fc5404009813e1dec03b80091d7902c63d98ebc813f01dc00486690cb6002c21c9615013e06b4bb385b8813f1ebc75e4009801201dc077809f045a3a141af409f87c6002403b94d7013e1ecc2c380f7091a1b5c37180ef0ba22b8c6c28e0d0bde17ccaee88c124fe51bc256800b08721b740dc81ad037e070410d8663032629a417c80b101120ca423d82a903ee089c05980010faa08d470741f79ade35946b08d6912ea35aa077c3e3001201dca6b809f091a51bc2db87ae81630bfc70b409f891a51bc706800b087217bc18892c30b6e007c34b8ed5301e0c7c70685ef0da2087418080552d7a284203bc0b10ef60024058840506be1d8c39084890e02161419482e30c6e0ff40fb85250b6e03bc0bd81091d0a093404f86ab0b0a1c8408484ef1bc213cc02a846d0ce201dc210807d15da0c3a126c1ad1d4d04260278108813f151c04f417b8c6e03cc30a97ca816306b400480b1057a0b14aee87af02f6151427584e70a8603ac12682cb05e2013c16683f920be33bc74e42cd801218dc1af858505de01da165c0eb009e4efca2c8329266a0c2482f40b182f617142a181f707ae06b40bd85c5057a0b14aee87af0a8e00241b781f70a4a0ca415482cb037e16e425680b082f706b40fb82bd058a57743d7817b06160b343558009228603ac02785b9093613b42a482d306be3b04a4b42cda2860024075804f277e516419480d71b0a164c16684a71cd608a2185d14302f6002415e81f70a960c2c35583c909d90c2e075832901ae0b3401484a72d4a08a20bdc1ad03ee450c0bd92bf0f6d05ee16295dd00120af43d781f709de11b40bd831107c60ca416587b7095a2ba41858a64858b002415e81f7058a150c2e885c5074e0be41ebc95b0b710b1615e81f700120b143d7879907ae22ac17c95a887af07dc15e82c50f5e1e6494e951b0b710b1600492c3074e1aac17c951b257e16e215ec1ad00120f5c06a80eb065e0ca416582850506097c16285d303ee108c8c081b903e2152c78d81bf1dd60af2211c00907ae03541949459277e174c0fb81e522860b342c987211dd216e424d961487af06b40fb81b91d4d0e9e19483f908450dbe0b5920a86bf18dc9a892250b2502c6770835f01621f4471b431f8616351a177c6d5071e5f6a169c5870b0a01dc6ab86d5071e4e0215ed11520923eb402688a1242d0a2633c87c283ef0024246946f0b6e07da13ac2ef05f619ca0fbc1f700120b4caee83e3051216ec188856504ea2962144c009091a51bc0fb82d32bba03dc14484df049a0f8c15e43018e42161c03a424d8e4e47a430b824c8513577424d800907c60a2415ec17b06220c2c52c428988da1a8c27b41f78012123416995dd0f5e0af42e981f501aa4efc144859283eb07d40fb42d380121234a3784ad06020b4c0408637277e559416594971b06507c6d1430180121234a37849b0f5e1d943cc830106520bbc264867285a70af41698009091a4b0ca3785b301ee1f6c8f4840906220f8c2b2817b061629945528b7b15190c2e33c960d0f450b4e0dc80090ba612342c98289035a07ba144c72101ee12340278288857b0024246946f0936151c2a582bd0ec61a2c2028329255a456a15ec2bd0a820024246946f0936151cbb482d32bba1ebc0b08051178a15342a5861701ee357c2568a0b09920c242c980770dd6) (q (ReplayFast.packedGroup 6 0x42b0800b0076363ca6b981709b649fc5008b6d24bd366e3948de10015363e1ce81c30b521ca400586610cd61b942f785f319d60f844f183ff2a420c1c4508dae99d71e6c3d74cd78dae1b8c37286d10b7216bc46ec5cb0f5d16a600286d70bde1b443a7819525e50e7600284cb1c290016002800b087219a432d839d2abe3af42d48749113a3a1c46e82830356134c6bc8ceb045a506c194967d05c63b846cd808b018a1f7c92880ad056638aa46ecebd2abe16a444e8e87001610e4334866b0cb606ac26982dd1af2386c54c82b10975227600584390cd2196c6c7439d800a002c21c86690cb606ac26984d8800b227414185f3000a070c4768cd70dca0dfc743866b07be502c1ce88dd02be45d246ec6e506fe19ac1ef8dd7088d00166e68ebd2abe2274141877b038235e470e800507fe237270ed4d70e92605c93f82831b721584005803b002235043e292511c160aa4002c7af065259f43cd80049c17561c6fa4dcd913a0a0c394866b0dca17cc70583df1b9a070c476837f06be335e1169748913b3af433586e5113a557c70e83df0386335c70d822d23fe42843d74cd78e92605cab08e8717d236e42b0800b007619ac32d82d91bb216dca048cd7242e384270fcdc71d293876aaf800b08721984334866b0dca196c2f785f30ef61ebc114879b0b9e3a541f09521060e21aa44ecebd0e922fa46dc98171402558444e4e1b8be6504a70ac4d90015382e00584390cd2196cb0a84d897d3000470849f383d253b24f1c66b0cb627ac5f449df8016277c4f1844313e52db65b6800a9bff06ac26995489bfb19ac37283df1be7502c7434deb801600ec92f8e109bc738240ab8e889bc3384c6d495551bc93766372837f0cd6196c16c940a9baf26144a883e713a9374600598071d9937360058e891b6655546f6489d8ac21ca4005803b0c12497c44e8e131b26498a6d7ce5d1bd636ba6a3cd472ef609a4710414d9d4605326a7cd4f1cda384a6ccc04d008e36626e2c5f32a520ffc51c4db9801611e475a4dab80da0eca2b0d57f0ac1369e36b86dd11ba559439a4d93801610e4a914d8f8ef608a26b9cd791d7238ac6088e869ad738047048d671822385a25cc4cb0971353e0ac81571c0d351ebbd8e4e829b384c0a68dc89a83012c0248dcc9a7709a41318e1c9a571aac70a479780a651343cb4d2980e201ac27e4d0f9a76323a30fc9bb139e187c4e04d0db01e5ad4567463b80e201bc31d4d059a0a381c0a58dc89a0b05240aa8dd099fb295c98e8a4899df4f547384cd78096011c7b5486b946221ac51d4cc9a7c21e6c9ef4813902640ba1cfca2f14ae0e7c5184083a112020c7f4498184f626025b6c47308f23ab2272c4e50c3113c67c58f8d09e12ae655c8b6c8e671c24a6887329973099c6ec4cb381be46da60dcca725ba2fba5f3c0d1199d262e390870113162f6604f8752978710445884103af365a345c94095812a040c7d54bc18e960b2a5cac7f7064d04ce13c81328e5b0e2439695d496f74e448c3841e95730b945ca4aafa1ce2dec87443ab82960eaa2acc0311a425f7a190c3210ab10eae1c483aa8a9315249454587a7264674182401b80365a822c2c5870b0a021a318cab9156216fc557401b8c62006a5cac2e91ed12dc61168b70970b0a5c6904b378c46189459b4b7f980a0e7c5ce4b7b8bb640ca5b8c2990d1a3e2c7c6867296db41d47b74b4f80fa42725a3c15d29352cce0b6858a96631204b0c47a58bae46043d24b2b844a1a0c15c4a7987f629e2586d21d193d2c0e2e091452f7d2bce5b68b4f07422d1a10ec40f043a21ca578ca890d4e175c3b284a50ce60a6c14b88ff203e369a574c5050b7a0802552c7090dda016a54dd34712292a4e6868c8091ef16fc47b92c72411040e08190a29503074454045fb8cee17ea547c5cd14c52a3655d8411154d2a161898b10950733f466a8b7f1a992a060e684f294f34e64a8a8c3c94d717a434e899094d32d5c5d4839f1905299638d809294c7065c2548d8e948331645208c7494232f2c66b83a11a0928165d48c5b0742320a2bcc579163927161898b128af315e458f46ef8c4a1bba10dc5e904351f6e3ed82852d9918161c7860488c71a8c23186312df1181e9b88c448c0b07d43a944e982be526a11fc6950c46181c302823f08aa13a238bc7130e2e32924e1cd731a5526fe2068ba890fb20e4656452790fa5ae21c1d6e50706149a4dbc87d0d59268e35196a092fb1b6c3a9495b8b7610244ad497584ee5a424adc1972a1a36aa490d0ef1fc614b4878491b8df60052455d4430c72309c24784ee91434834646486f87f64f823d1d1af121a1e8a0c8c6e30dae1b940c885ae90ab19842bb84f6909f00dc9a98a7490270994137907a8ff70d4406d8f608fcb1e8c9cd8a6a8f87002c21c91da8f6f352c64b91e3194d1e8697f908105ad1d9e372941b06fd1d66b489811050a1d5239ecc1b0ada3052217c42f18cd1cc688e90488dc31b4436b87548dbf26742b389a28d9f02340478ee28d9b30ac08b44a181ea45b2150c2a109411ae607b947c804f41e416380272c8119d61c48bc28ce310dc5054665945e29641f38a3a8b0314ac23a85808cc7114c2288085282118861a995128c2b05240fd45c79e92512c9c745c59762103452245a581ba487a2b9ca630bd629e22a2c5450ae6) (ReplayFast.packedGroup 6 0xf7c0de82dd14720de4a058e231ca235c415784ba823f047c00286d70da21d4475e848d0cb6022433591f305210c8615682b11ad10c762f985f10b72061c0e1429185ba051670d8122823f0224002800b0dca1d341bd8321097d02960018234811306fc002831d091a027c04480f719a6132c0d6862f093e162c19781611d7d02262f785f1000a0c7404f97d1091a047c394800b0076198433480a50e8e09340d681c11b560a442bb8003294612b4317849f0b1612ac0a281612a5a54dc22385ab01121f5405784208aef604c05244ab8dae1b8c36e85f30da2394c7e84291838206b4002831d013e12342708290814b1b5c368811f0ea2001404f85ef01490c7600584390cd2196c002831d013e000cb0a8235001510866b484211afd0c7618e86d70da2047cc09875086d3053c0aa8db0864317bc3ce431d800a1d1c75e42918dae1b742c5849f02c21cd2091c66b0cb60b6c00584391a19047e002811f091a027c599411f800a1d2c75e4005800a069c08f4005800a048c37086e506f654a450a85ef05222c1470684b900de12ac6ed85b70cd6196c16c8dd92fb22aa2148c00502461b84372837b2a52285408f800b087219a432d8dfe824706b408fc0050dc219ac372865b0bde048c1ef811f160a383425c827b050212ac16e85a906f205962db940a823f00143708165023e2a8c70882a91af2353c0008ab31c1508a66cc81011d4105963358123000a353c370865b0be62fa4743811f05ba35e451c8e11024b37d4715808d0566463208fc1bd023d048e0df811f800a1b84092811f0972070a08fc123000a1b8455180050dc21b941bd9529142a353c39482a9023e36a46c98e071e3a380208fcdb9001600ec0008dbb1bea38ac07f811f0fda1fa440c816504d639d20b2ccfb0f89048e6dc80050dc21b941bd9529142a2fa46a381651c2636a46f28d93024505965f48dbb2a2637d2092c0050dc21b4436b8753001619ac372865b0ef604945828e0d0972097c1408eb705b636ac0b282291c2636a46f28d93052211e4091c955024508a637085ef095612b4335865b160a0a0470682db0dca3adc36886d70ea608a41b4866b0dca101cb9f87ae845317942ed8d5b1b7a39e471689351af5059600286d10dae1d4c37086e51d6e1ca46cd84070f5e4ef445041258da21b5c00287530ef61b8400584390cd2196c1148595038237140928aa3055235e470880011b76517c6fa4125800a35e47088dbb1bea38ac73a95511cb21fb43eb8ea8800b00140d38124829b3804c0597f7159d049609280052a6a002c01d81bd037e4c140b2874930220e7454c8dab22de0c848cf9533029a15dc71e831c8643001409281bf037a54d498281650e92604454c839d22de36ac2f785f3024e5484190814d0b950c8636b86e300a2547c97e8cdb09be0c822e5c00b007654cc6a08577063b2db490b4165800a04940de9535037e4c1433586e507be059436b865b0da21d3c3bf8e0d302e36ac73185a91c9634ec18e85cb024e502a18ec04b001600ec0288055029a2db490b8de51ace33d418e45cb928e03b466d45a9801600ec7448ded1bc635c47118e511c7611e4157804b0639049609280052a6a002c75e87491af206fc74393051d723044715439da60a35ac0054125837a00162d4839d0016384c23c8d931b52049400281ab0e521b5c3688759035a0e044fe83b11c1e254c8bd8dc88b5316a43a4839d024a06ac00584390cd6196c0d682dd1c3635b21cec125000a06ac00586e50bde16a43a4839d045a1dec70d981106fe2a642db8d291bbe0f6411a954927ce418c1f284ba87b3002c6b88e231e1e3a321cec5a90e92049400281ab0dae17bc2f986d1035a0e7407b82830f5e1d64197838113fa0ec4a9089532a660f641218c6d18e249dc4f485db1d5d0f66330866b09c24d721cec005024a16a40d68749035619ac32d82dd1c3606ac54c866b0cb60b7400086e50f5e112c256839d1bb2376c1ec841724e2271a225c5f30be216e46948186873b002c7448db31ae2388c74685190895065674485db1d150496092822d032a386c00285b70386282c0428ec30dca45d20cac1250b6e17bc00286d70da21dec255874e824b001409281c3099616e437286d10dc61b5c2d7800501e2237437286e30cd60f7c00281952f763a3c332892503e904960028561001610e436b85ef0da207040928e0d29ae605c954927f0f5e1d6415483ff073a12b42e583e11b26602cc0f8cec8b970a0c02a85771b4e57721f0c001001600ec21c8e3d16da1f148af87e92fea3584a1c8d64873b1b5c37186e50da216e42e585ae824b07041ce80050ac2002c2d487491b56335c25681251c2637946c98e171ace11e4aef800d15b904962568749001610e409289e1303a00341b485db1bee35ec49c80471c7a137c6ce4369801636fc7628df91b1e35f2092c4ad0e9219ac37285ef0be633ac1f089e3069a0da4a90927f09b6002c01d8e3d16da1f149288125016a24e4bf44125801610e46b497f51ac235dc0928d7e9b57000470280e31acd363e28c8e80873b0e740e187291b1e1dec6e84d8f873a070c00286d70cc216a46c78daf01ee0a0c3d787a706620ffc6d58da69b5f1ca436b87af1b3636bc4f183ff11425c5c5274daf87f24e244504d9b9b5e002a6c7c005073a070c2d487491b36)))) (q (q (ReplayFast.packedGroup 6 0x2240c8874715320f64a0585b71445064608f800503660114372837b036e0e046ed865b0da21dfc0c34075823e001404486e1160a12e404081a1036601d4a59411f800a022407a80450cd6196c3688169032212343a5808703ea23a43bf827f1bb6047a0c8c005011212840d081b3036e01d2052c0a51d15047e16c8186811301146ed8005011205ac33586e5034206cc0db87c301d6047c1bd838124163774be5832904ee594208fc005008a196c368874b281e1dfc02c81910b7103ae00281b70f8606cc33586e50cb60b74075837b1d0e0eb4a0540eb8cd6196c16e874b0e9a386c1574089808a1b94044800503660dec0db87c300161b84a9484be811300140b486d1034206cc0db87c301120a0c9058059032216e411697ca8113001404481b7008a376c37181b303421d2436b86610cd219ac372865b05ba386c54c837f07b2502c4e685b5003e03ac02c80a5023e2a042ae411f96f22b9c1f28610814b029400540eb969e45b2052cecf1afa304471740898dae1b443a78005300201fc022865b0efe1b8c37281a1036606dc3e185b90b5e45b402cc6d70dba016203ac6d70cd219ac2f992a11872111c6a28e8303a2215202cc1d503a21cd2022c1b9000b002c01d86e50be60014044811f00ea0d5c3a380a500e20144022805300aa01b40088d0504ce0934075837911da506c154829119a612b48af80591aed0a4603a800506ae1d1c052805304ce0154126804500a23844005803b0022341490b40eb8112047c03a800506ae1d1c052805304ce0154126800b0076011402880111a0a1f143f496b300aa014c02886e50bde53fc1be8a15129225744af857d2cae39ec7468e931b810296002829102ce01d408f80890dca069c0de844b06f21fc413e941b19b62f1407585850149099e24f827304ce38e224fce7b04ca3922052c7c3000a0d5c116800b014a1eba225c291000a022408f81bd0cd61b940d383df06ae1d1c00585ef0702112c2db8cd31d723a1c24f823508420f94831449faa92002a225c291000a467c08f8075107a3504ac283570e8e49fc6828089037a0e741c0866b0dca069c1ef844b19a612b4a05800b1d1a35c46f6847b1271112e04483811bf90a4608f8291000a334c2db8075023e00141ab874701120a4466984cb1bb653fc9828a150dca0df424f4291852216dc1488075023e0224a7f86e506fa19ac6ed88d31be50a4608f86e50112002c03a94ff05210d5e08f807512c90c766ed940a80eb01d400280890e961d34113d535037a059698282ae80eb047c2f980890dca05941bf88ed0bde548432d86d1000a1d2c141874d02da002c21c86d70cd2089ca8784d300ea05b46e585ef2d7a2702113c0890cb61b44002874b0efe047c2f986e502ca0dfc476831d044e2cca18ec08900e20c720b2c11f02ca0012157c00b1d1e3b546c08c111c6505960b692e6828b3a3c6e183571c65047e08f8089000a1ca433586e50cb617cc22584cb1b560b740a282af0e8e05941a6837b2c8e0de40d39561046e01bc0938cdb09be093475084ab1d420934ab08dab001600ec2f784d92332393c73d8d6f2eca12ea26cc5ef1c0a359cc0f84bb85622b42255c00b007638248cc8e6882cb00141578747011219ac32d811f0896132c16e86e50be608ec54c83d90956069c1ef81648957047c2db811f0896132c0448145000a0abc3a385f30cd6196c16e823b142a2a641ec940b12a2376a157c089028a19ac32d811f0896132c16e86d70dca17cc368877f0ea228e41bc84ab034e0aba255c6e506f2196c33582dd142a145c5544145811219ac32d811f0896132c16e80050e961d340a2444b823e022400584390dca112c2558aeb06f512ae225811f0f8612ac05e8e1a8957022400584390dca2bac1bf444b823e1f0c2f9844b017a08ea225c44b0cb6022408f866b05b212ec50a85b7095512ee005843915d512ae0028ebd0e8e022408f87c30cd61b940d583df093f17bc5af940b255e3a32225c66b0cb602244f582d9000a1d2c368877f023e1f0c37281ab055f0f7c0c3d40b1d1d047e0028187091a047c044874b0e8e17cc15781a7089608b44ab84212b3603e48f98cdb00fa041c11b8d05073a2a64bf483a714f5112e33580890dca001408f8187055e069c1ef848d02ce162c2b2800b0dae19a4371865b0da216e40de85af239e0b742dd84d90bba22bc4c98a590fde291a157c0050e96022400586e50be60dec225822d055d112e00285b92b36112c8a1915c830f001408f80890e961d1c394800b007610e42f98be92aea061c11683ad037a3844210849f047646241a695611cea46644ce89b90886265224fca9917d60f62210c4bb00150eb6116800b0dca17cc1d4c37b055f08ec25f4187800a047c3a3800b087255d45f480890e961ca401d86d70dc619ac372865b0be61b440c381a7037a16e416e85af28da0abc11d9189046e0d3409395611d4201bc1d48d050c1221441d68e74855f1b94335865b05ba0f7c1bc8a9928160f620c3c0890dca001408f874b06f61b5c37185f30be21b442dc82af047608e494292ff016e18bc0c384470a8e16ba157c005023e02243a5800b0dca0a461bd84be844f16e4044831d044e070a08fc11f0dae1b4414887512a6a06f40914291823e022432d86d10efe00143a6800b0cd61b9432d85f3034e) (q (ReplayFast.packedGroup 6 0x57044744011801a001c00080590dae1b8c37286d11c1a1f0c0d08100800f000400286e50bde001c008822d036e064403a8a9906fe0f641908acf0b6e102c50a8ab7156a2ac45558b3515590046003866b0dca196c00682dd032201d454c837f063a0f62006c1b70001001e0dc800180b2001c008800d000208b4a0d87670a6608b43b3941b0cb61b443bf80050bde112c5e0955f1a1e12bc5b7400180b2001c058800d048600440488011001600ec70c8dc31daa3604000814f08f60594ac2941b069a0aa4a24881d302e392a048d4ff02c9003602c80070022002c21c86d70cc219a437186e529ae02441be9769001a1dec3cf8ed1003e603cb468b870b7e2e02006c66900b21b8cbb4800729ae1b94048837d001a00442f785f3080e26344608103075a2272081c00b0076386476a8e4b063e00041b4847b102a2072048c00d000e02c40d68091302e12e2008c0050cc219a470697fb090a13b2006c00729ae004400683ad02050036116800c802308b4154800729ae02c402c80050dae19a437186e50dba17bc368811f2ed206b41ff981705965c2caa9927f0ac20044aad8d410b724acc256824d22be0f846b3411f800a0ffca9f40b1800e07040d580b10be623b40c886e506fe001408f8a151726385c6e08dfb0002544a08fc5f311da1b941bf8005243502c637286d10dc6016436b81ab0b5e001c2f988ed038219ac116808991a616e2006c0050161001e335865b0322022400682dd1b5601d40a68a9907b20c8456783a90642002c7188dc11afe4f9c1348007029e122c220943a801b022402c86d70dc619ac37286d1001a01d411681ab23fe04062d785b8801b0644006808903562854335865b05b21b941bd8005001610e44328b931cbe3a3471884d9055a24b2006c089001a00140808075045a1eca080c0890dca111a044c291001b3af40068101028a01d497f80f10996566c04441018cb61b4400286d70dc619ac37297fd270e0dec14082d91c664a647478eab1cf9003608081c11b56002c01d8e191daa370c091847b001a0b84725804b202d040602c8ebd000a19a437186e52ffa4e1c75b82812ed20704335865b05b6198436b879f1da25a34b5a863080b308d408f8101036606e40d081b700b20eb4a0794ff260a38341574101844e08d408f8e0d000a1b9432d86d1075a0e7441d81bd037e069ca988ddb0efe0404a0d8379030d040670684db049a08a41c0834d0fe2336c0808267001600ec70c8e7d000246621d6c0050f6608b42db9226873b089c11a94ff0205089e11a811f1c1a001425d844b0f66089c11a811f08420eb208fc11f037206dc0d9823503420164a0794ff260a0496b0097ca823f08d408f822d28361b9425f852906f217bc00286350aee06f40d3919f073a004468281248aef08d408f822d28361b9425f852906f214ce2db85e28a5312fc368811f046a0014116941b0dca0a0c9fc44d99d1a385c73d8e311b8237ec000836904d6213a0a2ced5000a002c21c86e50bde603c1bf8145171912fe25f877b1d7912fe11a84bb037e535c00287b3020512ee0d681c1046a06fcc0b840b07fe024425cc2830cc219acb3f8328889708b4c08442181ee12346c24235800a08d408f822d037a06fc0d385b703660644225883b09b62db42108d4f09c236ac005803b0be6336c6cc8127047636dc90b814c884308b4a9a8a9907b20c8421044ab95323a1c19083a91d7103aea9a80ea824b3a1c0928d78893f0c841d4444b800a17bc3db8eb8875300142f78acf03762bdc57a43578922560a0a6c66b0cb60b640058439029908d608f822d06ae001400586e50be608d42db9367046e0dfc97a84be846b047c1ab8005001616dc2c48009046901d637285f300ea08ea08fc243000a17bc08f435786ae002c37285f3075a08b42db83a906ae1b941d6822d1c36111e1bf840b800a0ed21d6c24301110d5e04482918ef6090e00287b28323001474d4103800a1b941be8102823f1edcbcc40eb8cb619ac16e80050bde2a6474384210f6e0ac46bf4089800a002c21c952501125e6a048c283000a1b5c37186e50dba1b449fb93e519c50226002954c80eb386c1bd4045801600ec000925e800b022403a805500a6014400286e50bde06cc022874b0e8e06e41bd9285142a25744af8949012214ccb2b4045800a01d40d986d70cc219ac372865b0da203ac022877f034206dc1ef8985023e0dec3a892850702383450a92a712ba25244b0892f126e0cf420586f507d217da08fc66b008a1b9400281a107be06dc075808900ea06cc036805300a201bc03886d70cc21b8c47a811f281e274c00f91730a4a2b8c3c785290766371c1a68db51c7e375208fc65b00ea01bc33585f305ba08dc15740eb808a022433586e5000a06841ef80eb036e01d4035804f00de0cbc1988d811b420b8c15484f48113001408f85b7011201d402a804f0cc219a44bd87af0bae13da08fc11f1a5201d208fc075023e281c370411f80ea015402880051aea06dc3e189df048619ac0dc86e503420f7c0d9806d00a601bc330897b03ae14a48ba8e1b045a16e42e78e1f003d022636880750dae281c3a74075800a022407a80450cd61b9408f807502d612340d981b706f60e040c890b7296a0ca46ee96508323047c00281b3008a17cc372837b036e0e0411d8ddb00ea) (ReplayFast.packedGroup 6 0x41c7ff951f06ea1494859846f0f1e10b422e403f8e7240ac79480e104fe416401c807d010a0204615907b041e012c14390c704be399c853803f1ee604d47ef81e703b243147ff81a521821eac3ce814f1f562324857878f0faa205c12496368f5711dc85d879f89be42ca3cec0e120f6012c90b41a582ae11f42ed925e826b097c03e8085010230ac143827f20b241ec10780390e7240ac79490a7007e3dcc07090c702920e440d290c1281a1fe409a869d0a5a3ffc0f090c4834b05248538f2901c20a1c863807d010a0204615907b04fe097c0d28fab0e6a07ea0d2d0590072012c73388c9215e11ec30487c50ff2205434e96371ffe069428b478f9e525624124c1bf0a2d00fe070907b0096431c04582eb2b621f84410949f04920e44300846f1fbe00fc860876782ae5dfa39cc1b900be3f7c13f905900fa02140408c2b20f642940d98fab02fa06dc28b43c180be3f7c08280fd0e723ffa074cfab08e212342438481218242bcbc190b302a610a42958457286621e202fc15d00be073c3ac405f81d23dcc0d98fab02ba429c3b381c51ffe03fc04781b9214a0f040ba8803100a1fac3f18a752146023c9fd80c900be0bacb75907b069a57423b3c15d0eb352cc85d4751830e321a2c1c541055d0e8e40583a30b051d2e0d38ffe8e7f06e4852473983363eaa39aca8b100d1cce06e86e9a17611647b946e583563ca2371c4e121751b860a4814f1fbe4bf47d546dd83563ffa36bc287184d10969558e3687ab0b3ca468769187a0f5491186a708491b462ed90d486930d241b0465d86a64f5a1f6c3ed2ae63a4a1a4c3f90cba4804a8a829911a609f405e83492922514417d832e8693480417d83f90532234c13e80f7065d06161a4818525dd197605e83f9053250522fbc28d06261b2229fc4090bed0bb638c82ec8a7b26ec4d5899f12f2265a283c53f0a0e14f404f84ed0cba126c3bf85b880c7018c0fe46b7a2d6084c8d096f88d3f0f046f3469d820a0e44097467385d2258a176c69d048a0bb222dc3a108b6329cbf88a948cd73fb486b838d211d19a67b6838d1ea5198615687d28b5709dc2d545278a4e204232dccef11d5193e02892a287f7293c62e85390c9e323a133c3fb0d1a0a641c78341270a59843298267046244b2325c68d2bc51926a7c84190db60ff4b44463ba6f62eaa302cc4518a6031c2da8c470c0a16f46244605988e031c30288fb109a3132318c40d067a179c37d88e7122a470230fcd1b1899181e6238c4518962bbc62846058ace4af22fbc16f1ded17ce3d493b48be316f465e449f8462127a2f7d3ef2451179634f87328897112c45488de8bc7179c31288cc8b9f5164a3745cb8b7a14148f2856727ae147a2d7c71d0f525e122d5d44d1d2d16a64c289d507d224ca0ddc5a903762cfc3128b408b532cec59b8b38897f12fc58843d785360f5a2bed6cf181115de62b8a7f193915861c7966c8a93026c650448b8e2a1a7c245453b97862e92091c12306f514ce4df8bfa8a531c545eb44e9940a2fea26cc503279512fe5848afd07422c7a25ec749229112ee5b38ba8897352e45d444af87ea283a069c0b701a6333a255c7151745127e3908d210639122e20887cc88d32fd43038c5288b728f451983a114bd112e2f4869d0cad111e4e18c2c876f17a414983b6800300045bd44418002152221fc001168d102e00084e887c3000457843d9800242021eac00126050ee6000873e84eb000413a42bd80020af21d6c00120bd0ea6000949a85ab000416a439d800212f217bc00105ed02660008098870700047204141800205021c0c00116510aee00082ba86fb00045e9437180024d6a1b4c0012f410d8600091e68147000405143218002525a18fc0012a010c760008a0285c30004abd41158002045216dc0012b390b2e0008360855f00041b842ad80025262148c001294109a6000873884cf00041ea410b8002042a12bc001230d09360008672848f000437442438cf24dfa11ac7210c0908b65088c1e84532c045cf91f11615089e8dc97ea843b10a422d41958d6e5bba0c8c0010eca1e547f04187962a10445d441658dda5bbc48388bb0eb61a543118383150d05361949661079105164e28ac8824b12945f388fe82471b544be411f979e46fa088c07d0fb5040e2e092c082031a7c10e40eb8222279a058c3fb1991029605487fa8123036c12340758d7a14ea02cc15712d10116bac801f8c961922008c26f0f550036072825680171b6c23440078d0e0ee2002c6fb1e5500060008071000a568c0008d75000a18ec02a80510bde269430f8a168003001432d85ef0da2000400681bd037e001c116877f283618d41d6822d1ae6002a006c0010366001c116800100b200140c885b7037a06fc008883b0be6007c0068237010a53ba00fc0050016323c29c881f19ce031c57089e519ca397c70b8ec9063210fc0ab8044802336ac002800b087217ccaba80eb095608dc8c4825f26ce557c6a78a011bd5003600584391ada2a640ca849f13c1001e00081b30322090c0008059000a3af470c883b1da23b5476685db103d000602c80050dae19842f78001000e0034116941b036e16dc2da81b91bb61d9c03a8635142a38540088ddd0f4e007c05285bf15e62e0a008c22d024900360038001000a003400881b900ea1ecc0484075800a))) (q (ReplayFast.packedGroup 6 0xe3c0748a4919fa159c3a98721149503a6794801f007e03a41b68fdf05ae145c082958914421f542b38b9482b306f479480650192007c852803f0dc205bc0fd880924a2562428b82a9145e0f9451d948d0475052e4a6814081db4c7401f8a4881d3041c97b40c981ba1b8c7b9401f8382007a04ac0c900c9007e79480e1035a3ffc03281bf1f56007c85d8095019350e43f3925909c24fec7b940958aca5e0c2b38571098611fc270848721663dcc226842700c752549fd401f9f5603fc04680e100ca16ec2b2803f0dc23994730924f24aa07f4aa1954500c6146c28a880710161a2485987ff113611d40ba817704560a3c19b84950a5e007ca694065a18a176c01f8a4e80c73eac07f803f0dc20384aa1924f095a11fcbc140618ffa1fcc44f880700c608aa01fc0c91ee642ec26f803f218203a47ef80c91ee603b47ff81e1218a14b4030902b0bb6025479480e100ca42ca076c0c91ee642ec030902b012a3ca4070803f218203a47ef8149020a137c85989672ad9025685d80c91ee6025401f90c101d23f7c298879e812b42ec0648f73012a1fe443d8c2109be42bc53690b2812b03a47ef8061205623ac2fa81a31f5500fe85d8061205603a47ef80c91ee600fc22c816702da3eac85180fd012a429c01e87f50fe61fa4403959526de03b485240959f5603247b981df03d63ffc86284df01d23f7c030902b007e42cc29a88eb1c7e1fd41a6835306aa49448529059012a08f2076c1c11e5103a60648f73007e052c7d5815b01d2430485d815901923dcc0f390c500c240ac2ed814b1f56056c027803f01da021c238848121660166295805882b30184815814b1f5603840de8f28829703247b981e7218a0184815814b02b205e486085db03fd05e6030902b007e058439941598296018491e902a82970184815814f023603247b981e7218a07647ff880910161fa444d943902964304bc185db263a1604859847f095a133caa18f28829703247b9803f02c203a2064c14b1ffe069c0a58fff1f56032440392590356572c794414b80c240ac0a58fdf02920e9a0a5c14b00c240ac733810702b2055c0aa90c12146570c2c194dc82b301840da414b9f560184815814f074d0326030902b01ba48f204ac2a905a25624794406588ea0162030c05f1fbe018486281cb03aa075c7ff8f73214e023c032907b072202543f087df0fee20049348fab0d3e06c4852409580c243140ea81cb1ffe075c853806520f63dcc175808f01910196029803f1b9e019402f8fdf00fa430429890b3090242ea033c4db2175019685d8061218a075c85381d51ee6019c032805301290196032803f1b9d019602f8fdf00c243140e58fff020a019486083270ff221ec0ea8f73011e012401f8471091e121c24090af216600ec214821d0f761804237820d04b1019e03085d32189019602f8fdf00c243140eb90a703aa3dcc01f816b00fa42ec07a806680c300fc03090c102d6019437440e988b242ea032c0612182017c7ef803f00ca14d485980550906373a032c0612182019403ec48d2175019601f8dcf00be3f7c02a90b300ca1fe4475946280cb1f8c43d95cb14da019479440679de6021c83d830505d624ea030c06700be3f7c0308fff0a5a041419387f90fc61fd440081b71e5205e457d95cb1ee5019e0d990a300be3f7c29680611ffe041419387f50fd23eac53a873e80c3017c7ef81c71ee601f4030806701d2058c0b48fab2146204c49882731e3242cc86382130c1901f602f8fdf0a5a01f4851816901d3066c0e490a7038e3dcc02f8fdf0a5a15942dd803f1f5603f485d80f501d2021c779864f012b41ec18282eb128101f60e490a700be3f7c1c483ab263a066c0cc403f807e017c0cf403f83c6429c1078fab029643040d28fff007e0e6412f807d218a07747ef809501fa0a0439690c680fb06947ff814b205600fc860815904be01f42ed89b1049207647b980dd040620346c490af21760c3626191a68493052c860902b0bb6078c01f83991c862eaa0f1c20f1f5600fc0a590c102b206947ff81c903b6078c0ef902b1fbe43147b9852d0bb60374929917e841f06943a541af869a196a0a5c1a51ffe052c372419f9fbe06947ff803f073207240cd819f1c863eac32e90a4829706947ff8081010a052c7ef81a1034e40ac7d5873526dd052e0a5854b0c5d06960d281af029506960d2902b007e05547b981b5874e40aa0d7c4df2175069601f805f07823f7c0d28f7303a6429c33a87f50fd220040bc8f29036a06bc8528a751f5505e6853805f1fbe02340bc41a5807e06dc79481b31f561cfc53a87e724b2572a0bcc69f0e7d052e85d808500fa13f485d803f041e40ac02f8fdf0296069479480352166130c8578473085209247ff8105061a036c7b981d5218a14d40bc430d88e6013412f86090ff255b409890c10a4a18ba124c03f00be3f7c0a5839904be071c0e48f731c86036c186891c841f06947948035095a42cc026803f04be055407090bb098642bc23989391ffe069c80b8faa834b132c85d403fa17600fc0428a0a8347068c7ff4135a18e11ec032d0bb184242ba01fd0a3050e431c01f847b08ee42ec857842b216500fe12f90a3050e01f40428081185641ec025827f20b200e439c902b1e52038401f9217205601940a48157029e3f7c8608fab0802) (q (ReplayFast.packedGroup 6 0x2c2407d8ac302462ffa0bac909106a5bb2091c313051a04f45ce8c070d4e1bd44fa843b180103ee09e81750f4a106c5848699180e19e43ad8b9d130a25fc4c1871d08121a9c3b2812317ea126c347824d05160a6c14b817907c25d7cb228adb17fe2fec5fc84550062179c2de85050e3603ec9a189fb1212241c19f86c911a2224c18a8317092e126429b87b50ade15ac3de4179827a2c246038b9d18022ffc37a96550e06230a091c13d02ea1e9420d8b09180e2e740bc8c010246236c462965517fd05e658486990cf22ffc9a18909120e232c44586ad0c364e9c5fc92d117ed05de1c7829b07ae042c0d44175827a2ff20b6c9f70b7a30ba0acc6950c4626dc11f404b8c461a6433c86ed150e5bbc77c8b7300960b941208907062e15b42bd88ef117625cc3e396e4827b10643d2413590ae579a097c12f1432301c6338c550ec2159c5da833d0e364ce464d412f89fe5f82091cc0120c633c2082cb6316be0d7c5a9810516ae16cc6f486791092241c4458b5b27b24b4430d92af274e2d52082cb6306be2d2c2a18b53020a593c8818b42820b2d4c5b1835f02464b0c5aa85bd0ace0412091cb6316a6048c6f48bc716b5048e3d9871d16c6150c5a98b5f2dde241c48486790d4e1d94281875b1696502c1f1868f017a126c190824d15f20a2c14b8665230210245a1833d26e62d7436495172f9d04162ee88af25aa2d4a076c503092a4c7a074c5bf114e245c412859c81cf183c8f493a706864c52064c6610a9a4d8205cc6a9241e105c91540b581720a82019c68500650296087935480fb120c4294067820e04fcae18582802f005c7bc81b900ce3b8c00b8f7900fa3ddc0288f5300da01bc7b080a5029207ec40483b306d61fa41a689a11ea1019e00b81c11ef1005e00b8f61036e019a04ad2b5003d019e00b8f6103663d44033802300e2113a033cee300d601bc04a834d00ce0aa41588331003d02560288f5300a63db405a809480cf3df40288f531dc626843f387ed10ee1f5c21280551efe10a423980511ea601f47bb80531eda01b422b95ad00ce3e2205ac2b302f901962248120802f019400b8095a50a3d9a00bc0511ea6014c7b6806d00de005c7be8095037a3d440be82a9127a3e0a04ac0531eda01940288f531dc60acc0be96b31ea1005e0298f6d04c200e40288f53029201547bf805d08e6005c771835105661f140be92511ea256240d38f58802f005c0de8f50802f014c7b680511ea601b4035806f00e205f4154801709963e0a032c0531eda01447a9806d00d601bc03880951ea201941a880e52422007c05a8f6702fa0aa42658016816b0074265907880cb0d340288f53012a3d444d087ed0fae1fa401b814900aa3dfc0298f6d00ba32e47c480b51ece03243e280531eda098c00f802100de08dc47682a91dc6019421240c980aa3dfc01184732b663df205ac34d00a23d4c04a8f5113421fb440c8037029201547bf80531eda01b4037805d04c2374c3048ee31f0611ccb108f7c812b0d340288f53029201f47bb80551efe014c7b6802300e20db47b38095037a3b8c1598dd30c56205c23987d51efa57c405a4095837a0d4203ec05300a219a44b840678a4a14c47c2874d0b21019612f8263003e03dc6d180652d220c8419740658d723e0a02fc37b0db616ac993894e807f012c971401f803e40ac02f8fdf00ca430403e8531216600fc03390c480fb01f47d5801f20560f0402f8fdf11d638fc3fa81a124a21fa440081b9036e3ffc8528f29011a29d434f8ea52146429c1f28afb1cde3dca01fc07d1f560194860801f2056017c7ef803f0a5a23ac3fa87e9034206e47ff90a514ea428c25090ba80fb007c0d9902a80cb007c815803f02d61d6200fd0bb00ca3ffc0d38fab00fa3ca4070803f0dc202547b984e109be4314859801f1fbe03f429a923e803f00fc0328fff003e4fa4860409580fa3ca401f86e10116169203ec6dd00cb007c860807d02da04f403e80951fbe0414024801f218205b403280c9007e1b843a690c7026a05d4599852502621fe41fb905904fe039c1f88f72812b007c860803f1cce048c0ac407d80ca06f47d581c12146032431090a480cb007c860803f1e5201940b392fd1fbe05d404a858a80cb3ca400f90c101da3f7c032807d003e430404a8b3280cb428c7d58f29007e1b84064803501da3f7c03280e9215e2accaef843d2b5e012407f87eb0fee1f24125839b025d03b60b7801f218207e40b0815901da05d600f807d2181056600f90c102c204f603e8592824705843a2836881d303a479440ed8b16027c0e140e9803e4304064803f0dc22accaef84ad2e550256082803f0dc2149404a81308193007c06490c080cb007c86080650193038485d84c11e51019603281bd007e019497e8fdf020a1b847948095003e430403281672a7242ec292884a812b1fcc93940659f623eaa00fc0ed01d2007c0fc90bb00ca30840e1406581da3ffc0748fab00ca03242b29783012903b609e80e91f5603b400f90a50aca00fc851835314ae048c517413d80ca03a47d5801f214a42ec09e81750c6605620bac06501d23eac2b2813d02b20d340ba8fdf24ce5e0c261866282eb00fc97c415981d23eac032803f1cce38fc7ef8847028104f601f8525027a3f7c26d8531216503a63a5803f149e159401f81bd02b2) (ReplayFast.packedGroup 6 0x4b0c3bb97150d4e5cf439295dd027a175cbe181230eca0ccc37380e700ae15740968a09097e1edc1cb85270135015e3bd832926ce4d44c0c959b00ae07942a584ee80af4d9c2b184612b06252c02b82a51ac5062e9b38dac828b0cac39e40cb8bae032c0449727027a106c194841900065f0c2da8144819704f4353818b083603540cc92270195066606a841b0bae5e44b1c92c8831702241948003027a175cbe185b50c9205161fd84bf09d2122452090bd15aa05141898f971525048e0bc80892e2a175cb9a872308361a9c091802b81aa4e4c14a868d080a0c8c187916b04b20b7c01581ab040d048e2eb8bb1011205fc0bc97152e6a1c74391870708362ecc2da8123157e2b043c185b71579048e33e812282ff0fec044417997622eac044813d0bae5f0c3538bb315fa2e8c34c867b0b6a2ea43af84950f062e9cb9e8b9d0526178c5d6416d97662e8c5d29725175904f62db8089805e2ec40b69715005e318c58e8177027a00bc0b697150bae1a9c90388a5190205fc37a8c310a064d0c4838c0305de0cf40bc93730112327a0bfc02f192d05e69cf877082ef00bc654416d805e32a4017813d02ee309460c8c35187605b44818ce882ef00bc6318c73005e2ec4280833d0e3627ec64b416587fe02ec0fa837b1b16062a088c111065d05661c78d87048d04bebaf91e908da118c1278ef3026e4a6a092c42900c503ee30e891a8097013c02a81ed165e34a2017c02f1936012c0178c910bae1a9cbd384090e3a5c5c8d680fb027a1d9409285b3114a060c0978c76824b056433b85e716420a4c5da833d13aa32443b08c85024a31dc38d850511ce203c76f88c718aa59543828ca30bee1b2456b831102ca21641f1887282cb02f423191ff05ae0a5ca8b8adb03ea05da092cc850cee2c8434c8bb5067a1d84092885b232a21cc0448ca30c3a0edc2cd80ab02b31bec633408987c65d7c8f493a7289a08643a491490112502a092c6770d32231c465965519460416a7393a6805f19e42eb86a700965e9c204871d2e2e03ec3b0876502ca00bc35e86c706661b0c19b833d15fa2d0c34c8293071e091cb77890911a22eb424996ef120e224c445890911962e942eb971715fa25c43538765020a16cc5d485cb174e049455d843b261a269a092c68f049a0a6c5c241059746066424a88a5175100be07d804b02ca19e42eb86a72f4e102438e97170ec204f43b2802f020a1bd40bf8af92c160f9c48389011116455ca6183c7154e0a2c0928b150b6622945888b0f25a22c4a092c6f5162204945e387b9161d041633c85d70d4e5e9c204871d2e2e04f40bc86f915f204143d1815882ff23bc082977682f3175c38e97170d4e5e9c2048679027a5bbc480915716320566477810510e5049657e8b1115f2136458d402f81f6012c0b285d70d4e5e9c204871d2e2e1d8409e876502f2029c0ac8909120e232c017888b0b662294bdd8003024a2a9c5638ac515921a64968923b2f19049628686e7030616cc445838f0bae1a9cbd38409235a1c74b8b876507fe0494a54928f07320ec4205817f0dea27ec0cc871b2616269423183db1b9e1b3406681ee83332e8c5d392d1174905fe4228c6f175a317c38d883307265b1c64a4125894a186c3a4914906f2599c11082d52db226ec0924159aee62e62053c28f07d21e8c1e3402f8eca1c742eb9717235a1a9cbd3840902f20e3c33c876102fe5bbc483890122ae029c017802b0686091c288819915762a9c9b9977715a20f8c0ac419986860ffcb33823106f209743a493a682ff1bdc068c6f518bd029e3b2871d0bae5c5c35397a708121d84b7789071116029c068897115fa2e945d48abb0d320a4c8d88bad178e34f45d184930b321a3c05e824d053634840018ba71886159c916814f0b8d03462eb96ef120247f448387650e3a5c5c0bc876126e6034438d89fb15d231f2068c6e70bae1a9cbd384090e3a5c5c8d680d12ebe2b242d383ff0fe228fc3a496cc81a331fc4e08ad118e21954690816f01a2129c05b9606814f175cb7789070eca1c74b8b86a72f4e05e41c78761048e06649b9819f13f61c6c05381a318c1029e3b2838f048e0d142eb97170d4e2a240738adb1b162b246c883d702fe034405b80a683470d1463f89c115a231c45e38d8b189e1a3c126829b07ae156423381e52c51067e63e8c9501ce31bc38d8ae8833322f45d28ba9157606645d196e3175906664b88d8b174a0d14347824d175a0a6c1eb8adb175e20cc7128ba7087218fa0bcc38f0cf213fc35d82472f765bbc1a189091202455c0bc8ba50a062ea20bcc8c70d8a1d840bc8b1118b61a641498911117105e636085010a062c54635975f18fe09148ea8c7c82cb19e42eb86a72f4e10248d6871d2e2e1d845d58b17067a0ef45ac8c5d0dee5ddc1f196ef120e059427f85032f7631ea0b2cbab26e6322c64489fb0e3631b40acd1e9097a4e9a025c04b1d3d048e0ac8bae809703ec2eb87a50f66106c99d92c302462ed457e8bb300962eba091c7b32586000c2eb933b0f4a106c0918b21195a31dc65182450c4615b484c90fd2251048e3d992c30bae1e9420d80fb027a4cec2a4812318ea46ac5894123867a000c99d81650f6e18d41cb8bed0a5a44a207dc13d0bae03ec3d9933b2586301c5ce8c05180205945fc40fb8f4a106c204813d0e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b7c52442598b6a321a127c5b71889092e2db846884932e945fb94b718c908fe3038c56847708ec11f8405046e5c6c177423f98c64f3412485b7047e458c628423f847e325c9e682490b6e08ec2028c51114e1a3424a925d2d62159498e829b052e329c39080e6847f325c9e682490b6e2a7411f42498b6a1a6c655412fa3d24e9c0e5812f289a260405d82de848327e469885bd1a3d08fe3038cd484774f34631823f194e08ec6a8423f8476318c20282370b6e314465585c50f1908ee63184050d1a1d8c14c823b194e17cc2db823f03562dc416f827d18a232ac3c68409275e4d04a27423f8476329c2db85f318c659844378409176208fc66a865116d108fe3c68a9e847710143468729047605bc437948d27be1ec43cc81d68477318c11f823b27bd08fe39487b1042a0d245d8870f061231445f092ed2d5d08ee631872904764c7420287630ca616dc91081ab1506105c5b883b528b20c24a3790da84771e043d892210a7e4f7a11bc7a9079508d60ae94b2843b0a7c1c0831f0926129c2518c5b0b4206140b7948d006105968a8978c819311b40644017802e05920acc01702b1086600b83d4842b005c133420f802e0f5a106c017093d082e00b84208413005c11a4207802e460a101c01720a1006e00b801a83ff005c2c241f5802e298a0f7c017151d07b600b8a7883d7005cb4541e3802e07d20f0c0171aad06a600b81a883bf005c10a41db802e44aa0c6c0170319075e00b838283ab005c5e241cb802e219a0e4c017135106d600b89468363005c6e741a5802e36920d1c0171b3d067e00b8d948333005c6c5418b802e361a0bfc0171abd05de00b8b44827b005c6ae4137802e12a2092c0171ab1039e00b8d44810f005c69a4083802e3482038c0171a2501be00b8cc080db005c474406b802e30f202dc017093900c600b803080ab005c0434053a6ce6062028c6d121ad013e34b8a1e809719dcbb040238b7e2e3a00bc017026e008a010d1550f0d007624485dc802f27540118017009601ac03889b312a21be427e89c700b616cc4d54017824a007400b804b00a6013c2048dc70d560c3a00bc0170d260074092804b13aa26144b880070e2a24cc8df89171226232c3df80210622484c4e3402187fe008200bc125002d00868ff89bb06b6265a00bc04b12e2261423289cf00aa00844e087810f5e005c4b88053083e4d9449f4017809e005c171802300d601c415484f509fa02f46c18320803b25c4092804b0f02007414a841f1b8e199c029893f00a201544e082450f5e422202ac05500a64dd2028c06d00a6014403787ad0776020a00ec01d12e2049402580218b5224cc4c2885f1381007600e8021024a0a9c02580e712e2261423289ce824b0494025834125de4bac14f89d5126624fc4cf86871092240489791f112e1049609285bb02de012c4928183030226144d581771152246409e417791c6174c4d2413da46225c2092c1a1124a5a4c0c1816f0046049409bc5b71a51049602589ab081204945068ef713d904964d9878b0b7e228a025c9dd02ee012a076d083071a432a05fc68101d9008e09b89dd024a271c4d9802300e226ec05f89d50dea016c4d585b3132e11348858443133d016e02985bf29fa016c4d2871123d2270205fc9bb136601ac00e802100de05fc1988933046e04f44a884030b6e02fc28b417f880a16dc1e5899f132e5c944e7413d926608948384137824a04f40f685d1026e01b403585d7041504de00181370e6205de2eb8924827b07b42eb8926826f293c2eb81ec824b04943b587af124a04943b58088824b04944ea81ed0b6e4b7c2da8a890e5216ec3db853c825b5e7c38485ee824b04944e389b303da04b44ee85b703da16ec035805500a6013c0378697026e0cc469592711ee241dc4cb978d11ae44bcbdf921d2fd60bac4a191e9128104de20285b5132e1a5c4d5849501d219ec02a804f110a232c25a978d01520c44278412d8f52175c49441258f5e05dc49540e78e3e49ba065c71d0f524eda064d3a7019247a413d93a481931c9c35196f5274e12448f4827b0196148c0b080870e821d1c07384fb08b2451ca5183d11426129c14880c904d2056401883470c1d039e27696750cda0da2065d3a7092247a413d87270d465bd44d780e72bda021c772874d019613ec22c8bd1131616e2073c54125365b549d340cb8da6141a04dc32929ca007a04cc4950895015e04485d72f86015c32482ee80af048c2eb86a701125f0c06597152e7a015c56a84bf06262b0c1d08ac680af02240659715065204f42eb97c30d4e1d9402b9409013234fcb1482bd06c90266a04846108da47cc68180990c7a049202bc5d70112032c02597150652577409e97c30d4e015c10481d3039e062cb1a846d166218d42798a09092642e40dd89d7248a1a64bc6828d1cb6395cb3c405781964b0c044877700ae0df43bc877b02fe175c025971506521a9c39295dd027a5f0c091876501364d44acd844105fe077c0e1835707b6049204dc32901ce58d4230846d0c6a04b404d93f109fa049204dc32901363b6c811412da5720dc4092c7b72171039e284850b0a4a079409b855103b634fc1b284f703863514a14812b01ce47a428e8a350f2d039e194865f0c6a42a404d90251eba3fdc0929026813718d43db90bf0bb6430a02bc0890196) (q (ReplayFast.packedGroup 6 0x9e4b88402ba77e5a9c2d5401d805651dc35087230d1a0054202823704761d8c14a886d04a6014405882df003a017c05180d280db0db4ae0806d0385017e1c780310fe2042c2eb940e803b16dc188825128ee16ec3918763005a10d421883d90596017c98c861b09225b5400e9715262d007674f860520d223843e0801c816302dc0de963d03be0ddc21895c1263101464368295005651dc346840505b2139c2c3402b8e461a3400a8405046e3a7c2da82152f1616dc11d87632a5600ac14a971710da014412982f3272a02a405b80b107b610c40ac84ff0106181451b85730cf616f489e40b18b6e186c13040518d421c8cb668619090a5f5cb1f82d880571a843918405046e1a3400a876300560144b668619090a5974b1f971280a301441bc83770b561b9c0de87a080a358bc27582d88057005420282370d421c8cb3b40158d1a00ac00a8051080a0a643b18111016206ac5b882df04fa04aca2793ae82571a8412b8723082e513427241118d1a00ac00a80510d421c8c2da84050ec6480c99d87a70eee04445b881ab291a075a088c299030a04449df80bb01e604ac16f81c3289a06448f485a680a300ac00a84052e360a640c2868d00a2597c16f81ab043221ba028c02b002a101411b83b51d3e5c6c1a48299030a0efc1548763025e4b849a583df034206ac0d38b7128b24efca37813b0b260144a958fc31fde436c1f690ec80a30e7c028412f802a00acb8d8405046e0d242da823b0ec6513c13e8b71015204ba00ac1bb016e00540158349030a10140d592ef291a4f7c01887b103fe51648da814d050a114c12596f683ff00ac0dd81ab27be1ec40c280b7080a4bbc1a491d703fe513c10b82810c5e5bda0ffd48d0062198c50941eda716168424a8c448377101401580150ec62dc414c868d05be09f4a27970c825f2a441304015805606142028015291a006e0359398802b00acbbc8015030a16d40b781ed0812293c5268ef7149100562028015079632ba00ac23b00560d2414c81850b6a101434687630eee1ec40dd8221232e0a9c9a5970d07be5de40b781ab16e20c4413e832505f209d417d8493002a3b0c26a959b09ae48dc00d855b069607fc2d088a714c20b5434a8ca4802b0a641ef816f0f6200543a496a1025e07fe62d8a7d197a34b41508d2e802b1ec400a85d90696050c3358bb6802b0a641ef816f0e4207fc8f482470eaa13fc30d891f11561acc2dd88d923ba08742cf8a7d197a005469642a780560d240dd86630f621ddc0c284050ec61b6c1a3944f042e09f41408b710eaa02dc3178a13006106ee01587b10eee0d2414c8185080a1a34b2f912d05be1b6c1a380b7035600c443781bb28b20f248da8453050a1d54125ca130c5d06ee0c29779043104be5378a6114fe2a5a015c12f00560964015812f18d200ac097823b0b6e2d9462b8c930dfe125464e801526420a8430d972e8057101411b802b18ca101411d82371d3e00ac2da8c5b0b6e31145fb867b092a1d7c3c18c5918be06ec0bc857883775c5452441798d320a4c2f1402b8b6a101411b8e9f047606ec12582a700562fec3c18bf88057101411d823703760a9c1258e9f2e4a16d41d08c7d080a08dc74f87830bd600ac0bc42a7849619ec74f870b0b6a0a9c1d0812314610a9e6008bfb263a1d7c2818b4b0ba24e9c064861b076a2e745bf8e7711e106ee2db8405046e2d846298405046e301437f85b5080a08dc6418405046e3a7c15381bb080a08dc64c80bf005633f2153c4950ec2101411b823b0cf61a641498c990bce110c7e78656854b09b43e5402b88365c5435497270bae00aa085c10b022a070a0ddc4951676005405f861b03764e9c2a242a18c3a0052097c2b30b6a0a8415282a7080a1a342db823b020a12543038c4518962d4428185bf0dfe0cdc10d8a47025e313a082c105188a2c3c6258503081e0b42082c69722ca19ec17282dd16ce1c5420689172f5e232c58b8c6d020a0a4c4678c8a85cb317458880e919c2317a16ecbab0b7e1e34bf8840f16310ace2da82a1054a0a9c202868d0b6e08ec34b82b305ba2e8c16a80e917550b7634b8b67081a245c16a8c45189619445a842d59196221433d84b50d6202a4188939485a316fc8bc89c8854f16dc62482a7080a1a3411d86970cf612ec48b888511965e341889395015212d4159c49327310a9e2db8c4918b608ec63d8aef18d608ec33d8b01080a1a341538c7f23d6245c465976118f90a9e0978a4c854b16d45fd8bf7054e0a9415985b704761a5c1688c010e22454c5fa42d1a74e186c5fa897914a10af651e97f114850a9e15082a50566101434685b704761a5c153812f18010ace2db823b0d2e181c24a916322ca229cb718c22825f174c09742a78a0617a4388921d22a62454489898713122d345c591dd06720cec9c597450b390a962df8bfc85430a8460282a116c216d411d8697080a1a3419b8e9f190616fc15284950cf603a444288cb096a5e345ba80a906220b7414589910d8a1afc02242a58b6e314a150c5b505421ca43c08248849f245c46594c5049d0a8639484e904761c2439486971d3e4c74bd785bf0b6e187a148c5b717e908ee11d8c8c84ff0b5c16c84cd017602dc14b820f00aa020c21b42699c8e15dc63442679f0202447a14263850e0102028c051205909865238a51149a) (ReplayFast.packedGroup 6 0x1bec1dc8715067a22dc27f87ce80030144110823b003a16d42db808100da177445788ad23ba44bc04280010d2e00848fc97bf0d824aec5e54001810a08ec00a85b70b6a00740288221010201b42ee88af23ba22c445e80010bb2598c02f80528147316c46f8cde80bf0054028821704421a34bc5801d0b6a1d8c39b83b909fe017c95d906a810b1a3411d80150b6e16d4bc5801d080a0144110808100da177445888cb042e08c43b186050c0e1d241d88ccb002e19dcbb08cd0802f268c23186a3147e005c0f09394810331740588c7b092a5f54042406d802a1a342da801d00021764b318051042e5e2c2db823b0ec61ec439b83b909fe01b405880a30cf631ec24a91a9257501b600e85b50b6e08ec040805f0ace31acbf88c6e80bf08ec33d80150462088400e85b50b6e0e3c202876318b64aec89e91fd015222b42f081f90386042c0b7801b013a09a2000c68d002a5e2c00e87b10d1a0054bc5916100a2085c015801d0b6a16dc1c7834d0476101415487630e921cdc1d883b90752017c00086b70176028c0368fc5224a3fc484a89a10fda21ecad691168147317405180b081771a3400a978b0e92014401584050e6e085c3b183b905520d341c785b70762017c00086b7134656041d49161221a443c7f59107211601b429886031a15000600a8231003a1a343b184dd0902137c26a84330576000409981168147110c0518d228163181c66140a388861254042cd392f8e3422036c0150b6e014410b868d2f161d8c1dc958109fe0ec4202838f0e6e0ea43948231003a16d411d80810cf601b47dc8085257644f48fe80a9115a17840fc810b00365994b86809d1f6d021662d856708863402036c5b7003a02042da806d18b6159c6354081988a181c2b38cb480db054c27f801d002a16d41c7834d0476101415487630cf6125495d913d114e47f40548885115a12c42f0851908f207e4070810b2892006c28888992cca5c3404e84330afe3f9c29890f680bf1d8c1d4876b1f7e43a47f695971341014600a840506fe0fcc1a1801b002a014c1d8868d080a0dfc1a1807907e600ac00e85b7069a0aa4b328255013a017c02885cf04fd01463b590df210a0144833405f803a014c00a8079080a0dfc04e834300560954b3283b107e616dc154813f00da5164a37805e80db0054202837f07e6014c1d8813f003a01e404e834300560954b32868d0dce0aa416b82d9099a083c338805f9f6a3f9486f908502fa419a029c015003a2412015c01d0d1a0054bc58405046600ac1bb83af0f6100ae00a85b70d1a0214119840501020074bc5838f037a049c16f82d71d32083c14294bf0f621d542298a130b15007600a868d080a08dc00e802b00da599c74f85b70e4a1624bc587910f2a1b6c31a8053052a4e44183832501460decae084fd00bd028e093806a80a7101411b801d0476005401586db0c6a1a3439285892f161e4c3ca821500a60dec0d381b32a3e07c44358d4b12b243fa029c68d002a101411b8e9f042a08ec2db816d003a18d403693f12b8213f4029402b803a005420282370d1a00ac036c25d22d60a5416c90432612158202fc7b70912446a029c05f0af209142a4402b802a599c0158405046e1d8c03680b100a65ccc52440538ec61a3411d80152f16101411b838f003a1a9c02985b72cce028c2da802b00da4e6430280b118b61254126867b0b123a7c10a952b083a048c31a8cf7017613cc88f911b03a6176c82340bb99ee18d420e875f0b123a7c3b18ec3075202ec06684fd2b82034c08885bd028a151466c817919b902ee31a85892c52120427e93f1025501b61c796cb1f1a01ac3f8811500d902c634680150b6e101411b87632cce1a9c02980a30b1200ac00e82152f160aa49cc824d016202ecb9980eb01ae256413340d781ae4fc42d640bb8d4e3a7c1c7952b083a5f4c279812303ca0334ad581d30c6a042c0e1820f08660abc09740b18d4e1a343b19399047600542db8405046e599c02980a3005600741c785b5042a3b0c05880bb010a18d4b3380a31d3e0e3c1d4816d077604be3db858902571224088d0dd212e0e347f940d38af2352c2448699135902ee37386a71d3e4acca5185bb0bae05b451b845b057902c63468763049a0a2c11d80150b6e101411b86050cf6162400e8e9f0b6a08540ac843709fa5864a37863d0f42070c0b785791a9613a42448699092a140c7638f2081471a9c2e8808302b234cc2518a1308ce5eda029c29b094e0932015c01500560b0c0de81ab036e02a4b338405046e007411d8635002a1a342da834d05521dac3b18d4b0146014c353824c81473f0482390eb2016053c1f74053af1616dc1c7876305b601ac156973704c100ae3468015037a02dc05d80a9003a101411b978b0b6e08ec1bf81df06ee1b9cae0805300560c4494891b500821aa49c884930862157c302867b096a221c47087b70d6500ae34680152f16101411b81bd06ee014c11d801d22e216dcae091f3036e3a7c2da8215069a0aa416c828b052a00ac557876b00be01446a5906e80bf352c8484051a7da205c431402bab8247cc8b880a90b761e6c01586050cf6175c51b877d110500ae2ea886b152243e200ec405046e005439186a1003a5b3430c84852cba58fcbeb9712803b1a843918015080a08dc346801d00564cfcb3b825505ae))) (q (ReplayFast.packedGroup 6 0x14c09e83110052069cb3085b5003a3a7c028978d088e232c24a80e8803b005402f822100fe02040008127080a1a340de8053027a00a401885b708a20db40158255034e59840d98129003a16d41a6823b0e520274b32945928de42ac53880991e6e3dec81b90cd210a43d401a804704ca50b48cc409980a202ea03fc0150002049c202868d037a014c09e85b708a2069cb30801d013a5994a2c946f21ea3274c068c6880a7005402f82210002069cb30801d0b6a16dc202807f00a6026404e96650516192ca2c946f0156304c1498b248157191c80190df078630746199053187d026603f80150d1a101400081bd0052069cb30811b003a16d42db823b002e1c8438f809880ff000400a805f06ce08843468405037a00a40d39661024e00742da85b7071e08ec3b186970102142412387070e4e1c8474f806d0cf6014403f84e3088e0c4424a97af0c9603a4676828b14d501b662289d701464c7409686ef00d9028e5de8cc7181e0cf4066407f844219ec028804f00db16fc223405f8d1a101400a8001037a00a4094978b0ec60b5c00b86db0db252fc1dc96a680530a5cb5d4017802a1a3400081a72cc2049c0de8129023600ac00e85b52f1616dc11d84050ec601ac00b805f005201b4145866700fe02640408221014610cc22f82af0c72162c21187b081470b5c055946f0145020605b80808157516416b407f8052284c23384532e725cac03f80e70cdd026604c8c5d0162349c0558d38814729c4101409981323114a7480a2813302645398c1d18665fc461f40998cf649d43b0809901a62f240558bda813334b468b8d4901322cf2069c33d0ec2034c62d8d070df6110c38b852081a71d8433d8495015633e459686950c3a0eda055d6e3111a2a82051cc45177e332c65e8c1319a22c9437d833d0ebe1874055406d802a1a3400081bd003a16d42db823b080a1d8c32582df049a0c4411083d90d26020c04080b7047e19ecbc688d923ba028c0368d2d198a458a05bc0150d1a00040d39661003a16d42db823b080a181c06980b681030004a8f80150366069c00e85b50b6e08ec04096650b7607c41a5405f8d1a0054000812700d6069c0de802b080a00c409e97a52c0d005e06b820f0249000600e868d002a16d42db823b080a00043f884af06ee0dec11082310db6005c02f86970c0e02dc0698c5d01022ff49e1834b13e222dc00d89b5225e062c08f80d78d462b6a069c67b01a62bbc9e19053116e2f2c60f912f16cd034e34b8c5b092a45940748c1519c20b5459340b78c0e1a5c6628081016e316c41b8cd8816f1a5c5778d012f622f3202fc017003a16d42db823f00be34b46798d391a2e33143c288de80bf08ec00a85b70b6a0074202800106ee088400b823f0cf612bc02f806d18d1005e00a840500020ddc11887f1003a16dc00b80b7177e035c38c80d281af00542db8017188a16d400e80b7197a140c3af840500020ddc66586fb047619dc2f3837b066608c411087f10f9e22dc7b1861d01a7021466840b78b6e005c62580150b6e005c62285b5080a08ec00087f1095e0dec1bb8231016e0ccc1108ba3019b1bec33b875d0e2a0b4c6058b67122e22f47b185ff0c3618749d381f6816f1b6c52e81990ba626d44de4017802a1014000837704620dec25787f104761a342da85b7002e1a5c05b80cd01a6316c06b8c1681a708ec00a85b70b6a1a3420280010fe212bc1bd83770462005c34b80b7019a034c5d08bd501af125407482d50209034e11d80150b6e16d420280010fe20dec1bb8231002e1a5c05b80cd0e2a5ebc63e40cd8db631745ee8d230e2a454c52785bb136a06644de40b78476005c00a840500020ddc1188221095e1fc434685b500a231745fe93c313e222dc89791eb16ce2f7c042c01b2ebd01462f386970cf6014462d849501d2221446589912de25e3414593d280a31a5c33d86fb2786110c82985fb116e22fc43a861d225e221c46d84b32f1a02a418880b7272a3e2c114846b0a52470200bc01d18d208ec20280150b6a00740008377190e19ec11080d2800308ec00a868d2f1600742da8051044208c410b8001010a005c0668c69190e19ec069d0531939033600e868d002a5e2c06687b0816f00a401280b70279033611d86970d1a0054bc585b5080a1d8c1dc84ff0106142428580b7027a0c4405d978d11b6236446b887523ba44bc9328c5b17f64f0c5b38bd4817726d4527401784760054346978b003a01440008085042e08c41108405005616d42db838f0ec6311400b875d017613fc04185090a1602dc09e87b1076203345dd8c0d197e1c5431840cd89561d7462280cd1772302c3188cb6819b02dc2df9209122647740f6859d02de124c0e19607241606c41709458817731141cc824707721c1c74f80bb17e22ef46078b91198d02ee22389cb1975021614c92eb031208343d840178b6e007462b4001803a16d42db8001002e181c65a85f10161005e11d80150b6a00740288001198a19dc1a596630442005c02f806d18b616f466f406da9d2414c00285671a0d017e2f38c5d186e2f946888cff27861bec3b0871b067a5aaa00bc0150b6a007434680010696598c0288cc5042e08c4110840504765e2c3b186970c22017c62e8e9f13e24f0c3a483b1116e005c897811e80bf1d742f385c10b7e316c1168bcb2786) (q (ReplayFast.packedGroup 6 0x1deadb9001004e40d47bc808f01163ecc0a7807713e6438433990a5041643b203bd5b720023de40b0807721c207a44b6402d805a026605290e4805b00b4ada90ec8117009ca8f4077811e40d4865815512c619cc17590a521da01dc841402d804e547c8778475206a013401380ab1f6600b4487900101fe27cc927974f206a02ac8778157004e243c80081fd100e4964870808b03ce3de451690ed00fe4292045c02729d900b67d98037206a43bc0ab802d2e9e497c040d0cb04d6022a016d035006e055c92f90cb206a055c10283a31a31009e81a80ab0a4a151c2a990e50152009c01680811e69022e04c9064810b130c8764081a1de11d4026903502ae43b404084e100ca3de425684c32bfe438cba787d510e20212040d0ed09c2022a032d0cb1f6600dc87786b901ee43ccbba82732772469cba7402d804e432c0548fb3006e151c877855321ca11d4026903502ae02ac87684e11ef2132c0d590010b2e429435c90f32c121f849fd40279d22174c0a0838f00ca057c0548fb30a8e43bc2a990e508ea013481a80ab21da03c40da84cb035643cc80080ff004e007c1388d3725ee5d3c0168d14804f057c07881b521e63ecc03f80272e9e0a94832406582be02a47d9854721de154c8728475009a40d40ab8525015602040ee81e903ce40048708f790d9e03fc33990ed214a01fc0bf90e32e9e43cc03287cb0c5a57a2040c081015315542a7903501563a4405780a9029606f42a785551d2240d4055854721de02bc054815b02ae07740f481e7200243847bc90ed0d9e19cc4a690a5048e05fc07b81eb06c61d3caa940af9d2200e4056d06507b2467a055c0dd21da13847bc40a982b6432c2a390ef0aa6439423a804d206a055c2cb90ed214a05fc90b827321e5029626d90ec81173de481a90cb011602a400f815501ca07ec4b1880905c60b9c9289083015a513428b40a388ea176c87284db21e101660db80a3003e137c87284e121e240d407280f921de176c23a80588147502474880a2812f3a4407280dd21da42947bc80972812028e15f82cf05b5025e26590ec8023046c86581551d220d34949801121c200f43f988070c2a043406c80e501ba3cd487690a51ef20b1c04b82fd05e20e72008c2e302aa0044841838d04ca51ac405861501ca037485280c11ef10046171951905e60aa4008801e813b40d48658155006e1f2440581610c2a3f8a04cd0cb1d22099413782732106429487982f7005a56ca048c1d3038e438480083910d3a208c491408d83663eca012c99b087209f474880f3039243bc0468fb32e9e009486581690dae439430582ad1fc614c40d783b2811b058c0bf90ec804b0e64012802d042609f40d48238810b10a4239844480df09f4037407f850601fa040c15f246e070a03fc48701ee010203bc27703a901ce0e280a480db242448b81952411017e0cb813680a346fc4ad8786808f1a9c1b0403580022b62018c047006200d41a48c08808f011c02f8052808f017c0188c0919621d7c6348a7d0a062d9401a80472282241c48488bd00a25f9430d8bb714ca5cba028c72f27962fba023c76906422b62018cb65195601441df8c6914fa00d4256805f24d62b6419b85030bce1d7c02391570f9e530c018882b105a2104484878925ae0e2c5f94031808e455ca6185030bce0cdc3af87cf051e089433b8b2b00e6355401887d910d2104c1c589ff1961011e14782250cee0cdc45b8829107e1dd470193a31aaa0d7450d86270c520474023405f8b6e00d2029c7af013501460008cb116ca32ac634867f066e0f9c53e876f1202179c4838b8b0e0e242c3e0890d006a296c029915707ce37bc19b867f017a000415484ad0bce1d7c4ed8b23052623bcbc09061081205c40b985992302324c02f805104460844b6c85ed194a186c5f1405f8fa202cc7a5805b8ba6452c63c4053806a296c05e800105521ebc19080d51b0602446d1403598d200d402980011961014e5e38c5680a3125c24c87b4808f0a3c1f28337044a1a0c28186fd0f921f540238031057220ac4148841096e455c1ac94c30e560e2c5154031806202ba023c28f07ca0cdc11286830dfa27644218173015d00c61f2808d093200c201acc5718d21a0401a8ad9044a414a01acb77006a2dac53e80be806b2dac5bb8b8914fa110c24a856716fa067430d93a7172e18745cd40318a060a3c19b83cd10ba22a42d1401d98c6000400e8c5e80570ca400f8a85158d007600e802998d2015c524401d98b631742df801d122e00c200ecc5d18b600740148ac714921874630871f0d2e19dc3b188cb006a3114345804716220a3418986a300561b22023c29f031e1054352829d00b6093201ac8cb110a19dc2f3849513225e3415584b4806347e45d2402b87fa5bf429d40298b7e19dc01588db11ae21d489792092fd65efc38384090052068c62c402b8d2e53143578c450d162b1c189849b07022c42014cac727462d4a00ec69718ca1db4312824e8037005c03b8d24802f16fc52740158c36032a000c68d080a005400081bd0052049c00d868d080a005400081bd0052017c110807f010200743908016803b00542db801d188a017c110807f01021a342028001037a00a40d39661024e16d411d8e9f01461c24042806c803b005402f822100fe020411d86970002049c202868d037a) (ReplayFast.packedGroup 6 0x296c2ec87b1020501265278a4d149616f40248a5b0e264ccc02640498936293c5268a4b0b7a159c3538049265e2962024c7690d1644042d783d30499010652a80411492296c51d8049149a28c45b389130f7e5dcc2d88a588093296c5278049009b16dc52c404994761bdc8818a308083292402085b70b66293452c9773120e1bdc51d87610a06126c2e895dd0032294cbf18a30808316dc5278a4b14b25dcc48587c10b6629342de914a807f34c40188d4c807b01ac1c0403b88fa57a201ccc9d190e31a492e8c56806f1c4c2828d4312021dcc320864522c900b61948094804f101ca05800c804b300c1628caa80334e9c8f4827b08da032435184f70606095439391c700f64db2009c75f0d9500463af82d2801f1c845ec400da1da004400690ef001e3f8c0098fb3003200dc00690ef001e3f8c2988025001a43bc0098fb32e9e14642619158803343c449085db206a03d401d926680230034877801121ca11d40098fb3003200940078fe301fa23e2008c00d002600640088025801e3f8c00992671f65006600690ef001e3f8c490853101310046898974e801b43b40078fe300263ecc0a3800d200200440fc81c3099601640524011891a0034800800f1fc6004c7d980fd028e40d40b581b71e6a164c00c852502621fe43f18025002243840e98f7901b64fea012d4b520690046394848d01ea05ac02a800f1fc6004c7d981470022082c61581e31c8a007c8419065196602447bc401184be003c7f180131f66051c865803d0712574a006c1a1001a14940078fe300263ecc07e814702621fcc403903503564dbc79a400d8b12003438092c522ba566a006c00d002203d408c4011a06a02ac2468b332196003c7f180131f6603f499586152526004440387f324d20e34a269082801b06ac79a90f10342009c872842b21c606ac79a903501c212340098fb3001e3f8c748884b0b1218bc5998729219600b48798025001a4f5c16084dd003e0d3494982bb047900b686580131f66003c7f1804908f609cc04e4027a06a003c7f180131f6603f429a95390fe6201c9b74013836640d40098027034e40040de8f3521de43b40078fe3005a14c401bc4db21c900b6070800f04b63f8a013c167006e40d40078fe3034e4004009816700fa439429285f50fea1fe40de925110f63cd443084ad2e5629b48714013a06a003c7f190f10026176c87690ef091a069c0b3858b200214941f885f5037a3de43fa8f3524a2218425680f8802740d48788013001e3f8c0d39001037a3cd40708d97128a149487281672c5a43b2012c00f1fc6163c8be80ec8027003c49090ef206a003c7f1814900c217d40d39000801f003ca8f80391f66004c81a802d21de055c0138025007e3de477d87dd249d00fe0099035004a009c7d980391c4e4004007810f03b2050a01cc01300d240d2013c013206a009c87885db21de00b6876848d001e00b2012c00f002640d401390f10082003c012803e806f162c24690ec804b004c81a81570aca003c01390f10a72547cba7913121ca11d42958581112e21dc22b84270049003e0099035004e43c4748803721de176c00790e50aae154401c804d0a725d3c8cf8c8f020e0e3c1578752809b009c8788013206a00dc87785db18b900e6042800f08fe4392007c013206a00dc8778157004e43c42ed852508ea08ac44b889910ee4944536845721c6109c00790ed090e113481a84ad098e20bc79a40378a9643942a0854d02c214940099035004e00dc03190ed091a164c01c8069009a11dc23990f321c61d0426184c50efe16e40c197e0809b01340b08013206a0194879874d02fe432c2cb801e80cb12340268161002640d474880652196019c1058fb3003e09c480b406981c2025c79a406584e60134009903500d2165c44090a508ba03dc85b8603210500e600990ed091a4bf49f48a0b038500de7488037007202b47d9406382c2004c81a8e9102aa053c86580671f6501062ed803fa1da43bc246802d82c2162a012d42921d9004e876801321de03d401f9001046a06cc7d9803b02a603fc09087eb005a07340128f78807f071411a403b861a5d3a012c7e12b95004e01290ed002604e4a5a4013a1da12346c68073200200942a6854b0a4a057409d81cd039e43840468f79011e03d424690e5023600ec00f82e901be031400987e108ee1fac87982070502432caa890648077439414181c9252242dc0378617219643cc8419293070e2d22009c0371ef2023c12f804d0186018c3f080130f9205448658287050609e48798ab9104e420a012c15d027e4d845729001036e3cd40838fb302ba3a440e6805d1ef2036c9fd87e1004a432c09a87450e7610fa012c0370732054401287c908e2162a012d0cb04ca09bc139826b0102420c85290f320ca00948714027804e074411a90ec805b06dc79a4027a06a02ac013802d00ee43bc87680a300ca243c4f9900121c213840af815700ba3de40478673214a0a0c03f80f702fe010487190f3090200ec0458ccd0fc200fc3b3908304da419435b83ba81170b8c175963b2105019681a807721de055c045900100ca079c052c3a71ef101960459001219640d4016807721da43bc0518157004e02acb398fb3038600dc27084cb00ba165c85280650d72159c87982730f95022e01381dd23f501de03b81e712d9)))) (q (q (ReplayFast.packedGroup 6 0x1f40018075000a000c00085b5159a2b2c2df85b7158a2b4c00097f1159d001601a8003800a000c0008028800b000c6318003000a1a5c33e875d0b6a16dc62d8c45092a03a444288cb2de25e341558068800b3174001c5b7002e004c00185b509d1000e0018013002e347400885b518d631246418689263a00143938c7f0e163202002c5b518920d04201838f063a021c27f8c7d034e00141108078802316d40088b56802f004c2da8c810026005c00185b518d631245fd85b51d0a321c00e89171196531430d93a718fe01fc63e401d8b6a3a1425d8c86802f004c00b8001021216d43d48066802f004c2da8c87009a2932009c0310072004c00b801d004a32ba01cc0390026005c00e8025092a011c6528cab01f63272023c01d071e004c00187a90e3a5e2c32c92cf0b7637c463787a92f16196476c8018807300e40098017003a0094001804718f2000c0098017003a00e40238025193a1254b8c891a808f1c7c1c787a9267616ec6f88c6f0142006201cc013002e00740128031195d00960018039004a100c0308ca6804b00e42819265115224642df878d161a1c7c01240398a06499445489190b7e5fc48fc8bac804b31cc20487810346009200ec011002e00740098b5b0b7e2a7200ec081002e004c001801116aa01ec5ad97251d0a2d8200bc05f0026000c63683fb17563a7c2018c8d092a324c34b8715002e2ff400e9643122e2d9a00ec5e71911005e390819f02ee060420480170f99004e01c8c57003a2fd41478c510cfa314462685e70df6004c5d140398072000c7428c46807311a400ec01116a2000c623801d0072315c00e80c707fa0184629403986820e3c1fe80c700021c94b9d837d02ee021c03883291caa018c0c481a7008e020c507822f2bce0eec761801f0f3642d200ec003188e00445a880158092067a001c5b5000631ec2db8c4b092a323400a97c7192500561fd800380061d7c2db80010b6a0054631801d158e317c6228bf711be125414788a71a7a1a5c0144015800616f42db85250b6a159c018823f007249745778c96800716dc29285b518b631242b3850119022bbc643800318fa5c741e28015190502060088b5e80d334f462f405f80222d6202bc05f2eb501162998c8680230044018c00100ae0062008c01900620964018800100d200440428031806200440008045158e318c1f29457174901160188011000201145668c8d07ca1a5c31d4045802200c4046808b07ca16fc28186ff066e020410d8045193d023604583e50b7e140c37f833728ae086c5d78045866e16fc1f28101008a2eb404681cb15f9022e37f8001011500c61a6803080230d34008807b8b6a01ce0188c8680230044644801100e616fc047407380f6013600085b507fa0604b7f85b719022ea40c38a9318921a5c38a816480230004008804d0b6a2b2c04a8ba8809b0044bc4807b0dfa00042da83fd030201ccb7f88fd190201045d4975f162a22d463f4011800200442df85c3159a2ff463683fd030201ccb7f8bab2ebe2c5c4508c8d191627bc146841105d9004604c8225002201345fe4011813200445fb82252faa0a42008c099044a165437e8091003a0cd438a8010813316540008ac30b6e007456297f115a5025e2e98bf8812b1c54341807b000216d41fe81812dfe3204549804e812316545ce85b7003a5f545d1408f97fe16d41fe81812dfe16dc63e8bad003a2c642458c4c811b25ac5d8896f056a2e9a045d103157501362da85b7009a0072042c3e5279a16d4a2b8ba88017002c3094081881a593489f88b280ff18748e194bd0095011600c804500fb000402b407b8b6a2fea03bd71b00ad01d60008ac6808b01d4a7985b50e520c2c18085bf008a092203ad4f30b6a00643798729069a0ff400e8e9f2dfa4c7403a85bf008901d63948b150ea229a42f24073830244e2037cac306262c22034c5b51595011638486f317e24c74008834f008a19340bd403180623272033c3291526007a032c0cf0169018e1fa819b068228a2030d31d0de21c242df80110a062fc41998d4307320dec44496e0808b1bcc384875d0b7e140c3b68a9b0d8a1b1c0224059acc60d2202acb2323d6015458d8b170b8216fc58989af16290156bf58b1c809b322462597d518f501260c08018808f0d041c78379146a087c0c480828083132463585bf18f10066527804114b200645238a490092159c525804714a22f1c8438a4c809329240208a590032291c0238a51178e354c52689af1495011e524804114b22954bb98909119600645238a53265a33c2020c5b5149a011c52d804114a9011e5278a510032291c52480470f522954b928a56808f293c5288001143a00645238a49008e22fc8e1832d145e5e2c2da8a550cb22934bf8914d0d69011e00c8a471492223c96892c31495010600c8a471492005cbf88a50803316cc0208a490092013402a849b0ba23a14aee80472a8e29642048019143a289452a8a310dee294c0ba937680ab293452d8a4f0b6e2964bda8715146101360248a49149a140c527804114ae33f40268a5b002e1c245c7404d94ae295424d85d12bba006402395470812294c50e8a25106228c2024ca49149a140c52780411496159c2de8a550092295c2c486f10e1a013451885b714b25dcc1b992d50402294c44888f300e9013652b8a4b149e) (q (ReplayFast.packedGroup 6 0x16fc01680310f1a00d42e980591da64414190841e802301ac012801b00210096018802500520134384803b122a22ec91483dd0c364e9c030403b903600ae013809d2285006e0268e9f004a00c42b485250de201f42e097bf0b1224544898ecb112622ec3df80910035003601584ad005a16cc006806d154a232c01e804300760a248078c5b034201bc989403b805a3f1c07f808f1f8e449c2618243262600ea021d127037a069c0d98f4b201e412c4308157289500f62b2800d0d2e00ac01e8c59019231843888020807b159433c932310910036016803d001a16cc33c8c8718d2140c37b977325aa469424d8907115e05bc44580430aca177c28f81f90236070c05e84d101360e0400b40438b66321c6349773120247f4899864d25aa236433c91a513b612b401691270ae215d402181bd03663d2c82589390d5a09c43584043805a4c4c261808e807b00b425681c1037206fc0d68112805700ac2928679095a00b4047803d0986132c89386df22223d2c2b3856f0ad631a42fe80430e265f1c02786f5092e038c158947523d900f62b2802b0bba22bc45692d5225e5ef4634402b8b66321c4bb8c5a803f01dc016803d06520004015801f0b7e023400c804906262a3201ec077007a003c01a403d91ee01dc6348bc7193900d6002805518ae001403c80710d2e19e40448019030200d403d8409226e0634ba581a50b7601d446a8c46806b00d4038869700f21e04016803d0106019c62497ad188900f63c0802d006a006403880890cf21a5c03c96fd2ef25b041f1874329f6021438a8713062218dc9738bbd0132311a01ac079003206043c0802d0102102489b82a3006a020c0c7803c810300640408c4481070ca404140898dee311203dc07b188902163c0802d00f2007c8dd86428107190c00f407b80f60064040c5bb00e21bdc03c8081189207d41f1964b1745020603886f70b7e52e45dd407b811a01c203ccba317ea10340388c450dee52e4002407596a2426c038406f89861cc2035c0770105019e2049235144d018e049807a80bf001c0094023805a0032003c01900aa001c011805f00ce00b40314067805a012419486790812026c00f83131576540c48987bf109200aa031c32900de007a02fc023000e01542048019082a30245ce85f917ed015e5fe8bf712ee2fe2011c0070032008c20a805e80470154001400780aa10240038023009a1a5c02b8abb2a06245c4658a090d61015e34b867d0d62235c897950300d1008e02a8019000e000c204802300ae060c02ec0d50d561734a8d97bb094a299c8e78b311d86143c1e740578052013401880270f1a01c2011c055005a006400380030812035402e80750b660efc1a6831b063200a402680790062020403480270d2e1c54a81833d0b7e008c48a884500ae4f8a003c055000e2b6402a80070812029c19e8bb6800f1a5c20480070cf2102455d950312261efc4248ac68047140c2b8802280af46640444055805e0062029c6f72ee64c94621404980925c24024805303b62c52029c077164600140318af90302012489b8aa707d61a5c57e87150b1a2c5a024c077000a102402a89130f7e018c33c8849162100fe27084fb09f242dc187403385ea45f4b18401b80d25dcc5d2400f80a60d22005c6db001500166318019003632046468005001e012437b82cd1955006e4528c7300360014655401b991a012437b85c10e264cdc8a5400f801e0f8c00c8c03003607bc640401b8092021465581931919003e042803302de012437b802d0ee20034483890100ae300c007802d0142012464686f707f203bc033400f991a00fc2dd801b04825bec98886d50db61b9c34d802d00921bdc3ad8d3117de306c5cd85032796027c0078c9f0aba1d3c1648b4f04c500fe89780192df600fc9888347031e10543b4921d193e1a948dd887f039601ac13b83ad0c6e5f2c09f8c2880af27dc60180490dee1dc4480912f005a003405180570031028e00c80a103b610249ce88b3160d00ce01989f7003202140168c03032e173480740a187f20002042c0050031015e2e68056806732040508049191a00cc52287e5120247f4a41938b14ee551c00d4033809200cc64686f701461da43b8890123fa4e2cb4a85bb0b7e124c0428cd52376474c43f832112e9028e0248c8d0dee1dc448091fd29064e2c61285bf2e2a3102050c0191902012464686f701421dc448091fd271616fc0028c40814300e402c8049191a1bdc3b8890123fa4e2c2df80050001027600c8183004d026633c83e3013e003c3ab86eb0c362bfc8e585128037006c54f409580620044577802881231c243ae85012e1e5a7c1c288e4811f00b4890405386824d04029970c811b089cbb9408b89f24afa044d5f7072900de2e1803680ef01dc00c40878c3a33c48e5835a80a70d8417d920080030004029402f800200ba042c0010171020e000887c8103000441c407f8002492203ec0010f6501ee0008c9a80f300044e8407580022b5a038c00118a901a60008bb480c7000459040618002328a02fc001180d01360008cb080930004654404780022d8a01cc0010b7100d6000869080630004633402d80021eba014c0011921009e0008c84804b0004656401d800210ba00bc0010afa32c2009c001004d00460008c76800b0004044400380021ebc01640018032) (ReplayFast.packedGroup 4 0x165401780110006007463485c9006e00342e98c588037006c012cc5d003200bc64980030cf22124480912f16ce2eaa00dc019005e1654008800300365dcc48488cb004200942dd8041004e13e427d8caf005e00b401480c9194a012c64e4029841201ca013c595005e009402085bb00065dcc48488bd0dee004434780bd0936134c99e8439194a52ac64e402580065dcc48587c1002200bc02d800c8043000c37b8019005e0044bab85bf220600342e98ba6803700bc008800318d216fc00685d318b2034444a40118072004401a800300aa31a4bb989071116006c65280871939006e6348c93135e31e49688c9c8023000c34b80350cf2004462e899d1332009462c83a50e2617045818917009e00840ab88cb0ad6531413894c0802300940018035261e24048978697003200444bb871300a247044f88056802300d400c818300061bdc5d3805d131e2c4a001c055009a0254014800300aa01342df802a8007006c02a8003003222940138029005a01a4008805f0ba64412008c055009a00440188ef70ca205bc0cf80468007000c0154025914a0062001c055009a1a5c00187870e2a01a2001c9150812006c02a804d0eba000c018850300d201fc38a93c900c6011a00dc055009a006400d8409246a01fa00dc029003222940138055009a))) (q (ReplayFast.packedGroup 3 0x4c00c8181002a000c2a18721001a00240089773120244bc5d594b923e2102402482a32dfa019404f80e6802b004c00a80091d3d004e001800d001231b4bab8c5c801b01dc64980098022000c00c800900b2060400f8065237621fc06a86ab053e4eec0c78415093618dc13b97cb03e62bb4005803f0ba600ca004c019000200440018009005e30242df94fd012e0032004c0030dee2fda000c019005e0efc2ca80030cf200b400d8013069a009400e977300422424480890b15b2005c000882d23fa1f041478023001231e40208053245a520c15b951280131aac06a802f005a00442e9800901161c141048cae803b) (q (ReplayFast.packedGroup 2 0x442d98009001a0064003818100ee000400880030cf2321c565869717521c541b78b570df2450499489090ea222f403293bb031e31f439793a318fe186c352800a800f001cb84400d801201dc0078010801300442d98055000201140008055190e000c62d86f709710006004800117fa002474f800918ba) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38385 : (runProg 6 (evenMask 217) (s38385,get4 s38385 0) p38385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h40 h64 h78 h91 h96 h103 h106 h110 h112 h114 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38385 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3443,(R Z7361 u64 64),(R u1 Z4 1)⟩,⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4651 u112 112) u114 114),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1544,(R (R Z5516 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2613,Z6294,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z171 68),Z3651,(R Z7587 u64 64),(R u68 Z171 68)⟩,⟨(R u68 Z1012 68),(R (R Z5032 u15 15) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),Z6534,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3873,(R Z7790 u64 64),(R u1 Z395 1)⟩,⟨Z1169,(R Z5214 u91 91),Z1169,Z1169⟩,⟨(R u57 Z2086 57),(R Z5790 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2973 121),(R Z6763 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4370 u32 32) u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1340,(R Z5391 u114 114),Z1340,Z1340⟩,⟨Z2267,(R Z6026 u64 64),Z2267,Z2267⟩,⟨Z3211,(R Z7022 u40 40),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3501,(R Z7422 u64 64),(R u65 Z26 65)⟩,⟨Z864,(R (R Z4911 u15 15) u106 106),Z864,Z864⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5552 u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2669,Z6358,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z214 65),Z3733,Z7641,(R u65 Z214 65)⟩,⟨(R u117 Z1065 117),(R Z5054 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1907 117),(R (R Z5644 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2843 117),(R Z6606 u40 40),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3963,(R (R Z7841 u40 40) u64 64),(R Z462 u14 14)⟩,⟨(R Z1208 u32 32),(R (R Z5245 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2161 u46 46),Z5814,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3028 121),Z6820,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z4434 u32 32) u96 96),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1404,(R (R Z5425 u91 91) u114 114),Z1404,Z1404⟩,⟨(R Z2319 u46 46),(R Z6098 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3259,(R Z7089 u40 40),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3566,(R Z7468 u40 40),(R u68 (R u65 Z64 65) 68)⟩,⟨Z924,(R Z4971 u15 15),Z924,Z924⟩,⟨Z1726,(R Z5583 u120 120),Z1726,Z1726⟩,⟨(R u53 Z2721 53),Z6422,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z281,Z3784,(R Z7681 u64 64),Z281⟩,⟨Z1107,(R Z5094 u91 91),Z1107,Z1107⟩,⟨(R u110 Z1959 110),(R Z5688 u112 112),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u57 Z2921 57),(R (R Z6672 u40 40) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4220,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u121 Z1268 121),Z5304,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,(R (R Z5848 u112 112) u120 120),Z2219,Z2219⟩,⟨Z3092,(R Z6868 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z4452 u32 32) u96 96),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1450,(R (R Z5464 u91 91) u106 106),Z1450,Z1450⟩,⟨Z2407,Z6162,Z2407,Z2407⟩,⟨Z3337,(R Z7161 u40 40),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3598,(R Z7521 u64 64),(R u4 Z153 4)⟩,⟨(R u4 Z973 4),(R Z5001 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z1796 103),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2742 117),(R Z6489 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3831,(R Z7740 u64 64),(R u4 Z345 4)⟩,⟨Z1128,(R (R Z5150 u106 106) u112 112),Z1128,Z1128⟩,⟨(R u103 Z2012 103),(R (R Z5762 u106 106) u114 114),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u121 Z2941 121),(R Z6725 u40 40),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4308,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1316,(R (R Z5349 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2240,Z5958,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6945 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z746,Z4512,Z746,Z746⟩,⟨Z1499,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1499,Z1499⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6226,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3385,(R Z7242 u40 40),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3470,(R Z7385 u40 40),(R u1 Z11 1)⟩,⟨(R u78 Z786 78),(R (R Z4660 u112 112) u120 120),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1553,(R (R Z5520 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2646,Z6310,Z2646,Z2646⟩⟩,⟨⟨Z175,Z3707,(R Z7604 u64 64),Z175⟩,⟨Z1018,(R (R (R Z5038 u15 15) u112 112) u120 120),Z1018,Z1018⟩,⟨(R u68 Z1859 68),(R (R (R (R Z5632 u32 32) u96 96) u112 112) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),Z6550,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3877,(R Z7802 u64 64),(R u65 Z418 65)⟩,⟨Z1178,(R (R Z5222 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u121 Z2123 121),(R (R Z5796 u112 112) u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3000 57),Z6779,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4375,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1347,(R Z5402 u112 112),Z1347,Z1347⟩,⟨(R (R Z2289 u106 106) u112 112),Z6038,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R Z3233 u64 64),(R Z7036 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3527,(R Z7428 u40 40),(R u65 Z30 65)⟩,⟨Z887,(R (R Z4927 u15 15) u106 106),Z887,Z887⟩,⟨(R u1 Z1663 1),Z5558,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2679,Z6374,Z2679,Z2679⟩⟩,⟨⟨Z228,Z3739,Z7660,Z228⟩,⟨Z1076,(R (R Z5075 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u117 Z1914 117),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2847 117),(R Z6626 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4112 u15 15),(R Z7848 u64 64),(R u78 Z478 78)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5272 u106 106),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2193,(R Z5823 u114 114),Z2193,Z2193⟩,⟨Z3052,(R Z6828 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4438 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1418,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1418,Z1418⟩,⟨(R u110 Z2325 110),Z6110,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3291,(R Z7112 u40 40),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3579,(R (R Z7478 u40 40) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z940,(R (R (R (R Z4981 u15 15) u32 32) u96 96) u106 106),Z940,Z940⟩,⟨Z1736,(R (R Z5590 u32 32) u96 96),Z1736,Z1736⟩,⟨(R u53 Z2726 53),Z6442,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3792,(R Z7691 u40 40),(R (R Z307 u15 15) u39 39)⟩,⟨Z1115,(R (R Z5118 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u110 Z1964 110),(R Z5696 u114 114),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u57 Z2928 57),Z6682,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4256 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1280 121),(R Z5322 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,(R Z5856 u114 114),Z2223,Z2223⟩,⟨Z3096,Z6875,Z3096,Z3096⟩⟩,⟨⟨Z734,(R (R Z4457 u32 32) u96 96),Z734,Z734⟩,⟨Z1470,(R (R Z5472 u91 91) u106 106),Z1470,Z1470⟩,⟨Z2440,Z6174,Z2440,Z2440⟩,⟨Z3353,(R Z7172 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3611,(R Z7540 u40 40),(R u4 Z158 4)⟩,⟨(R u4 Z982 4),(R (R (R Z5015 u15 15) u106 106) u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1803 103),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2747 117),Z6494,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3839,(R Z7756 u40 40),(R u68 Z365 68)⟩,⟨Z1137,(R Z5158 u112 112),Z1137,Z1137⟩,⟨(R u103 Z2021 103),(R (R Z5771 u106 106) u112 112),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u121 Z2945 121),Z6733,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4314 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1325,(R Z5359 u120 120),Z1325,Z1325⟩,⟨Z2245,Z5974,Z2245,Z2245⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6961,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z750,(R (R Z4567 u106 106) u114 114),Z750,Z750⟩,⟨Z1509,(R (R Z5496 u91 91) u114 114),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6242,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3413,(R Z7264 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3486,Z7399,(R u1 Z15 1)⟩,⟨Z833,(R Z4676 u114 114),Z833,Z833⟩,⟨Z1571,Z5530,Z1571,Z1571⟩,⟨Z2659,(R Z6326 u40 40),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z192 1),Z3718,(R Z7621 u40 40),(R u1 Z192 1)⟩,⟨(R u53 Z1036 53),(R (R Z5042 u15 15) u114 114),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1864 68),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z6568 u64 64),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3881,(R Z7816 u64 64),(R u65 Z427 65)⟩,⟨Z1182,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1182,Z1182⟩,⟨(R Z2131 u106 106),(R Z5801 u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3010 57),(R Z6787 u40 40),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z638,(R (R Z4421 u32 32) u96 96),Z638,Z638⟩,⟨Z1358,(R Z5407 u114 114),Z1358,Z1358⟩,⟨(R Z2293 u112 112),Z6054,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3242,(R Z7062 u40 40),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R Z7443 u64 64),(R u65 Z34 65)⟩,⟨Z895,(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96),Z895,Z895⟩,⟨(R u65 Z1698 65),Z5564,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2700,Z6394,Z2700,Z2700⟩⟩,⟨⟨Z251,Z3761,Z7671,Z251⟩,⟨Z1090,(R Z5081 u112 112),Z1090,Z1090⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5652 u32 32) u96 96),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R Z2883 u40 40) u64 64),Z6646,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4138 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5282,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2198,(R Z5834 u120 120),Z2198,Z2198⟩,⟨(R Z3074 u64 64),Z6837,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z690 78),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1436,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1436,Z1436⟩,⟨(R u110 Z2382 110),Z6126,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7131 u40 40),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3585,Z7502,(R u68 (R u65 Z116 65) 68)⟩,⟨Z950,(R (R (R (R Z4985 u15 15) u32 32) u96 96) u114 114),Z950,Z950⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R (R Z5594 u32 32) u96 96) u120 120),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u53 Z2731 53),Z6454,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u103 Z322 103),Z3806,(R Z7706 u40 40),(R u103 Z322 103)⟩,⟨Z1119,(R (R Z5122 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u110 Z1970 110),Z5701,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u121 Z2932 121),(R Z6706 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4264 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1299,(R (R Z5340 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2230,(R Z5862 u114 114),Z2230,Z2230⟩,⟨Z3100,(R Z6900 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z738,(R (R Z4461 u32 32) u96 96),Z738,Z738⟩,⟨Z1474,(R (R Z5477 u91 91) u120 120),Z1474,Z1474⟩,⟨(R u103 Z2444 103),Z6190,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3372,Z7191,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3635,(R (R Z7556 u40 40) u64 64),(R u68 Z163 68)⟩,⟨(R u4 Z989 4),(R Z5021 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,(R (R Z5620 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u117 Z2751 117),Z6502,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3858,(R Z7767 u64 64),(R u68 Z373 68)⟩,⟨Z1158,(R Z5177 u112 112),Z1158,Z1158⟩,⟨(R u103 Z2026 103),(R (R Z5776 u106 106) u114 114),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2949 57),Z6740,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z618,(R (R (R Z4320 u32 32) u91 91) u96 96),Z618,Z618⟩,⟨Z1330,(R (R Z5376 u106 106) u114 114),Z1330,Z1330⟩,⟨Z2253,Z5990,Z2253,Z2253⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6976 u40 40),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z754,(R Z4599 u114 114),Z754,Z754⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5506 u91 91),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6262,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3420,Z7284,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,Z7412,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4698,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1595,(R (R Z5547 u106 106) u120 120),Z1595,Z1595⟩,⟨Z2665,(R Z6346 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z207 65),Z3726,(R Z7626 u64 64),(R u65 Z207 65)⟩,⟨(R u117 Z1058 117),(R Z5048 u15 15),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1891 53),(R (R (R Z5640 u32 32) u96 96) u114 114),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2810 53),Z6594,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z436,Z3885,(R Z7832 u64 64),Z436⟩,⟨Z1195,(R (R (R Z5241 u32 32) u96 96) u114 114),Z1195,Z1195⟩,⟨Z2151,Z5808,Z2151,Z2151⟩,⟨(R u57 Z3014 57),(R Z6805 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z651,(R (R (R Z4429 u32 32) u96 96) u106 106),Z651,Z651⟩,⟨Z1394,(R Z5412 u120 120),Z1394,Z1394⟩,⟨Z2310,Z6074,Z2310,Z2310⟩,⟨Z3246,(R Z7076 u40 40),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3546,Z7461,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z914 u114 114),(R (R Z4964 u15 15) u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1712,(R Z5572 u114 114),Z1712,Z1712⟩,⟨(R (R Z2715 u114 114) u120 120),Z6406,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R u78 Z263 78),Z3776,(R Z7676 u40 40),(R u78 Z263 78)⟩,⟨Z1101,Z5087,Z1101,Z1101⟩,⟨(R (R Z1950 u40 40) u46 46),Z5682,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u57 Z2916 57),(R Z6666 u40 40),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z532,(R Z4194 u91 91),Z532,Z532⟩,⟨(R u57 Z1244 57),(R (R Z5299 u114 114) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2212,(R (R Z5842 u112 112) u114 114),Z2212,Z2212⟩,⟨Z3086,(R Z6857 u40 40),Z3086,Z3086⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R (R Z4447 u32 32) u96 96) u114 114),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R Z1444 u91 91),(R Z5446 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),Z6142,(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,⟨Z3321,Z7149,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3593,(R Z7511 u64 64),(R u4 Z144 4)⟩,⟨(R Z967 u91 91),(R (R (R Z4989 u15 15) u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1788 u39 39),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2737 117),(R Z6470 u40 40),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z334,Z3827,(R Z7721 u40 40),Z334⟩,⟨Z1124,(R (R Z5126 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u103 Z2007 103),(R (R Z5755 u106 106) u114 114),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u121 Z2937 121),Z6716,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4290 u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1310,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1310,Z1310⟩,⟨Z2236,Z5923,Z2236,Z2236⟩,⟨Z3104,(R Z6931 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z742,(R (R Z4466 u32 32) u96 96),Z742,Z742⟩,⟨Z1495,(R (R Z5484 u91 91) u120 120),Z1495,Z1495⟩,⟨(R Z2450 u112 112),Z6206,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3378,Z7220,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3644,Z7576,(R u68 Z167 68)⟩,⟨(R u68 Z1004 68),(R Z5026 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),(R (R Z5624 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2755 53),Z6514,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z384,Z3862,(R Z7785 u40 40),Z384⟩,⟨Z1163,(R (R Z5195 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u103 Z2057 103),(R Z5782 u106 106),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2953 57),Z6751,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4352 u91 91),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1336,Z5382,Z1336,Z1336⟩,⟨Z2258,(R Z6006 u40 40),Z2258,Z2258⟩,⟨(R u110 Z3198 110),(R Z7000 u64 64),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨Z758,(R Z4608 u120 120),Z758,Z758⟩,⟨(R u78 Z1534 78),(R (R Z5512 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2581,Z6282,Z2581,Z2581⟩,⟨Z3427,(R Z7301 u40 40),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3445,(R Z7364 u40 40),(R u1 Z8 1)⟩,⟨(R (R Z783 u15 15) u32 32),(R Z4655 u112 112),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u78 Z1545 78),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2623,Z6298,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z172 68),Z3671,(R Z7596 u64 64),(R u68 Z172 68)⟩,⟨(R u68 Z1013 68),(R Z5034 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),(R (R Z5629 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),Z6538,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3874,Z7794,(R u1 Z396 1)⟩,⟨Z1172,(R (R Z5216 u91 91) u114 114),Z1172,Z1172⟩,⟨(R u57 Z2089 57),(R Z5792 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2976 121),Z6767,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4371 u32 32) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1343,Z5394,Z1343,Z1343⟩,⟨Z2268,(R Z6028 u64 64),Z2268,Z2268⟩,⟨Z3230,(R (R Z7026 u40 40) u64 64),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3503,Z7423,(R u65 Z27 65)⟩,⟨Z873,(R Z4913 u15 15),Z873,Z873⟩,⟨(R Z1603 u96 96),(R Z5553 u114 114),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2671,Z6362,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z218 65),Z3735,(R Z7642 u64 64),(R u65 Z218 65)⟩,⟨(R u117 Z1067 117),(R Z5055 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5645 u32 32) u96 96),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6610,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z464,(R (R (R Z4070 u15 15) u32 32) u96 96),(R (R Z7842 u40 40) u64 64),Z464⟩,⟨Z1209,(R (R Z5246 u32 32) u96 96),Z1209,Z1209⟩,⟨(R Z2162 u46 46),(R (R Z5817 u112 112) u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3036 121),Z6821,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4435 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1409,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1409,Z1409⟩,⟨(R Z2320 u46 46),(R Z6100 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3260,(R Z7094 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3568,Z7472,(R u68 (R u65 Z65 65) 68)⟩,⟨Z930,(R (R Z4973 u15 15) u114 114),Z930,Z930⟩,⟨Z1729,Z5584,Z1729,Z1729⟩,⟨(R u53 Z2722 53),(R Z6426 u40 40),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3786,Z7685,(R (R Z303 u15 15) u39 39)⟩,⟨Z1108,(R (R Z5102 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u110 Z1961 110),(R Z5692 u112 112),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u57 Z2922 57),Z6677,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4236,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u121 Z1270 121),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,(R Z5850 u112 112),Z2220,Z2220⟩,⟨Z3093,(R Z6869 u40 40),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z699 78),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1455,(R (R (R Z5467 u91 91) u106 106) u114 114),Z1455,Z1455⟩,⟨Z2413,(R Z6166 u64 64),Z2413,Z2413⟩,⟨Z3341,(R (R Z7162 u40 40) u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3601,(R Z7525 u40 40),(R u4 Z154 4)⟩,⟨(R u4 Z976 4),(R (R Z5012 u15 15) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1797 103),(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2743 117),(R Z6490 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3833,(R Z7747 u64 64),(R u4 Z346 4)⟩,⟨Z1129,(R (R Z5153 u106 106) u120 120),Z1129,Z1129⟩,⟨(R u103 Z2013 103),(R (R Z5764 u106 106) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u121 Z2942 121),(R Z6730 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4309,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1317,(R (R Z5350 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2241,Z5962,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6949,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z747,(R Z4556 u106 106),Z747,Z747⟩,⟨Z1500,(R (R Z5491 u91 91) u112 112),Z1500,Z1500⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6230 u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3386,(R Z7256 u64 64),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3471,(R Z7386 u40 40),(R u1 Z12 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4663 u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1564,Z5524,Z1564,Z1564⟩,⟨Z2648,Z6314,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z176 1),Z3710,Z7609,(R u1 Z176 1)⟩,⟨Z1023,(R (R Z5039 u15 15) u112 112),Z1023,Z1023⟩,⟨(R u68 Z1860 68),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2787 117),Z6558,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3878,(R (R Z7807 u40 40) u64 64),(R u65 Z421 65)⟩,⟨Z1179,Z5227,Z1179,Z1179⟩,⟨(R u121 Z2125 121),(R Z5797 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3001 57),Z6780,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4398 u114 114),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1348,(R Z5403 u114 114),Z1348,Z1348⟩,⟨(R (R Z2290 u106 106) u112 112),Z6042,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R Z3234 u64 64),Z7038,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3530,(R Z7433 u64 64),(R u65 Z31 65)⟩,⟨Z888,(R Z4932 u15 15),Z888,Z888⟩,⟨(R u65 Z1689 65),(R Z5559 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,(R Z6378 u40 40),Z2680,Z2680⟩⟩,⟨⟨Z244,Z3756,(R Z7661 u40 40),Z244⟩,⟨Z1079,Z5076,Z1079,Z1079⟩,⟨(R u117 Z1917 117),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6630 u40 40),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4116 u15 15),(R Z7852 u64 64),(R Z490 u106 106)⟩,⟨(R Z1231 u120 120),(R Z5274 u106 106),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2194,(R Z5825 u114 114),Z2194,Z2194⟩,⟨Z3061,Z6831,Z3061,Z3061⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z4440 u32 32) u96 96),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R Z1419 u32 32),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u110 Z2326 110),Z6114,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7117 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3581,(R Z7487 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z941,(R (R (R Z4982 u15 15) u32 32) u96 96),Z941,Z941⟩,⟨Z1738,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1738,Z1738⟩,⟨(R u53 Z2727 53),(R Z6446 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z315,Z3799,(R Z7696 u64 64),Z315⟩,⟨Z1116,(R (R Z5119 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u110 Z1965 110),(R Z5697 u114 114),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2929 57),(R Z6685 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4261 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1282 u91 91),(R (R Z5327 u32 32) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2224,(R (R Z5857 u114 114) u120 120),Z2224,Z2224⟩,⟨Z3097,(R Z6882 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z735,(R (R Z4458 u32 32) u96 96),Z735,Z735⟩,⟨Z1471,(R Z5473 u91 91),Z1471,Z1471⟩,⟨(R u103 Z2441 103),Z6178,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3355,(R Z7182 u40 40),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3613,(R Z7545 u64 64),(R u68 Z160 68)⟩,⟨(R u4 Z984 4),(R (R (R Z5017 u15 15) u106 106) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,(R (R Z5617 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u117 Z2748 117),Z6497,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3840,(R Z7757 u40 40),(R u68 Z366 68)⟩,⟨Z1146,Z5164,Z1146,Z1146⟩,⟨(R u103 Z2023 103),(R (R Z5772 u106 106) u112 112),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2946,Z6734,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4317 u32 32) u91 91) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1326,Z5362,Z1326,Z1326⟩,⟨Z2247,Z5978,Z2247,Z2247⟩,⟨Z3158,(R Z6965 u40 40),Z3158,Z3158⟩⟩,⟨⟨Z751,(R Z4579 u106 106),Z751,Z751⟩,⟨Z1518,(R Z5500 u91 91),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6246,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3415,Z7269,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3488,(R Z7405 u40 40),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z4682 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5531,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2660,Z6330,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z193 1),Z3719,(R (R Z7622 u40 40) u64 64),(R u1 Z193 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z5043 u15 15) u114 114) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1871,Z1871⟩,⟨Z2806,Z6570,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),Z3882,(R Z7817 u64 64),(R u65 Z428 65)⟩,⟨Z1186,(R (R Z5238 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2138,(R Z5802 u114 114),Z2138,Z2138⟩,⟨(R u57 Z3011 57),(R Z6792 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z639,(R (R Z4422 u32 32) u96 96),Z639,Z639⟩,⟨Z1363,(R Z5408 u120 120),Z1363,Z1363⟩,⟨(R (R Z2294 u106 106) u112 112),Z6058,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3243,(R Z7067 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨Z35,Z3539,(R Z7447 u40 40),Z35⟩,⟨Z901,(R (R Z4954 u15 15) u91 91),Z901,Z901⟩,⟨(R u65 Z1700 65),Z5565,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2701,(R Z6398 u64 64),Z2701,Z2701⟩⟩,⟨⟨(R Z253 u14 14),Z3762,(R Z7672 u64 64),(R Z253 u14 14)⟩,⟨Z1093,(R Z5082 u114 114),Z1093,Z1093⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z5665 u106 106) u112 112),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z6650 u64 64),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨Z517,(R (R Z4140 u32 32) u96 96),Z517,Z517⟩,⟨Z1235,(R Z5288 u120 120),Z1235,Z1235⟩,⟨Z2200,Z5835,Z2200,Z2200⟩,⟨(R Z3075 u64 64),(R Z6838 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5440 u32 32) u91 91) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6130,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7136 u64 64),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3586,Z7503,(R u68 (R u65 Z117 65) 68)⟩,⟨Z956,(R (R (R Z4986 u15 15) u32 32) u96 96),Z956,Z956⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5595 u32 32) u96 96),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u53 Z2732 53),Z6462,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u103 Z323 103),Z3808,(R Z7712 u40 40),(R u103 Z323 103)⟩,⟨Z1120,(R (R (R Z5123 u32 32) u96 96) u120 120),Z1120,Z1120⟩,⟨Z1973,(R Z5702 u120 120),Z1973,Z1973⟩,⟨(R u121 Z2933 121),(R Z6708 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4268,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1300,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1300,Z1300⟩,⟨Z2233,Z5866,Z2233,Z2233⟩,⟨Z3101,(R Z6916 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z739,(R (R Z4462 u32 32) u96 96),Z739,Z739⟩,⟨Z1475,(R Z5478 u91 91),Z1475,Z1475⟩,⟨(R u103 Z2445 103),Z6194,(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3373,(R Z7196 u40 40),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3637,Z7567,(R u68 Z164 68)⟩,⟨(R u4 Z990 4),(R (R Z5022 u15 15) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2752 117),Z6506,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3859,(R Z7768 u64 64),(R u68 Z377 68)⟩,⟨Z1160,(R Z5182 u114 114),Z1160,Z1160⟩,⟨(R u103 Z2027 103),(R (R Z5778 u106 106) u114 114),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u57 Z2950 57),Z6746,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z619,(R Z4333 u91 91),Z619,Z619⟩,⟨Z1331,(R (R Z5378 u106 106) u120 120),Z1331,Z1331⟩,⟨Z2254,Z5994,Z2254,Z2254⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6981 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z755,(R Z4600 u114 114),Z755,Z755⟩,⟨Z1531,(R Z5508 u91 91),Z1531,Z1531⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6266,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,Z7285,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z7416,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z4731,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1599,(R Z5548 u106 106),Z1599,Z1599⟩,⟨Z2666,(R Z6348 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z208 65),Z3727,Z7633,(R u65 Z208 65)⟩,⟨(R u117 Z1059 117),(R Z5050 u15 15),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R (R Z5641 u32 32) u96 96) u114 114),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2817 53),(R Z6597 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z440,Z3886,(R Z7835 u40 40),Z440⟩,⟨Z1198,(R (R Z5242 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2152,(R Z5811 u120 120),Z2152,Z2152⟩,⟨(R u57 Z3015 57),Z6806,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1396,(R Z5414 u120 120),Z1396,Z1396⟩,⟨Z2313,(R Z6078 u40 40),Z2313,Z2313⟩,⟨Z3247,(R Z7081 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3548,(R Z7462 u40 40),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z915 u114 114),(R (R (R Z4966 u15 15) u32 32) u96 96),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1720,(R (R Z5573 u114 114) u120 120),Z1720,Z1720⟩,⟨(R Z2716 u114 114),Z6410,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u78 Z268 78),Z3778,(R (R Z7677 u40 40) u64 64),(R u78 Z268 78)⟩,⟨Z1103,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1103,Z1103⟩,⟨(R u110 Z1952 110),Z5684,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u57 Z2917 57),(R (R Z6669 u40 40) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4196 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u57 Z1245 57),(R Z5300 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2213,(R (R Z5843 u112 112) u120 120),Z2213,Z2213⟩,⟨Z3088,(R Z6862 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4448 u32 32) u96 96) u114 114),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5447 u91 91) u112 112),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2401,(R Z6146 u40 40),Z2401,Z2401⟩,⟨Z3323,(R Z7151 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3594,Z7514,(R u4 Z145 4)⟩,⟨(R Z968 u91 91),(R (R (R Z4990 u15 15) u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1789,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1789,Z1789⟩,⟨(R u117 Z2738 117),(R Z6471 u40 40),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3828,(R (R Z7722 u40 40) u64 64),(R u4 Z335 4)⟩,⟨Z1125,(R Z5132 u114 114),Z1125,Z1125⟩,⟨(R u103 Z2008 103),(R Z5756 u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u121 Z2938 121),Z6717,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4291 u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1311,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1311,Z1311⟩,⟨Z2237,Z5935,Z2237,Z2237⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6933,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z743,(R (R Z4467 u32 32) u96 96),Z743,Z743⟩,⟨Z1496,(R Z5487 u91 91),Z1496,Z1496⟩,⟨Z2461,(R Z6210 u40 40),Z2461,Z2461⟩,⟨Z3380,(R Z7221 u40 40),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3645,(R Z7577 u64 64),(R u68 Z168 68)⟩,⟨(R u68 Z1006 68),(R Z5028 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2756 53),Z6526,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z387,Z3863,(R (R Z7786 u40 40) u64 64),Z387⟩,⟨Z1164,(R Z5202 u114 114),Z1164,Z1164⟩,⟨(R u103 Z2060 103),(R (R Z5783 u106 106) u120 120),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2954 57),Z6752,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4354 u91 91) u120 120),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1337,(R Z5383 u112 112),Z1337,Z1337⟩,⟨Z2259,Z6010,Z2259,Z2259⟩,⟨(R u110 Z3200 110),(R Z7003 u40 40),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4610,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1535,(R (R Z5513 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2582,Z6286,Z2582,Z2582⟩,⟨Z3428,(R Z7306 u64 64),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3446,(R Z7377 u40 40),(R u1 Z9 1)⟩,⟨(R (R Z784 u14 14) u32 32),(R (R Z4658 u112 112) u120 120),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u78 Z1546 78),(R (R Z5518 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2634,Z6302,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z173 68),Z3675,(R Z7599 u40 40),(R u68 Z173 68)⟩,⟨(R u68 Z1015 68),(R Z5035 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),(R (R Z5630 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),Z6542,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3875,(R Z7795 u64 64),(R u1 Z398 1)⟩,⟨Z1176,(R Z5217 u91 91),Z1176,Z1176⟩,⟨(R u57 Z2095 57),Z5793,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2979 121),(R Z6773 u40 40),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4372 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1344,Z5396,Z1344,Z1344⟩,⟨Z2276,Z6030,Z2276,Z2276⟩,⟨Z3231,(R Z7030 u64 64),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,Z7426,(R u65 Z28 65)⟩,⟨Z882,(R (R (R Z4924 u15 15) u32 32) u96 96),Z882,Z882⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5555 u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2677,Z6366,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z219 65),Z3737,(R Z7651 u64 64),(R u65 Z219 65)⟩,⟨(R u117 Z1069 117),(R Z5056 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5646 u32 32) u96 96),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2845 117),Z6618,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z466 u14 14),(R (R (R Z4072 u15 15) u32 32) u96 96),Z7846,(R Z466 u14 14)⟩,⟨Z1211,Z5257,Z1211,Z1211⟩,⟨Z2189,(R (R Z5819 u112 112) u120 120),Z2189,Z2189⟩,⟨(R u121 Z3037 121),Z6822,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4436 u32 32) u96 96),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1410,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1410,Z1410⟩,⟨(R u110 Z2322 110),Z6102,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3261,Z7107,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R Z7473 u64 64),Z88⟩,⟨Z935,(R (R Z4975 u15 15) u120 120),Z935,Z935⟩,⟨Z1734,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1734,Z1734⟩,⟨(R u53 Z2724 53),Z6430,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3787,(R Z7686 u64 64),(R Z304 u39 39)⟩,⟨Z1113,(R (R Z5115 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1962,(R Z5693 u114 114),Z1962,Z1962⟩,⟨(R u57 Z2926 57),Z6678,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z546,Z4242,Z546,Z546⟩,⟨(R u121 Z1271 121),(R (R Z5317 u91 91) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,(R Z5854 u114 114),Z2221,Z2221⟩,⟨Z3094,(R Z6872 u40 40),Z3094,Z3094⟩⟩,⟨⟨Z732,(R (R (R Z4454 u32 32) u96 96) u120 120),Z732,Z732⟩,⟨Z1459,(R (R Z5468 u91 91) u106 106),Z1459,Z1459⟩,⟨(R u103 Z2438 103),(R Z6168 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3351,Z7164,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3602,(R Z7530 u64 64),(R u4 Z156 4)⟩,⟨(R u4 Z978 4),(R (R Z5013 u15 15) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1799,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1799,Z1799⟩,⟨(R u117 Z2744 117),(R Z6491 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3835,(R Z7753 u64 64),(R u4 Z351 4)⟩,⟨Z1134,(R Z5156 u106 106),Z1134,Z1134⟩,⟨(R u103 Z2014 103),(R (R (R Z5768 u106 106) u112 112) u114 114),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u121 Z2943 121),Z6731,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4310,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1319,(R (R Z5351 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2242,Z5966,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6953 u40 40),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z748,(R (R Z4563 u106 106) u112 112),Z748,Z748⟩,⟨Z1505,(R (R Z5493 u91 91) u112 112),Z1505,Z1505⟩,⟨Z2507,Z6234,Z2507,Z2507⟩,⟨Z3390,(R Z7259 u40 40),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3472,(R (R Z7387 u40 40) u64 64),(R u1 Z13 1)⟩,⟨Z811,(R Z4668 u112 112),Z811,Z811⟩,⟨Z1566,(R Z5525 u112 112),Z1566,Z1566⟩,⟨Z2649,Z6318,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z180 1),Z3712,(R Z7617 u64 64),(R u1 Z180 1)⟩,⟨(R u53 Z1027 53),(R (R Z5040 u15 15) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2788 117),Z6562,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3879,Z7809,(R u65 Z422 65)⟩,⟨Z1180,(R Z5229 u114 114),Z1180,Z1180⟩,⟨(R u121 Z2126 121),(R (R Z5798 u112 112) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3002 57),Z6781,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4406 u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1349,(R (R Z5404 u114 114) u120 120),Z1349,Z1349⟩,⟨(R (R Z2291 u106 106) u112 112),Z6046,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R Z3235 u64 64),Z7042,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R Z7438 u40 40),(R u65 Z32 65)⟩,⟨Z890,(R Z4938 u15 15),Z890,Z890⟩,⟨(R u65 Z1692 65),(R Z5560 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2681,Z6382,Z2681,Z2681⟩⟩,⟨⟨(R Z249 u14 14),Z3758,Z7665,(R Z249 u14 14)⟩,⟨Z1087,(R Z5078 u106 106),Z1087,Z1087⟩,⟨Z1924,(R (R Z5650 u32 32) u96 96),Z1924,Z1924⟩,⟨(R (R Z2880 u40 40) u64 64),Z6634,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z493,Z4127,Z493,Z493⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5276 u106 106),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2196,(R Z5827 u114 114),Z2196,Z2196⟩,⟨Z3072,Z6832,Z3072,Z3072⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R Z1420 u32 32),(R (R (R (R Z5437 u32 32) u91 91) u96 96) u114 114),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u110 Z2328 110),Z6118,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7122 u40 40),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3582,(R Z7488 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z942,(R (R (R Z4983 u15 15) u32 32) u96 96),Z942,Z942⟩,⟨(R Z1760 u106 106),(R (R (R Z5592 u32 32) u96 96) u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2728 53),(R Z6448 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u103 Z316 103),Z3801,(R Z7699 u40 40),(R u103 Z316 103)⟩,⟨Z1117,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1117,Z1117⟩,⟨Z1966,(R Z5698 u120 120),Z1966,Z1966⟩,⟨(R u121 Z2930 121),(R Z6686 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4262 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1288,Z5328,Z1288,Z1288⟩,⟨Z2225,(R (R Z5859 u114 114) u120 120),Z2225,Z2225⟩,⟨Z3098,(R Z6883 u64 64),Z3098,Z3098⟩⟩,⟨⟨Z736,(R (R Z4459 u32 32) u96 96),Z736,Z736⟩,⟨Z1472,(R (R Z5475 u91 91) u114 114),Z1472,Z1472⟩,⟨(R u103 Z2442 103),Z6182,(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3357,(R Z7187 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3620,(R Z7551 u64 64),(R u68 Z161 68)⟩,⟨(R u4 Z986 4),(R (R Z5018 u15 15) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z1808 103),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2749 117),Z6498,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3841,(R (R Z7758 u40 40) u64 64),(R u68 Z367 68)⟩,⟨Z1151,(R Z5165 u112 112),Z1151,Z1151⟩,⟨(R u103 Z2024 103),(R (R Z5774 u106 106) u114 114),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z2947 57),Z6736,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1328,(R Z5374 u106 106),Z1328,Z1328⟩,⟨Z2248,Z5982,Z2248,Z2248⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6970 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z752,(R Z4584 u106 106),Z752,Z752⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5503 u91 91) u120 120),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6254,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3417,(R Z7280 u40 40),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R Z7410 u64 64),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z4683 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1593,(R Z5542 u106 106),Z1593,Z1593⟩,⟨Z2661,Z6338,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z202 65),Z3722,Z7624,(R u65 Z202 65)⟩,⟨(R u117 Z1053 117),(R (R Z5044 u15 15) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1879 53),(R (R (R Z5638 u32 32) u96 96) u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2807 53),(R Z6578 u40 40),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3883,(R (R Z7822 u40 40) u64 64),(R u65 Z430 65)⟩,⟨Z1189,(R (R Z5239 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2140,(R Z5804 u114 114),Z2140,Z2140⟩,⟨(R u57 Z3012 57),Z6794,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z640,(R (R Z4423 u32 32) u96 96),Z640,Z640⟩,⟨Z1364,Z5409,Z1364,Z1364⟩,⟨Z2295,Z6062,Z2295,Z2295⟩,⟨Z3244,Z7070,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3540,(R Z7452 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z911,(R (R Z4957 u15 15) u91 91),Z911,Z911⟩,⟨(R u65 Z1703 65),(R (R Z5568 u112 112) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6400 u64 64),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R Z254 u14 14),Z3763,(R Z7673 u40 40),(R Z254 u14 14)⟩,⟨Z1098,Z5083,Z1098,Z1098⟩,⟨(R (R Z1948 u40 40) u46 46),Z5679,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z6654 u40 40),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4174 u120 120),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u57 Z1239 57),(R (R Z5294 u112 112) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R (R Z5838 u112 112) u114 114),Z2207,Z2207⟩,⟨Z3084,(R Z6847 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4445 u32 32) u96 96) u114 114),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R (R Z5441 u32 32) u91 91) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6134,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3317,(R Z7139 u40 40),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3589,(R Z7506 u40 40),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z964 u91 91),(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1765,(R (R Z5596 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u53 Z2735 53),Z6466,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u103 Z327 103),Z3823,(R Z7718 u40 40),(R u103 Z327 103)⟩,⟨Z1121,(R (R Z5124 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u103 Z2004 103),(R Z5704 u120 120),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u121 Z2934 121),(R Z6710 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4275 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1302,(R (R Z5343 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2234,(R Z5869 u120 120),Z2234,Z2234⟩,⟨Z3102,Z6917,Z3102,Z3102⟩⟩,⟨⟨Z740,(R (R Z4464 u32 32) u96 96),Z740,Z740⟩,⟨Z1485,(R (R Z5482 u91 91) u114 114),Z1485,Z1485⟩,⟨Z2446,Z6198,Z2446,Z2446⟩,⟨Z3375,(R Z7201 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3641,Z7568,(R u68 Z165 68)⟩,⟨(R u68 Z999 68),(R (R Z5023 u15 15) u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),(R (R Z5622 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2753,(R Z6510 u40 40),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z378 68),Z3860,(R Z7770 u40 40),(R u68 Z378 68)⟩,⟨Z1161,(R Z5183 u120 120),Z1161,Z1161⟩,⟨(R u103 Z2028 103),(R (R Z5779 u106 106) u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u57 Z2951 57),(R Z6747 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4346 u91 91) u114 114),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1334,(R Z5379 u106 106),Z1334,Z1334⟩,⟨Z2255,Z5998,Z2255,Z2255⟩,⟨(R Z3183 u46 46),(R Z6986 u40 40),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z756,Z4602,Z756,Z756⟩,⟨(R u78 Z1532 78),(R (R Z5509 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2576,(R Z6270 u40 40),Z2576,Z2576⟩,⟨Z3424,(R Z7292 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R Z7417 u40 40),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4908 u15 15) u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5550 u106 106),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2667,Z6350,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z212 65),Z3729,Z7635,(R u65 Z212 65)⟩,⟨(R u117 Z1062 117),(R (R Z5051 u15 15) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2819 53),(R Z6600 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z456,(R Z3915 u91 91),(R (R Z7836 u40 40) u64 64),Z456⟩,⟨(R Z1203 u32 32),(R (R (R Z5243 u32 32) u96 96) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2157 u46 46),(R Z5812 u120 120),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3026 121),(R Z6812 u40 40),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1397,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1397,Z1397⟩,⟨(R Z2316 u46 46),Z6082,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3257,Z7083,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3550,Z7466,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z916 u114 114),(R Z4967 u15 15),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1723,(R Z5575 u114 114),Z1723,Z1723⟩,⟨(R Z2717 u120 120),Z6414,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u78 Z274 78),Z3780,Z7679,(R u78 Z274 78)⟩,⟨Z1104,(R Z5090 u91 91),Z1104,Z1104⟩,⟨Z1954,Z5686,Z1954,Z1954⟩,⟨(R u57 Z2918 57),(R (R Z6670 u40 40) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z541,(R (R Z4202 u32 32) u96 96),Z541,Z541⟩,⟨(R u57 Z1248 57),(R Z5302 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,(R Z5844 u112 112),Z2216,Z2216⟩,⟨Z3090,(R Z6863 u40 40),Z3090,Z3090⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z4449 u32 32) u96 96),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R Z1446 u96 96),(R Z5451 u91 91),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2402,Z6150,Z2402,Z2402⟩,⟨Z3327,(R Z7157 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3595,(R Z7516 u40 40),(R u4 Z147 4)⟩,⟨(R Z969 u91 91),(R (R Z4996 u15 15) u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1790 u39 39),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2740 117),Z6474,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3829,Z7725,(R u4 Z339 4)⟩,⟨Z1126,Z5137,Z1126,Z1126⟩,⟨(R u103 Z2009 103),(R Z5758 u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u121 Z2939 121),Z6719,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4292 u114 114),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1313,(R (R Z5347 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2238,Z5947,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6934,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z744,(R (R Z4468 u32 32) u96 96),Z744,Z744⟩,⟨Z1497,(R (R (R Z5488 u91 91) u112 112) u114 114),Z1497,Z1497⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6214,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3382,(R Z7232 u40 40),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3647,(R Z7582 u40 40),(R u68 Z169 68)⟩,⟨(R u68 Z1008 68),(R (R Z5029 u15 15) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),(R (R (R Z5626 u32 32) u96 96) u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2757 53),(R Z6530 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3866,Z7788,(R u1 Z389 1)⟩,⟨Z1165,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1165,Z1165⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5785 u106 106) u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z2955 57),Z6753,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4358 u91 91),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1338,Z5389,Z1338,Z1338⟩,⟨Z2264,Z6018,Z2264,Z2264⟩,⟨(R u110 Z3204 110),(R Z7015 u64 64),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4611,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u78 Z1536 78),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2583,(R Z6290 u64 64),Z2583,Z2583⟩,⟨Z3430,(R Z7337 u40 40),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3469,(R Z7382 u64 64),(R u1 Z10 1)⟩,⟨(R u78 Z785 78),(R (R Z4659 u112 112) u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1548 u96 96),(R (R Z5519 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2635,Z6306,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z174 68),Z3677,Z7602,(R u68 Z174 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z5036 u15 15) u112 112) u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),(R (R Z5631 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),(R Z6546 u40 40),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3876,Z7800,(R u65 Z415 65)⟩,⟨Z1177,(R (R Z5218 u91 91) u120 120),Z1177,Z1177⟩,⟨(R u121 Z2121 121),Z5795,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2999,(R Z6778 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z632 78),Z4373,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1346,(R (R Z5397 u112 112) u114 114),Z1346,Z1346⟩,⟨Z2278,Z6034,Z2278,Z2278⟩,⟨(R Z3232 u64 64),(R Z7035 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,Z7427,(R u65 Z29 65)⟩,⟨Z885,(R Z4925 u15 15),Z885,Z885⟩,⟨Z1659,Z5556,Z1659,Z1659⟩,⟨Z2678,Z6370,Z2678,Z2678⟩⟩,⟨⟨Z225,Z3738,(R Z7659 u64 64),Z225⟩,⟨Z1070,(R (R Z5060 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6622,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4108 u15 15) u120 120),(R Z7847 u64 64),(R u78 Z472 78)⟩,⟨(R Z1229 u96 96),(R Z5268 u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2191,(R Z5822 u112 112),Z2191,Z2191⟩,⟨(R u121 Z3039 121),(R Z6823 u40 40),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z4437 u32 32) u96 96),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R Z1415 u32 32),(R (R (R Z5434 u32 32) u91 91) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u110 Z2323 110),Z6106,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3263,Z7108,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3577,(R Z7477 u40 40),(R u4 (R u1 Z89 1) 4)⟩,⟨Z938,(R (R (R Z4979 u15 15) u32 32) u96 96),Z938,Z938⟩,⟨Z1735,(R (R Z5589 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u53 Z2725 53),Z6438,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3789,(R Z7687 u64 64),(R (R Z306 u15 15) u39 39)⟩,⟨Z1114,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1114,Z1114⟩,⟨Z1963,(R Z5695 u114 114),Z1963,Z1963⟩,⟨(R u57 Z2927 57),Z6681,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4254 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1279 121),(R Z5319 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,(R Z5855 u114 114),Z2222,Z2222⟩,⟨Z3095,(R (R Z6873 u40 40) u64 64),Z3095,Z3095⟩⟩,⟨⟨Z733,(R (R (R Z4456 u32 32) u96 96) u120 120),Z733,Z733⟩,⟨Z1469,(R (R Z5470 u91 91) u106 106),Z1469,Z1469⟩,⟨Z2439,Z6170,Z2439,Z2439⟩,⟨Z3352,(R Z7171 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3603,(R Z7533 u40 40),(R u4 Z157 4)⟩,⟨(R u4 Z980 4),(R (R (R Z5014 u15 15) u106 106) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z1802 103),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2745 117),(R Z6492 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3837,(R Z7754 u40 40),(R u68 Z361 68)⟩,⟨Z1135,Z5157,Z1135,Z1135⟩,⟨(R u103 Z2018 103),(R (R (R Z5770 u106 106) u112 112) u120 120),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u121 Z2944 121),Z6732,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4312,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1322,(R Z5353 u106 106),Z1322,Z1322⟩,⟨Z2243,Z5970,Z2243,Z2243⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6958 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z749,(R (R Z4566 u106 106) u114 114),Z749,Z749⟩,⟨Z1507,(R (R Z5494 u91 91) u114 114),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6238,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3412,Z7262,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3477,(R Z7396 u64 64),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z4674 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,Z5529,Z1568,Z1568⟩,⟨Z2658,Z6322,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z186 1),Z3713,(R Z7620 u40 40),(R u1 Z186 1)⟩,⟨(R u53 Z1032 53),(R (R Z5041 u15 15) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2789 117),(R Z6566 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3880,Z7815,(R u65 Z424 65)⟩,⟨Z1181,(R (R Z5235 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u121 Z2128 121),(R Z5799 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3003 57),Z6782,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z637,Z4410,Z637,Z637⟩,⟨Z1352,(R Z5405 u114 114),Z1352,Z1352⟩,⟨(R Z2292 u106 106),Z6050,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3237,(R Z7052 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3534,Z7442,(R u65 Z33 65)⟩,⟨Z892,(R (R (R Z4939 u15 15) u32 32) u96 96),Z892,Z892⟩,⟨(R u65 Z1694 65),(R Z5562 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2692,Z6390,Z2692,Z2692⟩⟩,⟨⟨(R Z250 u14 14),Z3759,(R Z7666 u64 64),(R Z250 u14 14)⟩,⟨Z1088,Z5080,Z1088,Z1088⟩,⟨Z1943,(R (R Z5651 u32 32) u96 96),Z1943,Z1943⟩,⟨(R Z2881 u64 64),Z6642,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),Z4128,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5281 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2197,Z5831,Z2197,Z2197⟩,⟨(R Z3073 u64 64),(R Z6833 u40 40),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1435,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1435,Z1435⟩,⟨Z2347,Z6122,Z2347,Z2347⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7127 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3583,Z7501,(R u68 (R u65 Z115 65) 68)⟩,⟨Z947,(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112),Z947,Z947⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5593 u32 32) u96 96),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u53 Z2729 53),Z6450,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z321,Z3803,(R Z7704 u64 64),Z321⟩,⟨Z1118,(R (R (R Z5121 u32 32) u96 96) u114 114),Z1118,Z1118⟩,⟨(R u110 Z1968 110),Z5699,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u121 Z2931 121),Z6702,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4263 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1291,Z5332,Z1291,Z1291⟩,⟨Z2228,(R Z5860 u114 114),Z2228,Z2228⟩,⟨Z3099,(R Z6895 u40 40),Z3099,Z3099⟩⟩,⟨⟨Z737,(R (R Z4460 u32 32) u96 96),Z737,Z737⟩,⟨Z1473,(R Z5476 u91 91),Z1473,Z1473⟩,⟨Z2443,Z6186,Z2443,Z2443⟩,⟨Z3359,Z7190,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3633,(R Z7555 u40 40),(R u68 Z162 68)⟩,⟨(R u4 Z987 4),(R (R Z5020 u15 15) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1815,Z1815⟩,⟨(R u117 Z2750 117),Z6501,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3854,(R Z7762 u64 64),(R u68 Z372 68)⟩,⟨Z1157,Z5171,Z1157,Z1157⟩,⟨(R u103 Z2025 103),(R (R (R Z5775 u106 106) u114 114) u120 120),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u57 Z2948 57),Z6737,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z599,(R (R (R Z4319 u32 32) u91 91) u96 96),Z599,Z599⟩,⟨Z1329,(R (R Z5375 u106 106) u112 112),Z1329,Z1329⟩,⟨Z2249,Z5986,Z2249,Z2249⟩,⟨(R Z3180 u64 64),Z6972,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z753,(R Z4588 u106 106),Z753,Z753⟩,⟨(R Z1525 u14 14),(R (R Z5505 u91 91) u120 120),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6258,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3418,(R (R Z7282 u40 40) u64 64),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,Z7411,(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R Z4692 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1594,(R (R Z5545 u106 106) u114 114),Z1594,Z1594⟩,⟨Z2663,Z6342,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z206 65),Z3725,Z7625,(R u65 Z206 65)⟩,⟨(R u117 Z1056 117),(R (R Z5046 u15 15) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1888 53),(R (R (R (R Z5639 u32 32) u96 96) u114 114) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2808 53),Z6582,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3884,Z7824,(R u65 Z431 65)⟩,⟨Z1192,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1192,Z1192⟩,⟨Z2145,(R Z5806 u114 114),Z2145,Z2145⟩,⟨(R u57 Z3013 57),(R Z6800 u40 40),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z641,(R (R Z4424 u32 32) u96 96),Z641,Z641⟩,⟨Z1367,Z5411,Z1367,Z1367⟩,⟨Z2308,Z6070,Z2308,Z2308⟩,⟨Z3245,Z7071,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3545,(R Z7455 u40 40),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z913 u114 114),(R (R Z4958 u15 15) u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1706,(R Z5571 u112 112),Z1706,Z1706⟩,⟨(R (R Z2714 u114 114) u120 120),Z6402,(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩⟩,⟨⟨(R u78 Z262 78),Z3775,(R Z7675 u40 40),(R u78 Z262 78)⟩,⟨Z1100,Z5085,Z1100,Z1100⟩,⟨(R Z1949 u46 46),(R Z5681 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2914 57),(R Z6662 u40 40),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z526,Z4192,Z526,Z526⟩,⟨(R u57 Z1242 57),(R Z5298 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,(R (R (R Z5839 u112 112) u114 114) u120 120),Z2210,Z2210⟩,⟨Z3085,(R Z6850 u40 40),Z3085,Z3085⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R (R Z5442 u32 32) u91 91) u96 96),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6138,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨Z3319,Z7142,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3591,Z7510,(R u4 Z143 4)⟩,⟨Z966,(R (R (R Z4988 u15 15) u32 32) u96 96),Z966,Z966⟩,⟨(R Z1787 u39 39),(R (R Z5597 u32 32) u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2736 53),(R Z6469 u40 40),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z328,Z3826,(R Z7720 u40 40),Z328⟩,⟨Z1123,(R (R Z5125 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u103 Z2005 103),(R Z5753 u106 106),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u121 Z2936 121),(R Z6712 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4276 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1305,(R (R Z5344 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2235,(R Z5871 u120 120),Z2235,Z2235⟩,⟨Z3103,(R Z6926 u40 40),Z3103,Z3103⟩⟩,⟨⟨Z741,(R (R Z4465 u32 32) u96 96),Z741,Z741⟩,⟨Z1487,(R Z5483 u91 91),Z1487,Z1487⟩,⟨(R u103 Z2447 103),Z6202,(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3376,Z7215,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3642,(R Z7572 u40 40),(R u68 Z166 68)⟩,⟨(R u68 Z1002 68),(R (R Z5025 u15 15) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),(R (R Z5623 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2754 53),Z6513,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3861,Z7779,(R u68 Z379 68)⟩,⟨Z1162,Z5184,Z1162,Z1162⟩,⟨(R u103 Z2029 103),(R Z5780 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2952 57),Z6749,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4350 u91 91),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1335,(R Z5381 u106 106),Z1335,Z1335⟩,⟨Z2256,Z6002,Z2256,Z2256⟩,⟨(R u110 Z3196 110),(R Z6991 u64 64),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨Z757,(R Z4606 u120 120),Z757,Z757⟩,⟨Z1533,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1533,Z1533⟩,⟨Z2580,Z6274,Z2580,Z2580⟩,⟨Z3425,Z7295,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,Z7421,(R u65 Z25 65)⟩,⟨Z859,(R Z4909 u15 15),Z859,Z859⟩,⟨(R (R Z1601 u91 91) u96 96),Z5551,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2668,Z6354,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z213 65),Z3732,(R Z7637 u40 40),(R u65 Z213 65)⟩,⟨(R u117 Z1064 117),(R (R Z5053 u15 15) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2821 53),Z6602,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z3935 u106 106),(R Z7840 u40 40),(R Z461 u14 14)⟩,⟨(R Z1207 u32 32),(R (R Z5244 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2159 u46 46),(R Z5813 u120 120),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3027 121),Z6818,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z681 78),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1398,(R Z5423 u91 91),Z1398,Z1398⟩,⟨(R Z2318 u46 46),Z6094,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3258,Z7087,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3563,(R Z7467 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z917,(R Z4970 u15 15),Z917,Z917⟩,⟨Z1724,(R Z5576 u114 114),Z1724,Z1724⟩,⟨(R (R Z2718 u114 114) u120 120),Z6418,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩⟩,⟨⟨Z277,Z3782,Z7680,Z277⟩,⟨Z1105,(R Z5093 u91 91),Z1105,Z1105⟩,⟨(R u110 Z1955 110),(R (R Z5687 u112 112) u114 114),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u57 Z2920 57),(R (R Z6671 u40 40) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4204 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u57 Z1250 57),(R Z5303 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2217,(R (R Z5847 u112 112) u120 120),Z2217,Z2217⟩,⟨Z3091,Z6867,Z3091,Z3091⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z4450 u32 32) u96 96),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1447,(R Z5453 u91 91),Z1447,Z1447⟩,⟨Z2404,Z6158,Z2404,Z2404⟩,⟨Z3331,(R Z7160 u40 40),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3596,Z7520,(R u4 Z152 4)⟩,⟨Z970,(R Z4999 u15 15),Z970,Z970⟩,⟨(R u103 Z1792 103),(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u117 Z2741 117),Z6486,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3830,(R Z7735 u40 40),(R u4 Z340 4)⟩,⟨Z1127,(R Z5148 u106 106),Z1127,Z1127⟩,⟨(R u103 Z2010 103),(R Z5760 u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u121 Z2940 121),Z6721,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4296,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1315,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1315,Z1315⟩,⟨Z2239,Z5954,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6940 u40 40),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z745,Z4480,Z745,Z745⟩,⟨Z1498,(R (R Z5489 u91 91) u112 112),Z1498,Z1498⟩,⟨(R (R Z2477 u46 46) u64 64),Z6222,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3384,(R Z7237 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3649,Z7586,(R u68 Z170 68)⟩,⟨(R u68 Z1010 68),(R (R Z5030 u15 15) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),(R (R Z5627 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),(R Z6532 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3868,Z7789,(R u1 Z392 1)⟩,⟨Z1166,(R (R Z5212 u91 91) u106 106),Z1166,Z1166⟩,⟨Z2083,(R Z5789 u112 112),Z2083,Z2083⟩,⟨(R u57 Z2956 57),(R Z6758 u40 40),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4369 u32 32) u96 96),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1339,(R Z5390 u112 112),Z1339,Z1339⟩,⟨Z2266,Z6022,Z2266,Z2266⟩,⟨Z3206,(R Z7021 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4638,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1543 78),(R (R (R Z5515 u32 32) u96 96) u114 114),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2585,(R Z6292 u64 64),Z2585,Z2585⟩,⟨Z3441,(R Z7342 u64 64),Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38385 ok38385)
