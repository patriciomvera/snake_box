import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s28721 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 1153035866970128452) (lf 90117)) (node (lf 90671650296583557193433100) (lf 9298276000423524368428) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132727140365) (lf 1044959918857977888) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577312605488510992432) (lf 6789122479731647971354) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476787339) (lf 1144009971790233646) (lf 11476787339) (lf 11476787339)) (node (lf 97318457409704) (lf 1135020364117164086) (lf 97318457409704) (lf 97318457409704)) (node (lf 1728595) (lf 5903597691702104670220) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360888) (lf 7969822190140798730272) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 204821) (lf 113258624057422) (lf 204821) (lf 204821)) (node (lf 8389107771) (lf 112156897624140) (lf 8389107771) (lf 8389107771)) (node (lf 14967070927) (lf 936826793187508238) (lf 14967070927) (lf 14967070927)) (node (lf 3326221) (lf 140748494962724) (lf 3326221) (lf 3326221))) (node (node (lf 95119098552483) (lf 138547391594608) (lf 95119098552483) (lf 95119098552483)) (node (lf 1613893) (lf 126451354222692) (lf 1613893) (lf 1613893)) (node (lf 128108541313192) (lf 936826793993306126) (lf 128108541313192) (lf 128108541313192)) (node (lf 3490127) (lf 1153024871048380472) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597579) (lf 783720902222528556) (lf 8191327260602071187536) (lf 1597579)) (node (lf 130304812884133) (lf 918829989012013102) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062962225558880396) (lf 1022431475763118118) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007251) (lf 6936804518712649908250) (lf 2007251) (lf 2007251))) (node (node (lf 1171471) (lf 9060614198) (lf 1171471) (lf 1171471)) (node (lf 4093943829) (lf 138546787418166) (lf 4093943829) (lf 4093943829)) (node (lf 16376283332) (lf 6493974566855176880140) (lf 16376283332) (lf 16376283332)) (node (lf 14020088513050138345532) (lf 1153025968949411872) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6107389979) (lf 8926396502) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 9372062994310682837068) (lf 516155) (lf 516155)) (node (lf 122060287901856) (lf 7231844330904412749838) (lf 122060287901856) (lf 122060287901856)) (node (lf 3309863) (lf 8191291208715307974694) (lf 3309863) (lf 3309863))) (node (node (lf 783718705347707014) (lf 8043564137036567134252) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486430125394151096454) (lf 1022408384273760268) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 828750296124751892) (lf 1941731) (lf 1941731)) (node (lf 3473755) (lf 936849883737489464) (lf 3473755) (lf 3473755)))) (node (node (node (lf 335877) (lf 94565516541957) (lf 335877) (lf 335877)) (node (lf 91277957943850287122169894) (lf 1035923578652753966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967751) (lf 1022420481854636088) (lf 131405666967751) (lf 131405666967751)) (node (lf 958565) (lf 999883785980575770) (lf 958565) (lf 958565))) (node (node (lf 3288473613) (lf 102263507779642) (lf 3288473613) (lf 3288473613)) (node (lf 66524279136281) (lf 9298077849736501100602) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777817) (lf 7231916387398939181068) (lf 1777817) (lf 1777817)) (node (lf 141304358953151) (lf 1153040262600785952) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 270363) (lf 1117012563415990362) (lf 270363) (lf 270363)) (node (lf 8523341879) (lf 1135020364117442638) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 1153012773601722382) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 7231979457584931782704) (lf 3522869) (lf 3522869))) (node (node (lf 11342766245) (lf 9150422824656682041388) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 124804904730644) (lf 14027399367) (lf 14027399367)) (node (lf 7584194605) (lf 855780690384781332) (lf 7584194605) (lf 7584194605)) (node (lf 3408231) (lf 8191237177614407335996) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1384601) (lf 927837185984806917) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651726) (lf 1116994970222805046) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523156041) (lf 140754334220348) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130791) (lf 6789194540624220913696) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 112159112429644) (lf 1204243) (lf 1204243)) (node (lf 105016045559987) (lf 9150566947541339553850) (lf 105016045559987) (lf 105016045559987)) (node (lf 9224371956382669815962) (lf 7969849200743446724620) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 6936804524210208047140) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 138547525812324) (lf 1318945) (lf 1318945)) (node (lf 4094042145) (lf 126451354222678) (lf 4094042145) (lf 4094042145)) (node (lf 66528037642343) (lf 8560136005003482988558) (lf 66528037642343) (lf 66528037642343)) (node (lf 3547567) (lf 8191291214212866113584) (lf 3547567) (lf 3547567))) (node (node (lf 3154468875) (lf 94564711579692) (lf 3154468875) (lf 3154468875)) (node (lf 13758980291) (lf 1022407285701640218) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 140750239547412) (lf 8523735143) (lf 8523735143)) (node (lf 3482023) (lf 8191291221909447508030) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3506557) (lf 1153049061109858372) (lf 548875)) (node (lf 90673421238059478307602444) (lf 927837185984872494) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827885064449117683724) (lf 1022418281489170468) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 974965) (lf 7305631313796454940698) (lf 974965) (lf 974965))) (node (node (lf 1155085) (lf 113258623778870) (lf 1155085) (lf 1155085)) (node (lf 97318323159184) (lf 7516897334) (lf 97318323159184) (lf 97318323159184)) (node (lf 6107586579) (lf 8190993956846249820172) (lf 6107586579) (lf 6107586579)) (node (lf 9445854496202495295672) (lf 1153022670414479392) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 2214797333) (lf 1135020364117164037) (lf 2214797333) (lf 2214797333)) (node (lf 499757) (lf 1135019264605601868) (lf 499757) (lf 499757)) (node (lf 139652943790286) (lf 5903651735997144842254) (lf 139652943790286) (lf 139652943790286)) (node (lf 3227925) (lf 1153018272770555942) (lf 3227925) (lf 3227925))) (node (node (lf 94569074278532) (lf 1135043453861691397) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758931139) (lf 139646433362020) (lf 13758931139) (lf 13758931139)) (node (lf 909421) (lf 8191327224318187470862) (lf 909421) (lf 909421)) (node (lf 3342673) (lf 855785090444673080) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7158066364012550996100) (lf 837764097751072812) (lf 1044949469739319376) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 8486430111093989425198) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784583) (lf 1022418282294476848) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023603) (lf 8560117997202043240474) (lf 2023603) (lf 2023603))) (node (node (lf 9961593105863934074890) (lf 138547391594550) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 11363716797751540088852) (lf 1135033558256894006) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 6376071255) (lf 720652912367501324) (lf 6376071255) (lf 6376071255)) (node (lf 9445872513900345131196) (lf 7674737335355692335136) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698111115) (lf 138546787303429) (lf 14698111115) (lf 14698111115)) (node (lf 8523341879) (lf 1117005965339312206) (lf 8523341879) (lf 8523341879)) (node (lf 827491) (lf 720654011879129102) (lf 827491) (lf 827491)) (node (lf 3457325) (lf 1153049059096592422) (lf 3457325) (lf 3457325))) (node (node (lf 1035923583015338118) (lf 918828887084285996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 1022431474018287628) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 936836688792256532) (lf 1958115) (lf 1958115)) (node (lf 3244381) (lf 8191327247407931654200) (lf 3244381) (lf 3244381)))) (node (node (node (lf 9740205152083657228292) (lf 1116987274514333740) (lf 9740205152083657228292) (lf 9740205152083657228292)) (node (lf 105015240155307) (lf 9150620984139798331438) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609439695047) (lf 140752723574840) (lf 122609439695047) (lf 122609439695047)) (node (lf 2023543) (lf 6493992592248802672672) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 1135009369739460666) (lf 5436219409) (lf 5436219409)) (node (lf 8120639513) (lf 927843785336537146) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 8560081960708442816524) (lf 1794139) (lf 1794139)) (node (lf 140204310257855) (lf 8560289137286418513952) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 270351) (lf 1144034161046044762) (lf 270351) (lf 270351)) (node (lf 139650796044462) (lf 9372081009808703979598) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563297027211302) (lf 8191147080333092323342) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359035) (lf 8191210149419573297200) (lf 3359035) (lf 3359035))) (node (node (lf 11879653541) (lf 918828887755554860) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 124806381305876) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 1044931877552914452) (lf 8389501005) (lf 8389501005)) (node (lf 3539303) (lf 1153030368875036732) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1138699) (lf 981880385204600878) (lf 1138699) (lf 1138699)) (node (lf 3288719405) (lf 112155958018102) (lf 3288719405) (lf 3288719405)) (node (lf 62127843418129) (lf 1022439174492110918) (lf 62127843418129) (lf 62127843418129)) (node (lf 13872496543863466164312) (lf 7305703374689027883040) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5570256915) (lf 1135019265344110668) (lf 5570256915) (lf 5570256915)) (node (lf 103916399583387) (lf 1135009369001066554) (lf 103916399583387) (lf 103916399583387)) (node (lf 191323345494092) (lf 8191246158425383026700) (lf 191323345494092) (lf 191323345494092)) (node (lf 3514795) (lf 828752497564123172) (lf 3514795) (lf 3514795))) (node (node (lf 1319057) (lf 126451354222597) (lf 1319057) (lf 1319057)) (node (lf 1441185969645944864) (lf 138546787516502) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 66528037642341) (lf 8191210130727875624974) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260741) (lf 1153040263674527792) (lf 3260741) (lf 3260741))) (node (node (lf 12550774955) (lf 1135001672419557420) (lf 12550774955) (lf 12550774955)) (node (lf 14698537163) (lf 1022407286104293408) (lf 14698537163) (lf 14698537163)) (node (lf 8523735087) (lf 999907975236206612) (lf 8523735087) (lf 8523735087)) (node (lf 3424627) (lf 1153040264614051902) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1153035867104346182) (lf 1204357)) (node (lf 95119232770189) (lf 95665028251694) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1022431475628900388) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 8191075029336124031002) (lf 974931) (lf 974931))) (node (node (lf 9887797121270329483268) (lf 119852807667717) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3959873587) (lf 119853479051318) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 792710503452540940) (lf 14698569923) (lf 14698569923)) (node (lf 1007675) (lf 8191201133424225517600) (lf 1007675) (lf 1007675))) (node (node (lf 5972959257) (lf 1144027563976278094) (lf 5972959257) (lf 5972959257)) (node (lf 12685107373) (lf 9298140910026889052236) (lf 12685107373) (lf 12685107373)) (node (lf 17248805073) (lf 7305604285601620901902) (lf 17248805073) (lf 17248805073)) (node (lf 3162391) (lf 1153022670817132582) (lf 3162391) (lf 3162391))) (node (node (lf 56628540153895) (lf 1144050653854679160) (lf 56628540153895) (lf 56628540153895)) (node (lf 47834058006599) (lf 1135033558256975974) (lf 47834058006599) (lf 47834058006599)) (node (lf 892971) (lf 1044913185855602702) (lf 892971) (lf 892971)) (node (lf 3178841) (lf 7674728341350577111096) (lf 3178841) (lf 3178841)))) (node (node (node (lf 303109) (lf 927836090164428844) (lf 1153049061915164752) (lf 303109)) (node (lf 8707709976289488437388) (lf 981880382318886958) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465414) (lf 1022431476434206768) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1728691) (lf 7969849208440028119066) (lf 1728691) (lf 1728691))) (node (node (lf 927837190414786694) (lf 927843786745823290) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 4228309043) (lf 139646433361974) (lf 4228309043) (lf 4228309043)) (node (lf 103367511432038939215151174) (lf 6493992581253686394892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089087) (lf 1153030366995988512) (lf 2089087) (lf 2089087))) (node (node (lf 12684894363) (lf 139646903238742) (lf 12684894363) (lf 12684894363)) (node (lf 34638576148527) (lf 9298140911126400680014) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892579) (lf 6493992582353198022670) (lf 1892579) (lf 1892579)) (node (lf 3408175) (lf 7969822198936891752496) (lf 3408175) (lf 3408175))) (node (node (lf 3825541159) (lf 94565516623916) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 1022407284896333838) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 1044923081459761172) (lf 1859755) (lf 1859755)) (node (lf 3514795) (lf 140749837140024) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 1144008871808172037) (lf 1646727) (lf 1646727)) (node (lf 105015240155279) (lf 9372080992216517935150) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405532684431) (lf 1022425979681292348) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147447) (lf 7231862355198526914592) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940559) (lf 927853682350473292) (lf 14026940559) (lf 14026940559)) (node (lf 136351858360472) (lf 981886979388653626) (lf 136351858360472) (lf 136351858360472)) (node (lf 104576584825608357357961242) (lf 7231952416195958210572) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881521099733975230) (lf 8560036937906308562980) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 221199) (lf 7517011973) (lf 221199) (lf 221199)) (node (lf 4228358201) (lf 1117012562409111638) (lf 4228358201) (lf 4228358201)) (node (lf 9076870068535266394278) (lf 7305739393590442262542) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506491) (lf 882802290162434096) (lf 3506491) (lf 3506491))) (node (node (lf 15637815465) (lf 9298077842039919706156) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 124807320944660) (lf 15638143177) (lf 15638143177)) (node (lf 16980484269) (lf 936849882931986452) (lf 16980484269) (lf 16980484269)) (node (lf 3391851) (lf 8191327249606954909756) (lf 3391851) (lf 3391851)))) (node (node (node (lf 5033271307) (lf 1035923580733145134) (lf 5033271307) (lf 5033271307)) (node (lf 7583703087) (lf 1117004865827602486) (lf 7583703087) (lf 7583703087)) (node (lf 12396716465226540187664) (lf 1022439175163199568) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141303956300009) (lf 8191147090228696973344) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1243006692703223812) (lf 113258623844430) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9224227824150620029098) (lf 9298276008120105762874) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376087639) (lf 140746884349964) (lf 6376087639) (lf 6376087639)) (node (lf 3211529) (lf 1153024869706203172) (lf 3211529) (lf 3211529))) (node (node (lf 12013838499) (lf 1117019160351539302) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1144052852273938518) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642313) (lf 8191237152325639897102) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342663) (lf 8560289146082511536176) (lf 3342663) (lf 3342663))) (node (node (lf 11745452171) (lf 9298140892434703007788) (lf 11745452171) (lf 11745452171)) (node (lf 8043708269824413548682) (lf 846764697520144416) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 140751447654420) (lf 16040911023) (lf 16040911023)) (node (lf 3375481) (lf 1153043563148984382) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 999907975236386886) (lf 1204359)) (node (lf 103915728511117) (lf 837765193974366254) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 1022413883576811558) (lf 130305886822541) (lf 130305886822541)) (node (lf 111830139851395718072385586) (lf 7010555466210603302938) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11611021453) (lf 8926298166) (lf 11611021453) (lf 11611021453)) (node (lf 3825623077) (lf 1144034160575987766) (lf 3825623077) (lf 3825623077)) (node (lf 134154915823812) (lf 999876089398591500) (lf 134154915823812) (lf 134154915823812)) (node (lf 2056379) (lf 7674701306558673305632) (lf 2056379) (lf 2056379))) (node (node (lf 14564139161) (lf 8926298198) (lf 14564139161) (lf 14564139161)) (node (lf 138551150198956) (lf 1117004865827799116) (lf 138551150198956) (lf 138551150198956)) (node (lf 14564335777) (lf 6493974567954688507918) (lf 14564335777) (lf 14564335777)) (node (lf 3260709) (lf 1153025969352065062) (lf 3260709) (lf 3260709))) (node (node (lf 10847144907794660253730) (lf 783720896786710572) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12027664488512367419458) (lf 9372081032898448162936) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 811051) (lf 1153049057485979662) (lf 811051) (lf 811051)) (node (lf 3342681) (lf 7674737348549831868472) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1613957) (lf 981879285692973100) (lf 140752387293276) (lf 1613957)) (node (lf 34637904994343) (lf 1135002771931185198) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644899552838074382) (lf 140752723509296) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121131109) (lf 8191246166121964421146) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214731791) (lf 102263641784378) (lf 2214731791) (lf 2214731791)) (node (lf 466999) (lf 918836584336949306) (lf 466999) (lf 466999)) (node (lf 12691900403601495359512) (lf 1153011673955860492) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544365527102) (lf 8560226086891635212320) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12617777306) (lf 119854284357637) (lf 12617777306) (lf 12617777306)) (node (lf 69823216705583) (lf 1135020364117344334) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280644) (lf 1153011674090078222) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375413) (lf 7674692308155511570480) (lf 3375413) (lf 3375413))) (node (node (lf 7046766629) (lf 7527109346167288709164) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 891790799799894030) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 936838887815544852) (lf 1941613) (lf 1941613)) (node (lf 3457381) (lf 7674701321951836094524) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1646725) (lf 95666571755566) (lf 1646725) (lf 1646725)) (node (lf 131404458745999) (lf 981886979388424246) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297806) (lf 103360737542204) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986798679) (lf 6494001599448057430048) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879587985) (lf 981896877879017548) (lf 11879587985) (lf 11879587985)) (node (lf 94905178124558541550665770) (lf 1116994970223034426) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126021967331868874) (lf 1153022669072302092) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17249067261) (lf 7231916400593078714404) (lf 17249067261) (lf 17249067261))) (node (node (lf 516111) (lf 136348368306276) (lf 516111) (lf 516111)) (node (lf 4228325409) (lf 7517012054) (lf 4228325409) (lf 4228325409)) (node (lf 1908841) (lf 8560117990604973473806) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 8191246178216592326704) (lf 3408193) (lf 3408193))) (node (node (lf 3154485291) (lf 927836088755142700) (lf 3154485291) (lf 3154485291)) (node (lf 6107553867) (lf 124809468690452) (lf 6107553867) (lf 6107553867)) (node (lf 7584211047) (lf 882808885621522452) (lf 7584211047) (lf 7584211047)) (node (lf 3375473) (lf 1153043563014766652) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10403029131) (lf 1116988374025961518) (lf 10403029131) (lf 10403029131)) (node (lf 7583703081) (lf 981897974504865846) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 140753058463843) (lf 14027448465) (lf 14027448465)) (node (lf 141303956185273) (lf 7010591498306157215776) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 712723) (lf 113256409186309) (lf 712723) (lf 712723)) (node (lf 9224227823600260169882) (lf 8043708269816829296716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 720654007852498958) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326217) (lf 7674737337554715590692) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 1135033558995271782) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 1135026961187209306) (lf 13624713411) (lf 13624713411)) (node (lf 136904835915977) (lf 891790797719519246) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490125) (lf 7674692312553558081592) (lf 3490125) (lf 3490125))) (node (node (lf 33538393350181) (lf 1035922479812231212) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458688581) (lf 1022431475360464928) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856716849) (lf 1044957166320730132) (lf 62129856716849) (lf 62129856716849)) (node (lf 3473785) (lf 8560181070686570725444) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 8560262135479863541828) (lf 286725)) (node (lf 90673421238059478307651620) (lf 9372062976718496792620) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132458639373) (lf 140752723378208) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312605488510795824) (lf 6936696432321592819738) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13624270987) (lf 1144009971924451374) (lf 13624270987) (lf 13624270987)) (node (lf 797232803100295312) (lf 119852807929910) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107619411) (lf 6493893502061884063756) (lf 6107619411) (lf 6107619411)) (node (lf 9445854497302812229816) (lf 828750298540867616) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270361) (lf 113258758275150) (lf 270361) (lf 270361)) (node (lf 4094124077) (lf 1035940071327055948) (lf 4094124077) (lf 4094124077)) (node (lf 17114587355) (lf 999877188910219278) (lf 17114587355) (lf 17114587355)) (node (lf 3211535) (lf 1153043561404153892) (lf 3211535) (lf 3211535))) (node (node (lf 774711505958748292) (lf 138547525812336) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 11953832472922519257092) (lf 1117019159478976612) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1117020816129196200) (lf 8191291195521168441358) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3211601) (lf 7305766438277950718008) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335443) (lf 94561624227845) (lf 8560262142076933308496) (lf 1335443)) (node (lf 130303739076749) (lf 9298077843139431333934) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027648652) (lf 1022435873809694758) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007219) (lf 7010591495007622332442) (lf 2007219) (lf 2007219))) (node (node (lf 5301739535) (lf 136348368306230) (lf 5301739535) (lf 5301739535)) (node (lf 7852040213) (lf 139646433263670) (lf 7852040213) (lf 7852040213)) (node (lf 16376332484) (lf 6789122472035066576908) (lf 16376332484) (lf 16376332484)) (node (lf 114852565098911132447113276) (lf 7674728328156437577760) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550627475) (lf 9060614230) (lf 12550627475) (lf 12550627475)) (node (lf 8523341883) (lf 981897974504931406) (lf 8523341883) (lf 8523341883)) (node (lf 140752388292768) (lf 7305631307199385174030) (lf 140752388292768) (lf 140752388292768)) (node (lf 3326247) (lf 1153035864956862502) (lf 3326247) (lf 3326247))) (node (node (lf 8486285992611741450374) (lf 9150368781461153497132) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 1022413881831981068) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056429) (lf 846764694902669332) (lf 2056429) (lf 2056429)) (node (lf 3490139) (lf 8191291218610912624696) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598021) (lf 94566926385196) (lf 598021) (lf 598021)) (node (lf 91277957943850287122169870) (lf 95665028628526) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 846777893270290488) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980582645) (lf 8560289133987883630618) (lf 16980582645) (lf 16980582645))) (node (node (lf 5435957261) (lf 102263641997370) (lf 5435957261) (lf 5435957261)) (node (lf 466985) (lf 927843783591706682) (lf 466985) (lf 466985)) (node (lf 16711885001) (lf 7674638245168773726220) (lf 16711885001) (lf 16711885001)) (node (lf 141304358887647) (lf 999887084515459104) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2214813711) (lf 1135026961187028997) (lf 2214813711) (lf 2214813711)) (node (lf 8523341871) (lf 1144027563506401358) (lf 8523341871) (lf 8523341871)) (node (lf 57731273252903) (lf 6789194530728616263694) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 7305766433879904206896) (lf 3408183) (lf 3408183))) (node (node (lf 11879653543) (lf 9297996777246626889772) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 124805307432980) (lf 14564270279) (lf 14564270279)) (node (lf 8389501029) (lf 882802288551657492) (lf 8389501029) (lf 8389501029)) (node (lf 3424615) (lf 1153029269363392572) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646745) (lf 927837189676056622) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715618958) (lf 1135009369000722486) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434573) (lf 1022431477373730878) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114783975) (lf 6936768493214165762080) (lf 17114783975) (lf 17114783975))) (node (node (lf 172051) (lf 112159246647372) (lf 172051) (lf 172051)) (node (lf 105016045559979) (lf 9298140900131284402234) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725718605901) (lf 1153025967607234572) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227907) (lf 7010591500505180471332) (lf 3227907) (lf 3227907))) (node (node (lf 270361) (lf 139646433263621) (lf 270361) (lf 270361)) (node (lf 3825606689) (lf 1117019159478976598) (lf 3825606689) (lf 3825606689)) (node (lf 62129454243913) (lf 1153024868229808142) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490115) (lf 8560226095687728234544) (lf 3490115) (lf 3490115))) (node (node (lf 3959775267) (lf 1035922479141011500) (lf 3959775267) (lf 3959775267)) (node (lf 14698520779) (lf 846761398985261082) (lf 14698520779) (lf 14698520779)) (node (lf 7449927759) (lf 936856480001851412) (lf 7449927759) (lf 7449927759)) (node (lf 3506545) (lf 1153035866567475262) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 548899) (lf 3539325) (lf 936857580318883910) (lf 548899)) (node (lf 103915728511147) (lf 95663283421230) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939107644646129676) (lf 846766896543399972) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958547) (lf 7674566195271317061658) (lf 958547) (lf 958547))) (node (node (lf 9887652990688889487364) (lf 113258757996598) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 136347495612470) (lf 1466419) (lf 1466419)) (node (lf 1794259) (lf 8559928838321111941132) (lf 1794259) (lf 1794259)) (node (lf 1024123) (lf 7010609512704666730528) (lf 1024123) (lf 1024123))) (node (node (lf 3825410069) (lf 1135020364721520718) (lf 3825410069) (lf 3825410069)) (node (lf 1024061) (lf 1144026463994560588) (lf 1024061) (lf 1024061)) (node (lf 14967054545) (lf 6493947546356924235790) (lf 14967054545) (lf 14967054545)) (node (lf 3277077) (lf 6936804525309719674918) (lf 3277077) (lf 3277077))) (node (node (lf 94569275629700) (lf 1135043454465704056) (lf 94569275629700) (lf 94569275629700)) (node (lf 13758963909) (lf 1135043453861691492) (lf 13758963909) (lf 13758963909)) (node (lf 893027) (lf 8560262105793049591822) (lf 893027) (lf 893027)) (node (lf 3408215) (lf 8191210153817619808312) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1089541) (lf 918828887084204037) (lf 140751447752784) (lf 1089541)) (node (lf 8707655931444491223180) (lf 927837188266770478) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523106831) (lf 846773493613166640) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056403) (lf 1153022670011826202) (lf 2056403) (lf 2056403))) (node (node (lf 783705509597364358) (lf 138547525812278) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11363716799950563344404) (lf 1144040757645852726) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 5973401671) (lf 8191075021639542636556) (lf 5973401671) (lf 5973401671)) (node (lf 1153060609606975676) (lf 7969885240535582031904) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698373275) (lf 138547391594582) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 1135020364117229646) (lf 516143) (lf 516143)) (node (lf 843875) (lf 8191075022739054264334) (lf 843875) (lf 843875)) (node (lf 3506477) (lf 7010591507102250238000) (lf 3506477) (lf 3506477))) (node (node (lf 1384489) (lf 94563771793452) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 124804099375118) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 972865486348091412) (lf 1958091) (lf 1958091)) (node (lf 3277149) (lf 1153040264211398712) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1187975) (lf 1116987274648551468) (lf 1187975) (lf 1187975)) (node (lf 97318524510351) (lf 9298194936729743179822) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 855787289937690684) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523817079) (lf 6789140497428692369440) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731956877) (lf 1144016568389681157) (lf 9731956877) (lf 9731956877)) (node (lf 12416516248) (lf 9150512904345811009594) (lf 12416516248) (lf 12416516248)) (node (lf 52233044189267) (lf 1153018271025725452) (lf 52233044189267) (lf 52233044189267)) (node (lf 140203773386943) (lf 1153043561135718432) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 516129) (lf 1144034161180262490) (lf 516129) (lf 516129)) (node (lf 17047216314) (lf 119853479051350) (lf 17047216314) (lf 17047216314)) (node (lf 131407277777095) (lf 8560081961807954444302) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391803) (lf 8560145030894435418160) (lf 3391803) (lf 3391803))) (node (node (lf 12416524453) (lf 8043699245025388494892) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 124806918242324) (lf 15638012101) (lf 15638012101)) (node (lf 8389500973) (lf 140749299908628) (lf 8389500973) (lf 8389500973)) (node (lf 3228009) (lf 8191291220809935880252) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1006739467) (lf 981880385338818606) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688749) (lf 981896874993221686) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716465226540220488) (lf 1044959921408114758) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13872496543863466164280) (lf 7674638256163890004000) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013756563) (lf 1144026463994478597) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 1144016568390025274) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 1153030365653811212) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 8191183121224739258404) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 126452763590758) (lf 2617548835) (lf 2617548835)) (node (lf 1441185969377509408) (lf 139646433362006) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 62129454227529) (lf 1153025967741452302) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342661) (lf 999895880608481328) (lf 3342661) (lf 3342661))) (node (node (lf 11611234443) (lf 1144008871808516140) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 1022408385615937568) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 140750776483860) (lf 7449731119) (lf 7449731119)) (node (lf 3506547) (lf 999903577189875774) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 8191327255104513048646) (lf 1335429)) (node (lf 103915460059277) (lf 1116988373153005614) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323589) (lf 124805576359972) (lf 130306155323589) (lf 130306155323589)) (node (lf 974899) (lf 1153009475872096282) (lf 974899) (lf 974899))) (node (node (lf 11610988683) (lf 119855693643830) (lf 11610988683) (lf 11610988683)) (node (lf 12550824099) (lf 119854284357686) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 828739301008375820) (lf 14698569875) (lf 14698569875)) (node (lf 2072827) (lf 8560136014899087638560) (lf 2072827) (lf 2072827))) (node (node (lf 5973155865) (lf 1144027564110495822) (lf 5973155865) (lf 5973155865)) (node (lf 139100906021037) (lf 9371927886321861476428) (lf 139100906021037) (lf 139100906021037)) (node (lf 14966988961) (lf 8191048001141289992206) (lf 14966988961) (lf 14966988961)) (node (lf 3277079) (lf 1153024869840420902) (lf 3277079) (lf 3277079))) (node (node (lf 56628540137507) (lf 1144052852273938437) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630151028807) (lf 9298276032309361573990) (lf 56630151028807) (lf 56630151028807)) (node (lf 909411) (lf 140747018567694) (lf 909411) (lf 909411)) (node (lf 3211609) (lf 8191237175415384080440) (lf 3211609) (lf 3211609)))) (node (node (node (lf 565253) (lf 927836090298646572) (lf 999917870841036888) (lf 565253)) (node (lf 1433647) (lf 1035923578652639278) (lf 1433647) (lf 1433647)) (node (lf 100949364581849158054887438) (lf 936845487771353136) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9224480056518695862450) (lf 8191210137324945391642) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 927837190347636870) (lf 927843786880041018) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4228309031) (lf 1135043453861691446) (lf 4228309031) (lf 4228309031)) (node (lf 1777753) (lf 6789140486433576091660) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529118) (lf 7969930276531855818784) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12684845197) (lf 139647037456470) (lf 12684845197) (lf 12684845197)) (node (lf 4228341815) (lf 9371927887421373104206) (lf 4228341815) (lf 4228341815)) (node (lf 1859779) (lf 6789140487533087719438) (lf 1859779) (lf 1859779)) (node (lf 3440943) (lf 8191183127821809025072) (lf 3440943) (lf 3440943))) (node (node (lf 7046766631) (lf 1116987273641377836) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 792711606386950158) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 140748226035732) (lf 2056395) (lf 2056395)) (node (lf 3375461) (lf 8560289150480558047288) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1187973) (lf 1144008872278605868) (lf 1187973) (lf 1187973)) (node (lf 131403519221903) (lf 918836583665713206) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297862) (lf 936852083230507068) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523800679) (lf 7674584212968361459744) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715085) (lf 927853682484691020) (lf 10805715085) (lf 10805715085)) (node (lf 136351858360472) (lf 102261292974138) (lf 136351858360472) (lf 136351858360472)) (node (lf 104576584825608357357895706) (lf 7674674273965792755724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881521099197104318) (lf 6789194542823244169252) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 516123) (lf 8926396516) (lf 516123) (lf 516123)) (node (lf 4228358193) (lf 1135026961187029078) (lf 4228358193) (lf 4228358193)) (node (lf 8781695141208057757862) (lf 7674674275065304383502) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522875) (lf 8191237171017337569328) (lf 3522875) (lf 3522875))) (node (node (lf 15637881001) (lf 927836087010312236) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 124807857881108) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 999900278654697492) (lf 15906480301) (lf 15906480301)) (node (lf 3457387) (lf 1153040264479834172) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1812062219) (lf 1035923580867362862) (lf 1812062219) (lf 1812062219)) (node (lf 3288703017) (lf 1135019264605519926) (lf 3288703017) (lf 3288703017)) (node (lf 12396716465226405969936) (lf 1044959922079203408) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303956283625) (lf 8560081971703559094304) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 450585) (lf 113258758062158) (lf 450585) (lf 450585)) (node (lf 9224227824150620029082) (lf 9372062984415078187066) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451407) (lf 1153043559793541132) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227913) (lf 1153025969217847332) (lf 3227913) (lf 3227913))) (node (node (lf 11476983971) (lf 1117019160485757030) (lf 11476983971) (lf 11476983971)) (node (lf 5570601027) (lf 119854284439642) (lf 5570601027) (lf 5570601027)) (node (lf 66528037642281) (lf 8560172033800502018062) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375437) (lf 1153043562209460272) (lf 3375437) (lf 3375437))) (node (node (lf 12550758563) (lf 9371927868729675431980) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 1022420480244023328) (lf 1679437) (lf 1679437)) (node (lf 17114718415) (lf 999917870841004052) (lf 17114718415) (lf 17114718415)) (node (lf 3408249) (lf 1153049060707205182) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335431) (lf 9060139013) (lf 8560289158177139441734) (lf 1335431)) (node (lf 130304812916909) (lf 9297996778346138517550) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062963875027697860) (lf 1022418281623388198) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023669) (lf 7231916395095520575514) (lf 2023669) (lf 2023669))) (node (node (lf 13758505101) (lf 126452897726518) (lf 13758505101) (lf 13758505101)) (node (lf 4094107685) (lf 126450683117622) (lf 4094107685) (lf 4094107685)) (node (lf 14497235140) (lf 140746883760140) (lf 14497235140) (lf 14497235140)) (node (lf 2072701) (lf 7969849211738563002400) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 9060515926) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1144026463994675276) (lf 1564735) (lf 1564735)) (node (lf 17248755873) (lf 6789122473134578204686) (lf 17248755873) (lf 17248755873)) (node (lf 3309861) (lf 7674728331454972461094) (lf 3309861) (lf 3309861))) (node (node (lf 10847144912193109426215) (lf 7527055302971760164908) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12027736550504451858498) (lf 124803965157388) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 614443) (lf 720660604922314772) (lf 614443) (lf 614443)) (node (lf 3359067) (lf 7969885253729721565240) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1171591) (lf 94564711235589) (lf 140753058463836) (lf 1171591)) (node (lf 26941189316623) (lf 981880383795314734) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300615) (lf 140749300523056) (lf 114912858300615) (lf 114912858300615)) (node (lf 991349) (lf 1153030366593335322) (lf 991349) (lf 991349))) (node (node (lf 3288473615) (lf 981886982274367546) (lf 3288473615) (lf 3288473615)) (node (lf 8120639543) (lf 918836585276473402) (lf 8120639543) (lf 8120639543)) (node (lf 1549304248486395928) (lf 7674593209172499939340) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 115457101795695841518534718) (lf 1153035864554209312) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 103364831690892) (lf 119855693824090) (lf 103364831690892) (lf 103364831690892)) (node (lf 8523341883) (lf 1144027563506303054) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280612) (lf 7010510423617259749390) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391797) (lf 8191201142220318539824) (lf 3391797) (lf 3391797))) (node (node (lf 3825606697) (lf 7600896322462261133356) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 936826794463068174) (lf 7047094345) (lf 7047094345)) (node (lf 7584194661) (lf 1044925280483049492) (lf 7584194661) (lf 7584194661)) (node (lf 3506533) (lf 8191210156016643063868) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1253521) (lf 837765197262700590) (lf 1253521) (lf 1253521)) (node (lf 7010555477762724118670) (lf 102261292744758) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092566125265038) (lf 124807186972732) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798647) (lf 6789149504627947126816) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027071633) (lf 112156897542149) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124558541550665754) (lf 1135009369000951866) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331868826) (lf 7010609501709550452748) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17249067257) (lf 7674638258362913259556) (lf 17249067257) (lf 17249067257))) (node (node (lf 778255) (lf 136348502524004) (lf 778255) (lf 778255)) (node (lf 4228259873) (lf 136347495727190) (lf 4228259873) (lf 4228259873)) (node (lf 62129454243941) (lf 1153022669206519822) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440961) (lf 8560181059691454447664) (lf 3440961) (lf 3440961))) (node (node (lf 3959791659) (lf 9150512896649229615148) (lf 3959791659) (lf 3959791659)) (node (lf 6107521091) (lf 127558583386132) (lf 6107521091) (lf 6107521091)) (node (lf 8523751535) (lf 1044938474622779412) (lf 8523751535) (lf 8523751535)) (node (lf 3408241) (lf 1153049060572987452) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11476770955) (lf 1135002771930857477) (lf 11476770955) (lf 11476770955)) (node (lf 7583703057) (lf 113256409186358) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 140753059471464) (lf 14027432137) (lf 14027432137)) (node (lf 141303956054201) (lf 7231952427191074488352) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 712759) (lf 113258623959118) (lf 712759) (lf 712759)) (node (lf 1548349) (lf 9150512914241415659596) (lf 1548349) (lf 1548349)) (node (lf 6376054863) (lf 792711602964168718) (lf 6376054863) (lf 6376054863)) (node (lf 3195149) (lf 8191291207615796346916) (lf 3195149) (lf 3195149))) (node (node (lf 6778298403) (lf 1144040757645852677) (lf 6778298403) (lf 6778298403)) (node (lf 13624729795) (lf 1144034160576168026) (lf 13624729795) (lf 13624729795)) (node (lf 136904835915945) (lf 8191246159524894654478) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408207) (lf 846777891189915704) (lf 3408207) (lf 3408207))) (node (node (lf 26941055082509) (lf 9150620983040286703660) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 1022435873407041568) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722499121) (lf 140752387293204) (lf 62129722499121) (lf 62129722499121)) (node (lf 3187075) (lf 7969930296323065118788) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 140750642446404) (lf 548869)) (node (lf 90673421238059478307651596) (lf 9372080991117006307372) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 1022408385884373028) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577312605488242360368) (lf 7010483408616565243930) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11476885643) (lf 102263641554998) (lf 11476885643) (lf 11476885643)) (node (lf 97318457409680) (lf 6711590966) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839151123) (lf 7305550241306580729868) (lf 5839151123) (lf 5839151123)) (node (lf 9187586568371679461560) (lf 8191183119025716002848) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 466969) (lf 1117005966212005966) (lf 466969) (lf 466969)) (node (lf 8389107771) (lf 112157702930508) (lf 8389107771) (lf 8389107771)) (node (lf 17114587343) (lf 1044913185855012878) (lf 17114587343) (lf 17114587343)) (node (lf 3178773) (lf 6789194543922755797030) (lf 3178773) (lf 3178773))) (node (node (lf 774711505958748292) (lf 139646903238768) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 11953940559313576148996) (lf 1135033558256894052) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117020816129196200) (lf 8560226076996030562318) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3244369) (lf 7674701319752812838968) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597587) (lf 94566925910060) (lf 1153040265822011472) (lf 1597587)) (node (lf 130304812884109) (lf 927837186521940014) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 1044959919260631078) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 828747000005984282) (lf 2023651) (lf 2023651))) (node (node (lf 5301723147) (lf 136348502523958) (lf 5301723147) (lf 5301723147)) (node (lf 11363716799950966112292) (lf 126451354222646) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 5973401683) (lf 7231844329804901122060) (lf 5973401683) (lf 5973401683)) (node (lf 141304224653501) (lf 882793494069411872) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698111123) (lf 136348368306262) (lf 14698111123) (lf 14698111123)) (node (lf 4228309039) (lf 1035941170838683726) (lf 4228309039) (lf 4228309039)) (node (lf 140752388227232) (lf 7674566188674247294990) (lf 140752388227232) (lf 140752388227232)) (node (lf 3375405) (lf 1153040263003439142) (lf 3375405) (lf 3375405))) (node (node (lf 1035920284480454790) (lf 9297942734051098345516) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1035941177416278150) (lf 846753702403866636) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941707) (lf 855771894291628052) (lf 1941707) (lf 1941707)) (node (lf 3539291) (lf 8560226100085774745656) (lf 3539291) (lf 3539291)))) (node (node (node (lf 335889) (lf 94567060602924) (lf 335889) (lf 335889)) (node (lf 91277957943850287122137102) (lf 1116988373153382446) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609573945487) (lf 1022431476971077688) (lf 122609573945487) (lf 122609573945487)) (node (lf 2040053) (lf 1153043560733065242) (lf 2040053) (lf 2040053))) (node (node (lf 3288604689) (lf 1116994971095728186) (lf 3288604689) (lf 3288604689)) (node (lf 466969) (lf 8043708259921224646714) (lf 466969) (lf 466969)) (node (lf 16711885001) (lf 792710506405560332) (lf 16711885001) (lf 16711885001)) (node (lf 141304358887615) (lf 1044923081460252704) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 4228128795) (lf 1135026961791287386) (lf 4228128795) (lf 4228128795)) (node (lf 140200551866543) (lf 9298276019115222040654) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 7010555459613533536270) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424567) (lf 7674701315354766327856) (lf 3424567) (lf 3424567))) (node (node (lf 12416524455) (lf 9371783753541599313964) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 124805575901204) (lf 15638012103) (lf 15638012103)) (node (lf 7315693645) (lf 936845484885409812) (lf 7315693645) (lf 7315693645)) (node (lf 3457383) (lf 7969885255928744820796) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1646761) (lf 927837189810274350) (lf 1646761) (lf 1646761)) (node (lf 8781505959233624260750) (lf 1144016568389681206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523155985) (lf 1022431477910601798) (lf 44535523155985) (lf 44535523155985)) (node (lf 2039929) (lf 7010555469509138186272) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 1117004866700378188) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559963) (lf 102262098395194) (lf 105016045559963) (lf 105016045559963)) (node (lf 191321265094732) (lf 1153029266142167052) (lf 191321265094732) (lf 191321265094732)) (node (lf 3260675) (lf 7231952429390097743908) (lf 3260675) (lf 3260675))) (node (node (lf 270353) (lf 139646903238756) (lf 270353) (lf 270353)) (node (lf 1441185969646010416) (lf 1135033558256894038) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 62129454243881) (lf 7305766415188206534670) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195205) (lf 1153035865627951152) (lf 3195205) (lf 3195205))) (node (node (lf 3959775243) (lf 94565516886060) (lf 3959775243) (lf 3959775243)) (node (lf 13758980235) (lf 1022420479841370138) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 140750642249748) (lf 7449927727) (lf 7449927727)) (node (lf 3359091) (lf 8191327250706466537534) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 9518817198302440800260) (lf 3359103) (lf 8191291226307494019142) (lf 9518817198302440800260)) (node (lf 97318390292621) (lf 95664222945326) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 1022420480512458788) (lf 114912724082885) (lf 114912724082885)) (node (lf 958515) (lf 7969714100451206758426) (lf 958515) (lf 958515))) (node (node (lf 9887797105876965343236) (lf 8926183478) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 450611) (lf 138546787303478) (lf 450611) (lf 450611)) (node (lf 1728707) (lf 1152999579327774732) (lf 1728707) (lf 1728707)) (node (lf 1040507) (lf 7231970441589584003104) (lf 1040507) (lf 1040507))) (node (node (lf 5972893717) (lf 1135020364855738446) (lf 5972893717) (lf 5972893717)) (node (lf 8389107757) (lf 981896875664425036) (lf 8389107757) (lf 8389107757)) (node (lf 17248805081) (lf 7010456380421731205134) (lf 17248805081) (lf 17248805081)) (node (lf 3293461) (lf 7010591501604692099110) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 1135043454599921784) (lf 1368103) (lf 1368103)) (node (lf 918844288368394372) (lf 1144050653250650212) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1007725) (lf 1153040261392826382) (lf 1007725) (lf 1007725)) (node (lf 3424599) (lf 8560145035292481929272) (lf 3424599) (lf 3424599)))) (node (node (node (lf 106501) (lf 918828891043889196) (lf 8560289163674697580624) (lf 106501)) (node (lf 8707709976289488486540) (lf 9150512897748741242926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232238784527) (lf 1022425978875985968) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859795) (lf 8560136011600552755226) (lf 1859795) (lf 1859795))) (node (node (lf 927820697673220230) (lf 139646903238710) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228325431) (lf 136347495825462) (lf 4228325431) (lf 4228325431)) (node (lf 6376054867) (lf 8560009903114404757516) (lf 6376054867) (lf 6376054867)) (node (lf 1153060609606910140) (lf 8191246169420499304480) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 981886983751221386) (lf 138547525812310) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8523341871) (lf 1144027563506188366) (lf 8523341871) (lf 8523341871)) (node (lf 811075) (lf 8560009904213916385294) (lf 811075) (lf 811075)) (node (lf 3522861) (lf 7231952435987167510576) (lf 3522861) (lf 3522861))) (node (node (lf 2751782949) (lf 981879282806997036) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 1022401787338113038) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 87967104499732) (lf 1958059) (lf 1958059)) (node (lf 3342685) (lf 999900278654992440) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1253511) (lf 1135001673023848492) (lf 1253511) (lf 1253511)) (node (lf 105015240155303) (lf 1135002771931398190) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609439694991) (lf 882808887701962812) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121147495) (lf 6936714450018637217824) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715087) (lf 1144016568860000314) (lf 10805715087) (lf 10805715087)) (node (lf 16644513960) (lf 9298086856935755857978) (lf 16644513960) (lf 16644513960)) (node (lf 52233044189211) (lf 6936804511016068513804) (lf 52233044189211) (lf 52233044189211)) (node (lf 9445881521099734106334) (lf 1153049058693939232) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 778273) (lf 126450683117573) (lf 778273) (lf 778273)) (node (lf 139650796044462) (lf 1035947767908483158) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108608413863) (lf 1153018271159943182) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440955) (lf 1153025970023153712) (lf 3440955) (lf 3440955))) (node (node (lf 15637749925) (lf 918828889500385324) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 103360737280020) (lf 14564335817) (lf 14564335817)) (node (lf 7315497005) (lf 855785088431357972) (lf 7315497005) (lf 7315497005)) (node (lf 3309929) (lf 1153035866433257532) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1812045835) (lf 95666437914670) (lf 1812045835) (lf 1812045835)) (node (lf 3288719401) (lf 112156897542198) (lf 3288719401) (lf 3288719401)) (node (lf 12396576851988690042896) (lf 1044943973456347206) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13872496543863466033208) (lf 7969786161343779700768) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14161240211) (lf 1144026464464650316) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 1135009369001164858) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909938767) (lf 8191291194421656813580) (lf 52232909938767) (lf 52232909938767)) (node (lf 3383707) (lf 8560118002699601379364) (lf 3383707) (lf 3383707))) (node (node (lf 2886000675) (lf 126452897808486) (lf 2886000675) (lf 2886000675)) (node (lf 1441184869865881632) (lf 1135043453861691478) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 62129454227497) (lf 7305793436785970806798) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162439) (lf 1044931877553274928) (lf 3162439) (lf 3162439))) (node (node (lf 11745452195) (lf 981879284283686956) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 1022413883174158368) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 972891874627551252) (lf 17114718439) (lf 17114718439)) (node (lf 3539315) (lf 140750239793214) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 8560262136579375169606) (lf 1597573)) (node (lf 103915728511141) (lf 1135002771930923054) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 1044959919126413348) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 1153012774407028762) (lf 811059) (lf 811059))) (node (node (lf 13758472331) (lf 119855827861558) (lf 13758472331) (lf 13758472331)) (node (lf 12550824083) (lf 1117012562409111606) (lf 12550824083) (lf 12550824083)) (node (lf 14564352197) (lf 855760899175251980) (lf 14564352197) (lf 14564352197)) (node (lf 2089211) (lf 1153024869437767712) (lf 2089211) (lf 2089211))) (node (node (lf 12416458905) (lf 119855693643862) (lf 12416458905) (lf 12416458905)) (node (lf 16980091067) (lf 1035940071327170636) (lf 16980091067) (lf 16980091067)) (node (lf 17248805025) (lf 1153006176531857422) (lf 17248805025) (lf 17248805025)) (node (lf 3522847) (lf 7305766428382346068006) (lf 3522847) (lf 3522847))) (node (node (lf 56628540203047) (lf 1144052852743716988) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834057990211) (lf 9372081023002843512934) (lf 47834057990211) (lf 47834057990211)) (node (lf 909387) (lf 8560289127390813863950) (lf 909387) (lf 909387)) (node (lf 3277145) (lf 8560172056890246201400) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1155205) (lf 94566926172204) (lf 1153043564893814872) (lf 1155205)) (node (lf 26941189349415) (lf 95665028513838) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 1044959919931719728) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 1153025968546758682) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 102260353220613) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 1144050653250650166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882073) (lf 7231862344203410636812) (lf 66526426882073) (lf 66526426882073)) (node (lf 14093884496544902529086) (lf 936836689597956128) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12684894349) (lf 119855693725786) (lf 12684894349) (lf 12684894349)) (node (lf 69823216705591) (lf 113257214672974) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859747) (lf 7674584203072756809742) (lf 1859747) (lf 1859747)) (node (lf 3457327) (lf 8560118009296671146032) (lf 3457327) (lf 3457327))) (node (node (lf 3288670245) (lf 1135001672419295276) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 846754801915494414) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 828752495148040212) (lf 1663147) (lf 1663147)) (node (lf 3391845) (lf 1153043562746331192) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1253509) (lf 1144008872412823596) (lf 1253509) (lf 1253509)) (node (lf 105015105904783) (lf 927843783054671926) (lf 105015105904783) (lf 105015105904783)) (node (lf 8191291231262545068174) (lf 1022431477239513148) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800663) (lf 8560027928508030550048) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456909) (lf 112155958018053) (lf 11879456909) (lf 11879456909)) (node (lf 136351858360472) (lf 1035930175722405946) (lf 136351858360472) (lf 136351858360472)) (node (lf 104576584825607806998102042) (lf 8191183108030599725068) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9408965512754617893054) (lf 6936768495413189017636) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 778267) (lf 9060614244) (lf 778267) (lf 778267)) (node (lf 4228358177) (lf 1144034160575987798) (lf 4228358177) (lf 4228358177)) (node (lf 9076843046387410583718) (lf 828740402936217614) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3350935) (lf 8560172052492199690288) (lf 3350935) (lf 3350935))) (node (node (lf 8560118009301034123428) (lf 927836087949836332) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302231115) (lf 124808529051668) (lf 5302231115) (lf 5302231115)) (node (lf 138554371571884) (lf 1044936275599491092) (lf 138554371571884) (lf 138554371571884)) (node (lf 3539307) (lf 140750105575484) (lf 3539307) (lf 3539307)))) (node (node (node (lf 2885902347) (lf 95666438012974) (lf 2885902347) (lf 2885902347)) (node (lf 3288702993) (lf 1144026463994478646) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 124809468690524) (lf 14027448525) (lf 14027448525)) (node (lf 141303956283577) (lf 1153018272367902752) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 712729) (lf 981897977390645326) (lf 712729) (lf 712729)) (node (lf 9224227824150619963546) (lf 9372080998813587701818) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087631) (lf 1153049057351761932) (lf 6376087631) (lf 6376087631)) (node (lf 3260681) (lf 7674728330355460833316) (lf 3260681) (lf 3260681))) (node (node (lf 12013854883) (lf 1135033558256893957) (lf 12013854883) (lf 12013854883)) (node (lf 97322144410151951708749891) (lf 1117012562409193562) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108807751456828358694338600) (lf 1153029266276384782) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440973) (lf 1153049059767681072) (lf 3440973) (lf 3440973))) (node (node (lf 12550758539) (lf 94565517000748) (lf 12550758539) (lf 12550758539)) (node (lf 44535388921925) (lf 1022421579755667488) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718383) (lf 140751984590868) (lf 17114718383) (lf 17114718383)) (node (lf 3424633) (lf 7674737355146901635140) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597575) (lf 139647037456389) (lf 1153043563685855302) (lf 1597575)) (node (lf 130304007577741) (lf 9371783754641110941742) (lf 130304007577741) (lf 130304007577741)) (node (lf 936861435992506508) (lf 846767996055027750) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056437) (lf 8191147086930162090010) (lf 2056437) (lf 2056437))) (node (node (lf 13758734477) (lf 7516635141) (lf 13758734477) (lf 13758734477)) (node (lf 4094107669) (lf 7517012022) (lf 4094107669) (lf 4094107669)) (node (lf 16376332498) (lf 6493947545257412608012) (lf 16376332498) (lf 16376332498)) (node (lf 14020088513050675347548) (lf 8191210140623480274976) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3959644179) (lf 126452897726550) (lf 3959644179) (lf 3959644179)) (node (lf 4228341815) (lf 9150621000632472748108) (lf 4228341815) (lf 4228341815)) (node (lf 17248690337) (lf 6936696425724523053070) (lf 17248690337) (lf 17248690337)) (node (lf 3162407) (lf 8191246172719034187814) (lf 3162407) (lf 3162407))) (node (node (lf 127005338443943) (lf 7600842279266732589100) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504854511682) (lf 1022401787203895308) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 109412288176133264657432618) (lf 738678302235164692) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3391835) (lf 8191246182614638837816) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1368199) (lf 94566926286892) (lf 1153049062854688862) (lf 1368199)) (node (lf 34637904994319) (lf 9150566940944269787182) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 140754334122032) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389566565) (lf 8191291202118238208026) (lf 8389566565) (lf 8389566565))) (node (node (lf 5435957263) (lf 102263507681338) (lf 5435957263) (lf 5435957263)) (node (lf 3825655849) (lf 918836586081779770) (lf 3825655849) (lf 3825655849)) (node (lf 1777865) (lf 6789194529629104635916) (lf 1777865) (lf 1777865)) (node (lf 141304358953199) (lf 8191327234213792120864) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12617728140) (lf 119855828041818) (lf 12617728140) (lf 12617728140)) (node (lf 4228309039) (lf 1035941171509903438) (lf 4228309039) (lf 4228309039)) (node (lf 107598382910851810972958756) (lf 7674593210272011567118) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3424565) (lf 8560136023695180660784) (lf 3424565) (lf 3424565))) (node (node (lf 7046832169) (lf 837764094462738476) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 1022431474152505358) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 828759092217905172) (lf 8389533805) (lf 8389533805)) (node (lf 3539301) (lf 1153025970828460092) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1384593) (lf 918829990421299246) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651750) (lf 1035930175722176566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092016033906830) (lf 999902478013808700) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 8560036935707285307424) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027202705) (lf 112159112331340) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124558541550600218) (lf 1144016568389910586) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967331803290) (lf 1153024868095590412) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17249050873) (lf 8560081973902582349860) (lf 17249050873) (lf 17249050873))) (node (node (lf 778303) (lf 138546787418117) (lf 778303) (lf 778303)) (node (lf 4094107697) (lf 138546787418198) (lf 4094107697) (lf 4094107697)) (node (lf 66527500755045) (lf 7010609502809062080526) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473729) (lf 1153030368069730352) (lf 3473729) (lf 3473729))) (node (node (lf 3154468899) (lf 9298086849239174463532) (lf 3154468899) (lf 3154468899)) (node (lf 6107521035) (lf 17181728788) (lf 6107521035) (lf 6107521035)) (node (lf 7584211023) (lf 140750105313300) (lf 7584211023) (lf 7584211023)) (node (lf 3441009) (lf 8191246185913173721150) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13624254603) (lf 1135002772535476270) (lf 13624254603) (lf 13624254603)) (node (lf 97318524526761) (lf 113257214492726) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432081) (lf 140754334580840) (lf 14027432081) (lf 14027432081)) (node (lf 136904835801273) (lf 7305739403486046912544) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1252047979033067538) (lf 113258758176846) (lf 1252047979033067538) (lf 1252047979033067538)) (node (lf 499771) (lf 9298086866831360507980) (lf 499771) (lf 499771)) (node (lf 8523604055) (lf 855761998686879758) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 8560226089090658467876) (lf 3244301) (lf 3244301))) (node (node (lf 6778363941) (lf 1144040758250029158) (lf 6778363941) (lf 6778363941)) (node (lf 14161600707) (lf 9372063002007264231514) (lf 14161600707) (lf 14161600707)) (node (lf 136355080093896) (lf 8560181040999756775438) (lf 136355080093896) (lf 136355080093896)) (node (lf 3440975) (lf 8191201146618365050936) (lf 3440975) (lf 3440975))) (node (node (lf 33538393350157) (lf 1135001672419770412) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132727140421) (lf 124805307924512) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454063665) (lf 140753058463764) (lf 62129454063665) (lf 62129454063665)) (node (lf 3219847) (lf 8191291225207982391364) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155659) (lf 3473789) (lf 1153043563551637572) (lf 155659)) (node (lf 90673421238057828838834188) (lf 837765192095285294) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947140) (lf 1022413883442593828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312604388730732592) (lf 7231844337501482516506) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13624369291) (lf 112159112134710) (lf 13624369291) (lf 13624369291)) (node (lf 97318457376912) (lf 126450683002934) (lf 97318457376912) (lf 97318457376912)) (node (lf 6107586627) (lf 7674485122781442850828) (lf 6107586627) (lf 6107586627)) (node (lf 9445854497302006923448) (lf 8560118000500578123808) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 729113) (lf 1117005966346223694) (lf 729113) (lf 729113)) (node (lf 68723570860077) (lf 1117004865827684428) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612367) (lf 140747017977870) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195157) (lf 8560081975002093977638) (lf 3195157) (lf 3195157))) (node (node (lf 92370051022980) (lf 139647037456496) (lf 92370051022980) (lf 92370051022980)) (node (lf 11953940561512800755716) (lf 138546787516516) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136355079848104) (lf 1153035863346249742) (lf 136355079848104) (lf 136355079848104)) (node (lf 3260753) (lf 7969849224932702535736) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597603) (lf 94567060127788) (lf 999913472794525776) (lf 1597603)) (node (lf 6936768500368374268044) (lf 927837187461464110) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523139599) (lf 828759095103651888) (lf 44535523139599) (lf 44535523139599)) (node (lf 2023635) (lf 8191183115727181119514) (lf 2023635) (lf 2023635))) (node (node (lf 5301985295) (lf 138546787041285) (lf 5301985295) (lf 5301985295)) (node (lf 11363716799950966112276) (lf 1117019159478976566) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 52232775721031) (lf 7674566187574735667212) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153060609606975724) (lf 8560172043696106668064) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550627467) (lf 136348502523990) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 113257214558286) (lf 516151) (lf 516151)) (node (lf 140751985574048) (lf 7969714093854136991758) (lf 140751985574048) (lf 140751985574048)) (node (lf 3440941) (lf 999890383050342438) (lf 3440941) (lf 3440941))) (node (node (lf 1035923583082487942) (lf 837764092583657516) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1035941177349128326) (lf 1022425976460066828) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941675) (lf 882793492458504212) (lf 1941675) (lf 1941675)) (node (lf 3195229) (lf 1153035866164822072) (lf 3195229) (lf 3195229)))) (node (node (node (lf 598057) (lf 1116987273641295877) (lf 598057) (lf 598057)) (node (lf 91277957943849737030778894) (lf 1035923579323858990) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967695) (lf 1044959920468590648) (lf 131405666967695) (lf 131405666967695)) (node (lf 2072821) (lf 1153049058291286042) (lf 2072821) (lf 2072821))) (node (node (lf 5436088337) (lf 1116994971229945914) (lf 5436088337) (lf 5436088337)) (node (lf 991289) (lf 927843784531230778) (lf 991289) (lf 991289)) (node (lf 16711884953) (lf 8191147079233580695564) (lf 16711884953) (lf 16711884953)) (node (lf 141304358756543) (lf 140748226527264) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6375612443) (lf 1135026961925505114) (lf 6375612443) (lf 6375612443)) (node (lf 12819316910) (lf 9372062995410194464846) (lf 12819316910) (lf 12819316910)) (node (lf 108203214782563847118798886) (lf 7674638246268285353998) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473719) (lf 7969849220534656024624) (lf 3473719) (lf 3473719))) (node (node (lf 15637749927) (lf 7600977387255553949740) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 124805710135316) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 999895880608120852) (lf 7315693613) (lf 7315693613)) (node (lf 3506535) (lf 8191246184813662093372) (lf 3506535) (lf 3506535)))) (node (node (node (lf 7379454317793767374980) (lf 95666572017710) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 927853678659469366) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 1022435875957178438) (lf 62127843418185) (lf 62127843418185)) (node (lf 66527500640313) (lf 7231916398394055458848) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 221203) (lf 1135019265209892940) (lf 221203) (lf 221203)) (node (lf 103916399648923) (lf 1116994970223149114) (lf 103916399648923) (lf 103916399648923)) (node (lf 191323345494106) (lf 7674737324360576057356) (lf 191323345494106) (lf 191323345494106)) (node (lf 3416479) (lf 7674674287159932289060) (lf 3416479) (lf 3416479))) (node (node (lf 1319065) (lf 139647037456484) (lf 1319065) (lf 1319065)) (node (lf 1441185969646010400) (lf 136347495825494) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 66527500755017) (lf 7674701296663068655630) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227973) (lf 8191327243009885143088) (lf 3227973) (lf 3227973))) (node (node (lf 11745468587) (lf 1116987273641639980) (lf 11745468587) (lf 11745468587)) (node (lf 13893198019) (lf 1022425977399590938) (lf 13893198019) (lf 13893198019)) (node (lf 8523735119) (lf 936857579513495572) (lf 8523735119) (lf 8523735119)) (node (lf 3391859) (lf 8560262132181328658494) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 8560226107782356140102) (lf 1138821)) (node (lf 103915460059301) (lf 1035923578652377134) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 1022425978070679588) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 720660608948895770) (lf 974947) (lf 974947))) (node (node (lf 81000834017446539126980612) (lf 9060401206) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 483379) (lf 139646433148982) (lf 483379) (lf 483379)) (node (lf 1728659) (lf 720652908340871180) (lf 1728659) (lf 1728659)) (node (lf 1007707) (lf 7674692299359418548256) (lf 1007707) (lf 1007707))) (node (node (lf 3825475609) (lf 1144027563506122757) (lf 3825475609) (lf 3825475609)) (node (lf 8389107757) (lf 9150566957436944203852) (lf 8389107757) (lf 8389107757)) (node (lf 14967054497) (lf 7231817309306648477710) (lf 14967054497) (lf 14967054497)) (node (lf 3326229) (lf 8560118003799113007142) (lf 3326229) (lf 3326229))) (node (node (lf 56628003282983) (lf 1144050653720461432) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630279) (lf 1144052852273938532) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 999877188910809102) (lf 893003) (lf 893003)) (node (lf 3490135) (lf 1153025970560024632) (lf 3490135) (lf 3490135)))) (node (node (node (lf 172037) (lf 927836086473162757) (lf 1153043564356943952) (lf 172037)) (node (lf 8707709974640019669132) (lf 9298086850338686091310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232104501263) (lf 936845486160740400) (lf 52232104501263) (lf 52232104501263)) (node (lf 1859763) (lf 1153024869035114522) (lf 1859763) (lf 1859763))) (node (node (lf 7600842263877932630150) (lf 139647037456438) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825655847) (lf 138546787516470) (lf 3825655847) (lf 3825655847)) (node (lf 6376054855) (lf 1153009474932572172) (lf 6376054855) (lf 6376054855)) (node (lf 1139548161054703804) (lf 8560181050895361425440) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805797005) (lf 139646433148933) (lf 10805797005) (lf 10805797005)) (node (lf 1040447) (lf 9150566958536455831630) (lf 1040447) (lf 1040447)) (node (lf 811043) (lf 1153009475066789902) (lf 811043) (lf 811043)) (node (lf 3359023) (lf 7674674293757002055728) (lf 3359023) (lf 3359023))) (node (node (lf 3288670247) (lf 94564711317548) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 1022405085873045518) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 999887084514967572) (lf 1859787) (lf 1859787)) (node (lf 3318163) (lf 1044936275599786040) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1384583) (lf 1135001673158066220) (lf 1384583) (lf 1384583)) (node (lf 97318524477583) (lf 9298276001523035996206) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439662223) (lf 891816086956720188) (lf 122609439662223) (lf 122609439662223)) (node (lf 8121147479) (lf 7010501426313609642016) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456911) (lf 1144016568994218042) (lf 11879456911) (lf 11879456911)) (node (lf 16644513944) (lf 9371873833230728282170) (lf 16644513944) (lf 16644513944)) (node (lf 104576584825608357357961290) (lf 7010591487311040937996) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445881521099734106302) (lf 7674593222366639472676) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6375612431) (lf 126452897726564) (lf 6375612431) (lf 6375612431)) (node (lf 17047216302) (lf 119854284357718) (lf 17047216302) (lf 17047216302)) (node (lf 9076870068535266394310) (lf 7010591488410552565774) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473723) (lf 7674728336952530599984) (lf 3473723) (lf 3473723))) (node (node (lf 12416589993) (lf 9150503889449974857772) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 124807186710548) (lf 15638077641) (lf 15638077641)) (node (lf 16980484301) (lf 882806686598234132) (lf 16980484301) (lf 16980484301)) (node (lf 3359083) (lf 972880879779774524) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2885787659) (lf 95666572132398) (lf 2885787659) (lf 2885787659)) (node (lf 3288719377) (lf 112157702848566) (lf 3288719377) (lf 3288719377)) (node (lf 101553901283135817486237712) (lf 140752723689542) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13872496542763149099064) (lf 792721501521838112) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 115460667555987) (lf 1144026464598868044) (lf 115460667555987) (lf 115460667555987)) (node (lf 105015911211163) (lf 1144016568390123578) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451415) (lf 1153035863212032012) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178761) (lf 1153022670682914852) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 1117019159478976517) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 1144050653250650198) (lf 1597507) (lf 1597507)) (node (lf 66527500738601) (lf 7674728318260832927758) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211591) (lf 140749300269104) (lf 3211591) (lf 3211591))) (node (node (lf 12550791339) (lf 9150566939844758159404) (lf 12550791339) (lf 12550791339)) (node (lf 14698504331) (lf 1022418281220735008) (lf 14698504331) (lf 14698504331)) (node (lf 16040911055) (lf 999913472794427412) (lf 16040911055) (lf 16040911055)) (node (lf 3252619) (lf 8560289153779092930622) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1153040265150922822) (lf 1138823)) (node (lf 97318390243469) (lf 1144009971319881774) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 140752723410980) (lf 130306155323533) (lf 130306155323533)) (node (lf 679987) (lf 6789194537325686030362) (lf 679987) (lf 679987))) (node (node (lf 112711552835723) (lf 6711328773) (lf 112711552835723) (lf 112711552835723)) (node (lf 102266595197074) (lf 1135026961187029046) (lf 102266595197074) (lf 102266595197074)) (node (lf 16443449541) (lf 936825693675880460) (lf 16443449541) (lf 16443449541)) (node (lf 2056411) (lf 7305766425083811184672) (lf 2056411) (lf 2056411))) (node (node (lf 14563942553) (lf 119855827861590) (lf 14563942553) (lf 14563942553)) (node (lf 16980091053) (lf 112157703045196) (lf 16980091053) (lf 16980091053)) (node (lf 17248755921) (lf 6051252710184853962766) (lf 17248755921) (lf 17248755921)) (node (lf 3178789) (lf 7674701309857208188966) (lf 3178789) (lf 3178789))) (node (node (lf 10846928735012546469922) (lf 1144052852877934716) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 56630687948871) (lf 1135043453861691504) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 1153043559927758862) (lf 909355) (lf 909355)) (node (lf 3293529) (lf 1153029269094957112) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1351813) (lf 94567060389932) (lf 1153049062452035672) (lf 1351813)) (node (lf 26941189349391) (lf 1116988373153267758) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929432590) (lf 140749300326448) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389599349) (lf 8191237158922709663770) (lf 8389599349) (lf 8389599349))) (node (node (lf 1140973581) (lf 102263507566650) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 1144052852273938486) (lf 1515577) (lf 1515577)) (node (lf 1549287205854838808) (lf 7674584201973245181964) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 14093884496544902398014) (lf 8191291205416773091360) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10738679948) (lf 1035947770123173978) (lf 10738679948) (lf 10738679948)) (node (lf 4228341807) (lf 1117005965339426894) (lf 4228341807) (lf 4228341807)) (node (lf 57731139018789) (lf 8560027918612425900046) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522863) (lf 1153022671488221232) (lf 3522863) (lf 3522863))) (node (node (lf 3825541157) (lf 1144008871808253996) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 1022420479036063758) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 882795691481792532) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3424613) (lf 1153049060304551992) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1384581) (lf 95666437537838) (lf 1384581) (lf 1384581)) (node (lf 105015105872015) (lf 102260353220662) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781587041621250719886) (lf 972880880249536572) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800631) (lf 1153011675298037792) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940557) (lf 112159112216652) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 102262098280506) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 8560117989505461846028) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304359002361) (lf 7010555471708161441828) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 6375563279) (lf 136347495727109) (lf 6375563279) (lf 6375563279)) (node (lf 4228325425) (lf 126450683117654) (lf 4228325425) (lf 4228325425)) (node (lf 9076870067985174806694) (lf 8191183109130111352846) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375425) (lf 1153029268558086192) (lf 3375425) (lf 3375425))) (node (node (lf 1400875) (lf 8486430109994477797420) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 15234465812) (lf 6107537483) (lf 6107537483)) (node (lf 1957999) (lf 140749836845076) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 8560289152679581302844) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597722763) (lf 95666572230702) (lf 9597722763) (lf 9597722763)) (node (lf 7583703085) (lf 113255469662262) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 140752723886174) (lf 14027448521) (lf 14027448521)) (node (lf 141303956185305) (lf 6936804522011184791584) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 450579) (lf 981897977524863054) (lf 450579) (lf 450579)) (node (lf 9224218816401005428890) (lf 927853679196356684) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523604059) (lf 693632409685622798) (lf 8523604059) (lf 8523604059)) (node (lf 3293449) (lf 882795693092667428) (lf 3293449) (lf 3293449))) (node (node (lf 8338730055520019054755) (lf 1135033558861054054) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 1135026961187111002) (lf 13356277955) (lf 13356277955)) (node (lf 108807751488355205487591464) (lf 7674737325460087685134) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457357) (lf 7010609525898806263864) (lf 3457357) (lf 3457357))) (node (node (lf 1417261) (lf 1144008871808630828) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 1022425977802244128) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040714415) (lf 17180622868) (lf 16040714415) (lf 16040714415)) (node (lf 3449251) (lf 8191246189211708604484) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335435) (lf 783720902088310828) (lf 1153049061244076102) (lf 1335435)) (node (lf 103915460010125) (lf 918829987267182638) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027697804) (lf 936839988602601510) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007267) (lf 1153018271965249562) (lf 2007267) (lf 2007267))) (node (node (lf 7527046280383705464964) (lf 8926396470) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3825508373) (lf 136347495727158) (lf 3825508373) (lf 3825508373)) (node (lf 134154915823812) (lf 6051252709085342334988) (lf 134154915823812) (lf 134154915823812)) (node (lf 14020088513050675347516) (lf 8560145022098342395936) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6107127819) (lf 7516897285) (lf 6107127819) (lf 6107127819)) (node (lf 4228341807) (lf 9298276018015710412876) (lf 4228341807) (lf 4228341807)) (node (lf 140752388292816) (lf 7010483402019495477262) (lf 140752388292816) (lf 140752388292816)) (node (lf 3227943) (lf 1153030367398641702) (lf 3227943) (lf 3227943))) (node (node (lf 127005338427555) (lf 783720898934194220) (lf 127005338427555) (lf 127005338427555)) (node (lf 927851487757353094) (lf 1022405085738827788) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1958125) (lf 792721498568917012) (lf 1958125) (lf 1958125)) (node (lf 3440987) (lf 1153030368606601272) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1630343) (lf 1035922479140667397) (lf 1630343) (lf 1630343)) (node (lf 34637770711055) (lf 9298140893534214635566) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609573945543) (lf 846777891659677752) (lf 122609573945543) (lf 122609573945543)) (node (lf 1024117) (lf 1153035864151556122) (lf 1024117) (lf 1024117))) (node (node (lf 2214731789) (lf 102262098051077) (lf 2214731789) (lf 2214731789)) (node (lf 8120639543) (lf 9150503897146556252218) (lf 8120639543) (lf 8120639543)) (node (lf 2040025) (lf 7010555458514021908492) (lf 2040025) (lf 2040025)) (node (lf 141304358953183) (lf 8560262115688654241824) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12617777292) (lf 1117012563281772634) (lf 12617777292) (lf 12617777292)) (node (lf 69823216672815) (lf 9298194954321929224270) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076771388835266596) (lf 8191102044336818536462) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473717) (lf 1153024870511509552) (lf 3473717) (lf 3473717))) (node (node (lf 7046897705) (lf 837764096207568940) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 140752723230734) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 846773490995822612) (lf 7584194637) (lf 7584194637)) (node (lf 3359079) (lf 882808887232200764) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1646737) (lf 918829990555516974) (lf 1646737) (lf 1646737)) (node (lf 8781442908838841073806) (lf 102262098051126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 1044938474623098940) (lf 1712209) (lf 1712209)) (node (lf 17114800375) (lf 1153012774809681952) (lf 17114800375) (lf 17114800375))) (node (node (lf 7674638256168252850316) (lf 112157702848517) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 94905178124557991190806554) (lf 981886980865081402) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126020317460381850) (lf 7231979437793722482700) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304291885304) (lf 1153018272636338212) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 10551960982613844508686) (lf 138547391594596) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 4094107681) (lf 139646433263702) (lf 4094107681) (lf 4094107681)) (node (lf 57731273498665) (lf 8191201123528620867598) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522881) (lf 936845485690978352) (lf 3522881) (lf 3522881))) (node (node (lf 3959808043) (lf 981879282807259180) (lf 3959808043) (lf 3959808043)) (node (lf 13893214411) (lf 1022405086678351898) (lf 13893214411) (lf 13893214411)) (node (lf 7584210991) (lf 999903577189629972) (lf 7584210991) (lf 7584210991)) (node (lf 3457393) (lf 1153030369009254462) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10403045515) (lf 1135002772669693998) (lf 10403045515) (lf 10403045515)) (node (lf 797232803100295312) (lf 1117005965339246646) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 941365585509941392) (lf 639588114242846732) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9445854497302812360920) (lf 7674674284960909033504) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1253401) (lf 1035941173053407310) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 981896874993303628) (lf 4094124077) (lf 4094124077)) (node (lf 8523604047) (lf 882783596853755918) (lf 8523604047) (lf 8523604047)) (node (lf 3260685) (lf 1153035864822644772) (lf 3260685) (lf 3260685))) (node (node (lf 88255274378863047984037892) (lf 138546787516421) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 9372081016405773746266) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355080093864) (lf 1153030365788028942) (lf 136355080093864) (lf 136355080093864)) (node (lf 3457359) (lf 8560136028093227171896) (lf 3457359) (lf 3457359))) (node (node (lf 33538124849165) (lf 1144008871808729132) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 1022439171941974048) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992464) (lf 6493974574551758274586) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3375485) (lf 8560226106682844512324) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p28721 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa3415c82b48ebf1d7c30c87610fd9464639a874e8e670ee48b842458bca196c0ca87330489463e0d68c24a2e345c4024518d8496094417c518b809245c4048518980a6015c13f5187a11a1d5a8c2c48b0941460e25f867e8f871f0c3fb877ca3031f843dc449f897e127a1a6c6950d3209441a6517f8bc21512379c7ef0de60122238c47122bf457c024517d8f6e1fdc402517b849a068a388c7fb0e2145e626380668c57045431547e790061f9c30c5177885612ac47946f58dea01228bac7930e0f1ff43835173876a12ea8b8c6fb0de145be1d1845ca2db232419a88aa8e8b1fdc3a2516b8c821fa63fb87e90c311cee401873aa2d3194c2f0845908ae13ac1c786bb21ae15128b3d1430e9d45963c186fb8ffa1bea8b1c1170c570364033461d8c56187424e46f58dea03c43eb870aa2c312ec856c049215a1e528afc6f30fde1e128aec96512ce019a8adc0d100cd45668298364a2af0464033504d8d2641328a9c2dd22a61352251c37d073d126e24d8621094545561be8377093141861889060a1d31a542fa90e8a2a71d4c3b087a4a2a31a5433185ed0d9d453e348833521ed42d634b90b4a29b1a4c85a478d8fee1e328a5c48b09b11e063d88780a293401c29b8f028fa3176c27786550fa1451e3b08752a28b1d1c8a1c7e10f8942e63488335217145061348242a27f20343a486b58d1a1ad430982d8a27b122c2d285a309b144ee84687fea2731a4418e90b8a26f0c8482b50bd8a5642f289ac6530bc21aca899c0cf015944c62d7862d09bd44be1cb8544a25b156c300512b862a412e34c904aa253073c16a51278d361ac436f51258796019a823c3e3208d438634c904505ee4124149829521c1448e8568048a08b1a642da81f303ea4112890c1cd0b09447e1978ff0a23b1a641a286d28ddb1bb4392511b8bb61aca88cc7d30b39445e1cb901ca22b1a2c32a86b6a1bf1a643188293052a437c27048018d32200426d51138d3204ac26e84db0b6a200631882f88dcf1b9c400511188c6180a865c68f07ae1724865510f83de16da886c69903de0d142fa86d50c520be2885c6230c621272884c69903de0d142fa82f10c521b52881c5d32205441e34d86dea20b07a41889103813a08b23cdc80f0f351ae634686b8a2030c5434c90ff8c8e1aaa87ec5e70d7141fe34c907ea1f70da487cc80110061d6287bc6570d6d1cbe323849c891f12342478028850b42bc3974281850a017414050f582561a6426e433f8bd21a3432b833f0d6943ce1f583e7005143c6346869d21df1cdc876c68d0ca6178435a45498a561522875c3df214d43a61a286cea1cf14c429a81a28fa31f4435947cf8dda1f3c2ce47a38b3a1ffc40787ce8dd31ba43d1507b8b92138c279868d21ca1a743ff86ed0f36203483d50e589e60f642f3868d0c12182c359908b099d438e401879ca1c30fbc86fc3ed0051422e845879ca1bb0c4c2e88228a1b7170440686ed0fb2436613b8600a1af430440950d58a6614d401450d38caa13e435947778fc21dda868c80110061f6a867c1bf03723b8a866d0510fb142fe2e090bf0c021cbc40787d8a14f174c85346af8d320c5435750cb90221b9c3ce880d0dda1ffc271869d0c16133a864c5db218f1a3435a50c584ee180a861c1ef04c11cde857880c8dd71bac39b47338a8e1ccc860c7f70f8542fe0ec826b04810b3e167859ca17b0e5c2a450bb813a08ba85cc29105b142de0ef829105bd1ace34686b2a16b191c35350b382320b5270cce6502823862858c79b215f203c3ff47358fc21cd2849c03d034217c484950ad8fae1bd2854c37707413ace01b81c102de061a755d0a91d560eb475950aba15639840df8e72a15706ec0de8e86a1530ebc1dc8ea8830b05bc0c24ea7a1523a9c1d98eb8889311241bd839ea1530eec1db8ea2a14f1a640f485b6a13b079c84e4001801200041c150a5837a06e472450a3807a071403350a1868e17d41a54da38266368a84fc1e70ba60f8c2db509d8be2097a84dc03f078a019a84ccecd0bfa3aea84bc2190511425629886950cc618ca849c1c1007a05bc0d2476d8ff61db2848c5230a3e059c0b4847b88f6019a847c7ff0dda1d243f282d90b3218622c5c58b0b22186416c87e90fee1d32839c48b0d2e1404839508d901e1d22845c6e71021410e82184e0a1131a3419c85e903be1ae483882dca0d314a432085c720d1421e15c8366a10b1744841c6930d5d420634983170d5d41fe17982f50c46169c357507d8d2e0f8c26f507b8d1a179c1ec86b30c22133a83cc81906d241de375875ea0eb048416f507387d21362836c63f0b960c3c34f474b8d1a41b437687ff20ce1d2c37388110d6e1ae430485890d3d419e16d860d20cd41c6408906f90061d2a836c68d0e92203416d86130d6d41ae14782d8a0d305f429f506785ba164434f506587961612831c68d0f361e7437686e70ffe204434e85890d6541860f482f4a0bf1a342f481d90d6a1f462ce8811059f200c3e842cd859e0184166505d8c6e172434f505b8c9e416631d82c70cd9415e347812105b9415613485e9065a0d9435a90538eae4146407880ca09f172c18686a0a09b191c357504b8256412626f863105ed411e24584dea08b137c821c491092600a2820c37b074d40fe02d8061051115fe0ef81db134515f62be80650afd) (ReplayFast.packedGroup 6 0x32371c6e300191d4e3a9876110321aea882c4f70676048416d86170d1a0b742cd86130b2e1aec3cec81110061e7426a50fd8d1a43f216cc69105b10b7e34882de85b71a4416d469d8d161a72351c68b0d451a8634586a0a0bb1a2c82e46bb8d1a1aea269c68f09a5135634784d4899f1a3c267453b8a5214ea29ec5290a7914fe294853e887700fc21d50ff80764732873c03b226543762e99104894700fc25150618d324182869c5f52239424e0e09092a1531a4c87f506d807e42a2823c1e921b941062f390d2889300fc2244185838206120d0c03d0341068e01e81a2834b00f40d241a9807a06a21d1c03f07450e9e01f83a6874300fc1d0439f807e0e7a1d2c03f074932e601f90408da31a5436846cf8d2a1b3a369c6950da51b3634a86cc8dab1a5436a41a7807a069a26ec69709b9136e34b84da85f31a6417c44e18d2e138226cc69709b1137e34b84de98fb1a5c8a546ab8d261aaa0bbc53502ed0dfe299837e815f00ec05740b3807602ca2abc5310aad02c601d80b0815700ec05540ad807602b204fc035013d155629885548aa714c42a945518a6215422a7c5310a9d060e01b8182831700dc0c54187806e061a0c4c03703110e3601c838c85e31a6417842f38d320bca17ac69905e90bde34c82f6949f1a2c83646ad8d261ab2354c6930d511a9e34986a693fb00ec8e7480d8d1647123e9c697208d17e601b91be8b471a5c898441b807a439a0c7caaf0836063c2d18559227e47722d1c18f0b4617e48f585a50b3e1f122fcc05d0bf216147ba45a38b46167c32f913f0d9a14148f5805d0b011f1628291d7149e114a2fcc05d13f9063e5528a89031e11c68f091e6831f2844558834323c62a9432c8a110bca1a2c5588c7d102a1f843e2852b0a8a0d0c8e8818f0b4a167c8978a7d22d21f4c406880f0ffe1ecc2dc82350b3a11c42fc41f983fa07e465c45f98d1602ac03b8a9d0c7a14e434e838107f21074537441b954a2a2455785f923ca08e48f08a1115620d0c20d91e2a3cb2a945448659142217942958aad0c6e08e4558834321da203440a880f0fc21fc43e291dd23dd1fe68398a92847328445448aa50be60e9453e91eb09f60e5c02e8f5d203a069c3658f1f04723f7a2fccaa514222abc8f285f90ff22ac41a191e31512106e5088ab1068614ac32c90ed102a1f843e291d10bca08d420d8a9c88e302d45088ab1068622741a78fe301ea11c220dd0ed102a1f843e9880d101e1ecc295868b0b8618f429c90f10b3a0e041fc83d3083629ba3fcc6950cbe1b342828a1115122a941d28a7d014e0e5c6bf8c6f0ff202ca63ec34309fa470a2fcd1e5154a2a245088aaf113e2ab42fc863700ba15f463e51ef8cd212ac2a24c7d8cb217942958c7d18f63dd45048d9904763ca42a381a90f7e009c40783a30fe2407c8f6c4ab0cd147ae5088a89154a0e9453e80b1014e47a61cb8d7e8dc31b8400651e798f22ab28f2d1e123b9478e1a78f4ca3c315648efc4bf0d0d44fe32f913ea3bb3b345564a4f815600841d14a17818a032473f45f98b0a293c2fc8067142e2d9c7ba81a723ca3b3250bcb6713fa285c766caa518f3157454e4a17834e31e450b819501f62d8263cc2bf1e2127f64fe8b67955a03ec5b349fd834e16144fe8a111f6e3ca411d8d99019a0d8c7664471875a11c24fec58513f9285e07d8a348bf317e40d38a1714262a9c1388f750ab62a7a50bca1723c6477a50bd1e123c60abc7db4a0981561fe604080830b6d17e60d391e70bf23dd42b08569153517e68f385f90ac21fe22fcc5f90ff309c450745f984e2193481885f918f218dc50591dd096619a43fc87f10fc2203c3e2880d225e151450484af207a446c2828a16a3bb282c8ee903702b2056c2558ff3207a407c1d28505069d479e4fe91e3a3c6479678482af1e6d478e8f085fd055e3e9a8f0cf290bfa3c8a527c585149d477e78382af1e69477681b8d99095212ac81e901f089e0e92527ca4f23b247747ba8f370ac20afc55451d996da03ec5594a4f949e47648eecaaf23b703ec5b451d984e2292c50a856113fb0afc7db49a593fa09c413b89a493fb293413489fc949f293c1388b96a3af116c22c837b0745475674a8f8106c63cfa8e9c13f027201e404f51d18bc2151a8e7c0d1087a473221dc43b06f60e828e6c0830159472e01d803d04bd472627f84fd1655471e2e3817d04054716347868d16fd470e2f286530d7545be7da83631d951a2601083eb22dd127e322849e8d0f1a1c30d8688a383149c8bcc4c522f146fe027801b030d37a66f78d03085637a274bce971a3e10ac74c4e079a42054470344c38c8a130c33f50af8a56179432d81950a8d1d2634590ae8ddb1bb43a451bd8c7a170c34fc68b0d3d46ee32f90e88e531f8439451b99de2377414f8f80a36f00e425f849aa0a7414c1b351b585723e3a786c1951e1946ce01a8136a363077c89c506b83be41aa8d7c20b0b6d46b6134817d1dbd44fe322868089a3120c27784d0a15f1a7c857913e8eff1f843bf51ab89de1aca8d4c035027d469e405907706c943be34590ef0d3d46560be9194a34b0a3c15251a3852e18ca8d0d1452325467e31884a0a33b0a943dcc7b90fc21cfa8cdc039093546660ed82ff2271465e0f3822aa32b190429485c704d20764184853b04061edc3fb8726a327)) (q (ReplayFast.packedGroup 6 0x11c618a8346831f2a940c784710f1a2ac454484fd222e45ec3fc91350906473425584bf20691e362fa91d70d9a2a24313917b09e213ec549915314f911c6552852b09d61e34281850115122ac453e85e1226a20548a1847110051e362758aa515261e3455885e1226a205440991430f5e2a248c6912f955a2a9454e86390aba44ba8c6c4eb226a2044871918d23cf2abc32191cfa39e048452f83150d55473e24184d507ae44fc537518d902a460425f86870ab21914341862709320e0454e863d23191e3654984eb031e2a94295850514fa0e9454491cf0bc60e5c1ec865909062ab47cf91e71fbe0d1452f812109aa1e843cf91430f1a200c33384b0a3cf05640a983571afe38ec7ae91e580fe439a8f1cd7f1c76478603f80aca3bb11d41ef8452a3af17d48e8c65f0d99473632c88151026450c3c691cd0fd5473e5448a7d072e178c32c84eb1526142424183d92376297c09084d50f421e7c8a1878d0a8a4736258855909661a1a8e2c3e309b1470e1f48c7ca22f29f45528a89074a445a8dfc5f50da546362e18538a317172434e517f8b9e45320c7c18f068629f421bc437229708e4558443789d642fc3138a8909e2454c549434389f62a220c7c18f14222a9421b914b08ea29bc1a1917b955a2a9454e857d0aba40f28b4c6370feb1724271913321621a721a1c5e50a5614142808ab115261a341a187f5102a432c55783d7229a16e42e887cd03b226c28a9c3e909b1452e0c78a11154a29f4053906715120e948f4506781a202c282fc77f0f411df62e786ac886f063c22f8a11154a14ac3be8ab10686194c3fa843714fa419c23a8a6f0a022a4c86583d7153a2abc2e2914d20be45062e889b0a27f173c35351338906138c898c3d7099d10de1a187f5102a1dfc2f280a7086e0e5c544477d831e2844552865f0efa29f485bc5f30a0a1b323beca890cb2117c2f280a7072e10dc3be90c1216e151285dc14b1a5d40a60e4818a977307442c047c587b2133a11cc4f709fe08e21fad0a71361063e0c787c520522abc1fa8bb9223a477485d43f5831e1f148148aaf154a2a2450885e515621a341a187f5102a204c8a187af22662ab41fa86a70c6a44c2899c6430d4e174414047c59512228427584fd09f613c45588a7d152617cc8eb83e9019e1f12814c18f205244745568aa5226631e485dca89154a40f489f8397217544fe80f8505074944ce31b8aa5151228442f28ab106861fd440a881322861ebc898cc79225f19648f68544a23b07442c2511989fa13ec5588a7d21ef197c85fc5f30d9942ee2828a7ca16f156489f50898f1a12c2835c0cf016140a60c788a1113e40a403381d123bd40a606c84bf0a4d31b60ec87cc88ab16ac22a418f9512063c1fcc4fb09e208e63fc8a7c831f22840c783f917722ab45528a110bca08e42dc85cf0ba215f454e8a6f136215740ec8c6d0a0a40f2636ca89154a14ac1d28a7d072e200c1ea8c6d205108e6450818f07f22ee45568aa518f208e2792cf250a86405a82acfb50cce40d263bc377074508e6450818f154a28442f2823914fa029c82a42399142063c1fc823917721a4c282903d23ae31dc2c2805d141108e64508238a0ab2a9454483970a56200c3e3878108720f6485a8a929773190c32f86810ab22a245528a110bca14ac8a6859f0b72173c2e886cd0b0229bc4d8805d03b214141d28a7d01620e5c053880307aa2ee4814c2cf0f810fe6450818f154a2a245088ab10d1a13f41a187f5102a41548a683f5955a460455285e50a5616e42e785d10afa2a7453789b10c7215740ec85390f9a0fe41fa9028a0ab41ac5088ab106862a2427e8aa51142063c32c852b0c861a9c2d285b90b9e174453789b120be0f5c1ea8a9314fa41542ac86810c4e1aac26f82fb0236422484bc31514bd41560ec834309fa1fd440a87350bca14ac82a80a1228103d607a80f920eb1b84372506b9142063c2cf914ca0cf0d3c7f850558d1a45a2827c02d2315412634891528fa31a343e84a0980762822344c0170d11410e13590be8b1b1a5c821458b8b1a162a6d1c68b20cd203e3469054848b14ac12248038cb244ba3fec69920911fee34890748fef14ac8e847f58d1a470a3f7c69923191fb6348906a8fd714ac8bf47e5807a45ea315c1cf0c55134634684d08fc31a2c82747df8ba642ea3ebc331216d1f5634690f68f9704bc6d147bf81aa425a16ec69105b914e629485388a8b14ac2a2417f806205fa1c1c03307050e160198384811f00b4047408b805a022a046c02d011902460168090870f00cc1c340f1805e03c235bc68d0d6d151e29585468f6b200c3da46f7901e1bda3d8c80f0f7d00363eb800c8ed31f5c3b447198fae1c6237fc7d70dfd1e1e3eb87868dc71fbc37147678fde1f2a3b0c7ef0ecd1c7e3f7871e8e131fbc38447418ec21d02396c7610e591c563b0871486eb1ec41ba478f8f621e3a3bcc7b10ef11f363f091188f6f1f843ef47af8fee1fd239ec7f70e791eb63fb87b68eab1d543d6476b8eaa1daa3ccc7550f311e263aa87888ee31d543b847a78f5e1f32390c7af0e411c6e3d7871a8ecb1ff43d347638ffa1d92370c7fb0dc11c763fd871c8c331fb430c46f98fd6186237bc7e50c3116763ea859c86eb1d8c1ba40498df20122378c6f700911bbe37880488dcb1bbc024400d8dca) (ReplayFast.packedGroup 6 0x227c25f867f0d06148c28f857b01b60454033513da27a1a9a906c3e318f9473e33185ed0d990fd627583f5239e14142808ab115262a248aa91ef8caa18d43fa8a6f08ea0f7c9048a9d1362170c187817d149e201c3ff91810e52414429f86b30702165c20e8089040d473e1fa84eb0a0a14045588a93151219548f791cf24172ab432a916914de11d41ef9209136244ac31b88110dce481a904c5d3013a107a903c5cb061a1a7a831d063099e163c2ca869d0e6e1aca8f7c4eb07ea1414558850115262a2432a80f50cc245ec25f868323de44aa8e7caaf239e205e374881722570cbc35b478f8ab20e3c2a743f594fa0fd43c78ab122564554902c6350c462a2482088110dce2a742e18a4f0d3e26c417d830514be07a409582f6a40712ac7cf520186164172895ca7d0f1e2ac42f3868d07ea2a24820881524022abc89f8a6f0d4e2a741ea85c50b4a169c2e885290f9a26c40ed912b14bd480653e878f15622a2482091ff90221b9c54e85c30c7a3ac28fdc7370d3d47de2f8854ea3cf05c40c151558c8e2aba897c28f060a1be23c7c50307e91e2e1bb839e8df31a7c89d82da87eb13ac07a8a93151214243c58645155a191c557916914de1be43c580f509d62a4c53e83d91512142433185ed0c8a2ab43238aaf09062a74294916914de193c31a868f0a6245bc1cf844900420fd426a812114be43a41668a1101660b1c0538d5a87eb1e7c37487e910120a3c52783f514bd1be68f3816c896345bc1c7839f06fa455484a84b3051612c43c786f88f1744bc07a85090bda198c549878b23ce47dc2a783bf093547de1e5849aa3cf17b433183c307a2153a3c5ca8909061a3c3c5916f22aa0e7a3c5ca89155a193c27584b3153a14a431c916f071e0e7c258837d0f16425414587e6a2df17b433185570a9e071c2c3512f81ea14243318a931512120c53e83d909d62a7425f867f0ab244bc557914d0b7245bc355512f81ea198c25f867f0af615648bd8a9d0bda2a242418a7d07b244bc26a812114be46ec24e8a11091a029c1cf85570342007c0598d7f09563632897c63d0b861e848c0912ea2f713142bc867ea2df45bc26a8121212d45be3d091810c8244be29c83810935405e37385c31d630c2c34f489d9d763ac42158d2e8687071c0d0418f871a126207ac89d20e629f41a18a7d01ea063c5528a89072e40741e19016913b2a4c44e912f14fa2a4c07a8aa5151245bc8bd51e38ec20e1a8b7d0f7156244d440891fb21c6479a897ca93154a13d48978aad06ea2a22897ca9309ea03d40c78aa5098a2a241cb901d202f0f0428f4c79a1c6133a44ec4f1151115261c1876b009103d655284eb01ea2abc54485490a0a14045588a930bc244d440a88131022450c3d790e3239e190c8974549951213ac5528a7d0bc6152444e8aac8a932a9453e85e3151203d455784eb031e14ac262916f0c862ac489f913514de205435391430b3e169c2e888030ab2478c34340f589d62a9454480f518f229f42828ab10bc2152263ccaad09d62a942f1889d86ea2a4c2818ab10a9344d440a881322861ebc8974375872e178c2958c790f8e200a07aca8909d6063c55284c522de2ac489a80f50a022a4c8658a6f02db0e2c24d40f589d62a94544916f156244d440a91430efe205c2f0818f098a196434583a90a56227453e8509072e200c2a481b3091619148fb849914de0e041e383bf0b920f5480b90110f9a10e423284a502da02941ba80f4a3fb1ec43f851f789160e2c24c51199d8212ac758511780fe02aa0c7c18f07f30fe454447f98dce1fca0c7c7f9031e45ea3fcc18f154a4464544911723ee2ac489a881121c647f45578643239e1fe28fecaa5226a445c3fc91fb897e432c53791f988ea147a88cc18f22322a228fbca89031e2a9487b91d714fa0e945088397014e35ec05880cd086e3ab40a08e38a3db190c89f418f831e0adc55284eb23ee2ab432691ed156244d440987af23e62a728f6caa5155a2a248f6850514fa0e941cb8c79203d47de275818f154a2a248b78ab1226a204437391ef1526140453e83a5072e47dc5578643227e1a9c537859f0b4e17448f151f795620cbc1858fdf1f920d2c1888a4f136147be40890e315622a2427584c90a12479c40c907709d60adc450889f219612fc53784750a4e0584315832f06ce0c3418091eea2df13ac2818505152645bc53e51f583a616028f9c6390aba19aa8f8c1e905ed3bfe0be8efea3df26c486e8a5ea3db074c2c251eb8d3a47a62e18a9ca3c72ac42758a890cb2178419786bb102a450c3bf8a7d072e0f542a48439031a02840538a1104be40fc8c6c1cf059545be32f85e30a560e5c3e3880320ab15647f3c4bf0c8a19fa3e3c3d909061f043e390e30f0213540a884389d7f07bc178475386761d4c882478d9d7e052c7f3443780fe02ca0c7d18d086e1e340c7805b00c2478c5568585207a415408b8ecb028205240a58e451b2e3fc403f80ab04a245bc7b951e3954a063c3c68a890cb2463426390f70d0e40d455885590bc244d440a9143095615128e6c5ab09b11e3655284eb231a14145588a890bc244d440a881322861ebc3c6912e9fd312ac7f4518d831e016c0308aa514fa1e34556858515120e941cb8f9f203e199c80b81171d6205240a091e2a2a742c4351478d831e131c03085810d0d))) (q (q (ReplayFast.packedGroup 6 0xe7a931c70701e11c5e38e87168e1b1c6c386526180ee032c05646b5a0a2423435a525f8eb21d5c83790510d691856348860f0f9a1d3c40a86b48c1f183c30a925da18e496e83882d8a4b307240c35257851a0ae4152512580724492349c30b0d321a4c92ac30905fa270a929c077013d49461ef9208a49f1ebc335506389de418a926c0bb017239aa925c0c7017a34626dbc02f006600c46db434d819e09441a68a08a493492450083011381492618682ff15e1491e32990ed21ae1faa922c0ef0051490e0ef8242a483018c1694c77877e31da91fc65321da47cc91ec7af10250dd610b818285e70bdc1ba82f2a47707a417a5239819a02c291bc1511a3d48d639e82a6a467169c17b5231853e328a917c1b9224548b61a281ef21d218a417c522b8dfe1c2a914c28f05fa0b6a913c0fb15ad489602d8286a44707bc17c4795a2461e52910c64b0d6d1e563ca84b8a43f190c33f46a98ba20c4c354521d8b921a8290dc1e906220bc290cc1210642368e1808da2a42f05f4320853aa42b0d043ea5211851a1fa2900c3050fd947fe32186828ff70cdc0ef87faa3d7079c2db51e9817e02428c1c17d0549454e32f9182a29717d41a286d4a28b1b9c35150878616421a89bc1c9050d43c61ec85eb0871439615f866ca14f029c1ea82470b3b1bac2ce4245814e09127f5c6610aad3b36146863f1d993dae2e491529e4f196c0ca90af228a0ad2766c52b0cb61fa2199c33315dd31b62f58c6c98eb1ebc3364aad814e17ac1214a118b6a08b240bc3d9014e17ac21a474185220b6a258c7410c310fe60e281a68337186c31186cf02db16b417840f581ea066c0b686d9229505b60cd816d01ea0fe42458c7d09b616941f4811b209a29f4095831714be26c41909097228e206487e86d915610fe60cd816d01ea2a4c2588ab1065e1b74556864b0d6e204483783f9155a0b3416390e51ef912c60cd86d901e90fe617d881683370fe40cd4239871a126a0cdc0f502da2abc0cd848b09b64714185811b14de17240958a5f06421d2c55886db155a18dc14786f8833703d40b68aaf1526066c2718a6f04722ac419791ff23d508e636d8aad0c6e08e452f812106020c8425885910b1e41242418a8889630c8418081210d3e1be43ff8617211a1e6c89b846b8b36135211ccaad0c6e08e417d8311059a26c41639207100a202c3d7907708d6480432486631d9a19aa235cf8b068a2844139c26906c908e68848a11047226c4140830d04d23cea11cc09d21ba07a43ef81c9050e05a409f419b952603d4557819b14de432c11c86db15620cbc8f54239955a45a4544419b81ea05b45578c7515260fcc90884bf0db640cc558832f1fd612c41a7834b14fa08cc1ef85f708ea11648f48239214e409c128825721e226c41dc846b1ed63c9c3c282730e3e066a909c11505a5484655682cd058e3eb2907c4ff065e43f28f8c31123e1482e0a48d88844308842db520186360cac36a85f5142105b607a816d0a1a4804902c64722a9480607a816d0a062ac42808a7d0a1a2abc902915589161272870c12b21c145061f19208a0fb04ac83e513d8ba2420284bc2ff03b60b7280bc5f70b6d2a963d7874c8d5f0b941a544d183d20bc20c2c3210df105b607a8a9302da06148aa437583de0d3a0c2c6350c3613ac3228aad030a2ac489e8645155a192c54e86350bce1acc80b8810830b2a742e185290a2a1a3c275889f0a0a1b0c3638a8914fa0c2c16384830c9e0f641ba869f154a20143ff87af0fd21e6c335828f09aa156452f811b0aa241840c289b102fa05040a98e4e88df457c237416d952613ac07a850d0a2a05b455884d10d5e29bc1eb84e3155e1b74556864b065e1adc40890e3093a120426a811b0242425c09c50e585f60c248a0904c8d5f03d4549816d15621444275920107be2a2432a86af220e2abc2e79083065e0bec35b881120de205e88290968d5f1b74557832f222a482440889b10dce08e490344d181ea2a4c0b68ab109d64394556864b09a229bc1eb8a890906205c26744d181ea2a4c0b68ab121ca2ab432584eb1512120c8318aaf0d5e205c26850638c9618dc831520181ea2a4c0b68508a1cb144427586dd155e0cbc8728a6f219647ae88a8a88a1cb0cbc27584b114fa0f7c544911510221b9c3f09209136112c687290fd0e6e47aa0b6c50d0d1e13ac36d86d90a0a2ab45578a8914fa18dc241864f22d20dd45378aa5153a14a40b684b0a3df170c31e869c8d5f173c09086af14bd447e18a907ea123020405943f583e607d424742398c7a2a7207ac0f507ea473c5588239223e03d41fa91cf1562424454991550c42471453790730c8a29f455684db0bce192c359881102561b9c52f917b860a4172848d11f22aa03d41fa91cf1562447c3228aad0c9618d4848913d94fa47bc544511f81ea0fd48e78ab104720fd488f8a9322f644f4557517ba23e2a4c07a83f5239e2ac48bd8aad0c9641cc2458a7d238a179c53786b310221b9c900511f87ea03d48e78ab124162abc35583150696447a905c0f507ea473c558917b155a192c31b909114fa482c544509181ea0fd48e78ab11142227c2f3907b0d6629bc40a88110efe1b9c907816902ce0cbc9038ff113620d2c1a790dd04fa019c25e9090a41f0f64765852508be052421a517b81ea0fd4330917b1142) (ReplayFast.packedGroup 6 0x4a2e331928aa127173c826478b877e1e2a21dc3c1087505be0b79092a0db0efc83650b9866a4b7c85c43438cc60d0a9d0c0ed010e04b29ccc2fd04e24e629cfc149029a355a9cec30b04e2469c758539ba3f64bba8d2c63b23494e6618f91870fd9205e27a8816a72f0c5c3565395a11a0b629c9c5890b2249728abc1cf22ad4e462f88552a71f072410b8288a71b07442c3538b8b9e420a9c4c07724c217dc0555387836614dc9c2c16b02fd4e0e068844523c14e062d28458a6ff17dc22b537d839e4894169537b82261bca9bcc0330de54dde0679116a6eb16b42da845ca6e71bfc3d55371a2de15f29b7c59f0b5a08a22a5c01d0719021604380850b6d11062a584410741101e2e483d709c6101a9b6c30b058e46f43fc91f2a5770bfc95d536b824e048c86a536984ee481c9b3d0d10c052cce1388600965b2ccc59684f516a92cce27d84f11665098e34a85f50d9a18942db425b84c616b412d42438bbe090a9b2d21b0ba2188c84153638b4e420a9b0c81120de1d026c4cd89095635ea953c5bb254d49b606691e0a04316f494f50139b1240842159012a4d7040493546f18df64d4a2bac6f10ae903b6076926ca6bf10049aec06b016e0232108c2110b6d4d6e01983b322454d662279260a4c7034422180ac84630f449314227844e169c1185263822e111a25cc4b924c61e4a9abc54d034910fe1e0843ea6ab038c080870901e14d4e036808ca6a3074c033534f8916137a9a6c3c3073d4d2e0e6909aa693122c26d53478be61b4a9a2c0110032019a9a1c171052d4d06007801700cd4cfe201808ca67b0de41c6533b879a10fa1b8c3710a914ce6486890b22c54cde084926480f701ec03e85b6a66b031c05e8d1aa5fb070497e46f5805e1bd23b7c02f021a0ee437a476384360a02223c03501a6019a21ec43d088e16da1c1c3ab06e20e641c187630edd4cce2f986d4a64711541ef8453250617dc99147ed85fa0c7c3f653318c6e1a7a35ac32303b61ad2228c65706520ae48ac90c68897112c22885b684a7092c12985b684130184031854d0b090806100859104114cbe1e58586a65b03948bac10d01e245d425b444d889a43fa995c44f073d4ca622791e099b70efc227878a999b00cc1da9122988331041af835919b531066668355199d303601d804b04ca0a1a604cc0d181231041508bcaa31f17f45fc50818ba2187c8404b1d8ab62c7260ac35f17953016602918f18294c9e38580f0a64b032c991c07701554c8601b8035045d4c6629a9258977b032405d8bbc981b30345e7829b1789303614e829f181930160dc81b318092f662d485af08a64c645ec531f80ee02ba612d31d186a06bc612531d837a06cc60c531b87864c3298cc53117b62f545e48bc70bfa2f4c214854316794c5e02e805b05a94c56031806505a94a6e2dd929aa62714d49835311a11a1ce2987c1cd030d1e9e29891f5177230e2378c7a70de14c3629885330745468632d8325215e06548d0530b988e0d8c61a53099d660972983c1cb030d4c165f78be9053e2f0a61ccc0318920d8c61c530383a60b2a094c7a5228e0b6a092c129024a00a2980c5db0c96431a856d0ad096d05d60ba8296a5ff07140d252fd82de060a97dc1871d6607342a852f9852607cc17843438aae0d0c2a752f78ba608ba955c63925554bd60669116a5e70f8c26e44e18c6213822c6c5b503e607d42c652f1890613523eac3290faa0afc63acc7510254bbe32b90c6a5434a843f846a98c861aa27b5d13309c63daa976d1fb0d6512c60be84b0900714ac40150b18c62135c82282f88f8b1a7485887c4a5d7481c86890d8a5d31a743fc8668a5cf39ac74c83571cfd4b963d887fea1bf201c3db85fe89c313841f790dea35719548d552e38dce1a7a970c5690cd14b7e8a38819218d4b762ad85d921b14b6e9548668a5b347f42a252d7a18e165c16c52d58cd64b4e3d787dc840709dc10151a5858e469286cc5c121b14b4691e90c6a59f14148e744b1a4ae0a3425852cd8a061b32965c1cd03154b2614686f6a58f189c246867f258b0f2c1c652c38bb60c8c30a52c1872e410427c8815257f1dfc21852bd824248a295dc2bf063a46648c3d18706c94ae613b8364a56f076c16c52b58db24532959c16f03414a6e2ed864b0ad24a6c86352b187c60fb41c652a5a54a20523dac7b50fb5493e9278812a55f15a429d92ada55219aa955c5690a714aa63da87f2a54f156c29c52a58f6e1802951c6270d094a8682886b2a53f18fc182869ea53b4334359529ba19a17fa949d2930dc9108e2c08feb0b0d107621185a508394a6614981f305ed4a061d5837101e24a041c152978a86066294ac02707191dc6063878508da109493047238ee21c8a949c71d032e08cc055529188260e32947c0bf005a038c37a528d8b4e16d420f5125822a0334892445b8cf20b5222ac45508b54a2e2f686d49e4b3c9481b522580c24892944c287039e074434352879f9a0d747d352858c36189c24e52838b3e16ac20f51eb8ba647aa940c76b0e1d49fe846875706cd49f633e8584a4f70724117527980ca0a1a93bd08721f23ac62de863f1d6149d63db875ca4e716942da8228a4e3074c1e8867d0b0d49be24a84970c65494e0659252a4db03ac319526b81c603c2934c171030d499e91580f0a4cb0394078443f887e)) (q (ReplayFast.packedGroup 6 0x47c23a5c3230e95520e7e98fdb0cce3e02a40c6b50e491fa6163864b0fd151fe7368f86a8fb0c84163946ca0ff04ac83f8b970d8e1aac310862302560bdc2da84dea8f7192c2d150f98bce0f5430a4273a1f209ca2d1c32d0b45351673281491a8951e617c94778c521b52a3ac80923154b5e1a78f768c331a3430c50c5a7264ec2407c5c12189168e2f490c683e3168c0f884de8fd30c2440745998e9a166230cc5930c321fa48a3859990264b5a2c9c5990b2551ce8f58318a8e3172c18691fa811f01ac05b808ea8df070c13f510f8d2a17d4887546d84ee461a93cc05f24f1427e34a85f5213d51ae163939ca8d304ac8224285850a481aa33cfd902b6358aa32c3212579124e19082d889230c8416e41f18922124c0f885b684e70c3413949f987b2048419084f5209127d64fa855d13f1518e18e9310a8bf0b1ca2f4ebf868a3afa964c6512591153e2f6854ea7e309c49f8546184e251829ccc2c7273151862ef8602a8bf0c24309545d819a2822872c65121c9516ea0383270d8e39e40a48d4ea27700343854273864a09ca847c7090f09197689d92b68b170c04345831d052219742c5908f0d3d515e2e9809d28ad51662e9809d24ae0d940bc945784ce08aaa2ac3bb0186514ea24808ca5471884951545187761bcaa27c6610a9d513631186290d09512e2f587cca87b00f401f8556a48716d4115414384e2177ca1e924302860da29fec5d927f928ee4f68269147551268b2846ca88f0c4487054458bb215843268546a573481c87c92b8a8871584326866aa787117c9e152b9861a4ae2a20c5dd0c0150fe1f4850109b9468e0128027234507c60f881ed005150f618f81df05b950ee1c08089083950e618e8740a86f14ac2f187cca86b1774a1951a58bee0fa42db519d85fa4692749c35d06c63a4a309c5c102fa15a4957853b0c264672a19c4630bfd461e17f9187256d50c60ef8271230e0b62a17c5ed0cc61542a16c5f327f135567d681571aa91f1e1cb87c7100550ae33194298a0a4cca764cec902b634b2a13c5a50b6a08ba9fcc3df27f150960a68366a57709dc95d527fa4fe1d02a11c037006a089aa10c18d0aa10fde1fb8602a83f11d41ef841ea83b0094096541b81da04b250dc3210656286a908c651242150661928368a82f035404f54159ce205546ff54138b9a1f32693c15b1a4d504668e815b1d21503e1b0940886f30de41f8540d955e09c450a4d299a52056c761540b86be50260a681491abd501e9cf8e8502b6346aa02c09d027d500e70081551d0950066d7815b19f144462ee9110a7ff0afc0ca93dca7fb158430053fb858e0ae455953f988ea11622c6c1491a910bd60f782f489c3163427082f6972f136c26e86310b6a0bda5c3cb97170e15745c84b938ad22e4a9fbc411083216da911c34524454abe2dd92aea7eb16ec2b492ab0f6a18029f9c6f70f654d8e9b182f6a7e3177c30053ef8cc215429f6c13f01aa474a3c4c0490f1211b29f5c6610d0915d61dd8574a7d30b1c15c8ab4a7cf07249ec52d9a5b219aa5cac55b17294f962dd855b25ba1ed490b4f5b8f621f626a5cd4b085e3d6a798c1d1051139b6798835706b239b27cdcfa9095e3e6a9f1c5f1033e05dc96585509e633cc41ad8e80900320042da84dc96fb2df45a384ed16dd4f8612e90e704c94f7e01080aca7bb19342ec85610a8e47f433542058b8208129edd0d925a64e6a9ecc0cf0511445619784fd22294f5e19492eea7ab0cbc27b86b6a7a70cbc27b86b898f346ac24184ef18f220429d4c63927522a943a04747856a090439a8746a7a309c495253cf8bd609a40ec859ca79b15a459944a38cae414484690c70b2e44e2224c4a30892137a9e5c5c30c7a14ea599c5df16654f269e3812509b6137424983ef00514f1e24883ed09b14f161f1809d0ba610821a1c02706fa0d0a9e1c1610a4111ee23e847a955b4a94325835d278116761ec859d155908a60f48228a78315a4927d24f26014a962ed85bb260215a4952531185fa05f495b931123494efe17e85bb27661bb495b53bd8bb60c2413b8450a7770c2413481d9238d4ee618081df237a44ec89c53b78db6197c36753b58aba42ba9d9c17d03b6080a9d8c3010d3e1ffc84683230cae44e42cb91faa72b1ffc2cb9394a75f13dc09086b90d6e165c2ca861120914eb61e2839ea25b09c4896525188ea49429d5c641275315a49cd52598ba64bdc92c822ca5ab4b5430052a98b8e19042b4939b2552485a9d3d23d26014e968e3872d101547ee8fd90c6a4034a7c89d9200a743156c85752b7851e0c0c95b539b8576194433550a78bd6429a2d9c5b327414da62de939a8973043425c437187560dc2606c04f18191f5632587d4a58f125496347c789ea1f1a85cc65721714b062de9368966716f459946b585fe1ad2947c103251d183e2f392c08b27164c307475389ee1d4a821c5df20850d0e2f68342a5df176c9775365862e4d929d1c10901e144960e99124a52f06cc94b527d83a649f28f9c64d23e5454e36d9152a71f03549c75291879e4a42220c3c508814e260e6932ea6af071c9ab52ab8b764aaa401c5e310050dd60e48374a49b02f4926524b8192492a3fbc6530fed1fae32987ea8fcb070c3f247d78d221f5a3dfc1cf0f7d4c7e0659388a5671b748f641c183824aca96fc0cb263d) (ReplayFast.packedGroup 6 0x18243a451b1866a4bba8c8c5bd0d3d0cc62ab855106f64eb2120c331236206548c88240aa3b07340c1551b852607cc17c5519857209caa8bd40b0d8e54560a48d62a96f41443cd848309de52dc8d550bd8bc642f2786c33d1e19528e1939086a72b0c949ce539386464e4ca5193950d3d544e97e95118aae53d42a85275a4ea0da2a85c2bf2a15543e3268651155154366ad81491d11542e2dd85692a191fee34887faa79f0cac9e754cd86025332a58d439064252c2a25c483024213523fdc4f502420f64a25874f0f42542c3fd550d84e2177c96a550b8c2e1352a19c5dd286531b62948c6caa133d5c29b8edea8df033c127946ea74f192c9d392e0aa0f176c3258807100a1ffc3db87af20a218043358357260150ce2b49432a9e31edca78550586022b12a81d5030a2e14647655503a05e146c75b4c6d8b8e31b286dc5db21b548f63259497247a4b82895c64b22551cde39b86b8aa030764167544b83be512aa7fc5db0d7109ae1358242a9fb156c40154fba4f253e606e847ea9ef13c48994fed8ab63fb2139c273240d53d61e294f3839a161a90cc7a50dd2451c4049218a9e30d7430054ef8c42186c28191cd25994ba632685bd0ac24ba2972c5bd288a4b9434e54ed8bce13cc35954eb86822982a74c8070f6e2cca5c5c5610ab62e2aa73c4bf29cb191434154e38be6114aa70c5db09fa195435954df88a653761e183a2a9b709c416f54d987d2141c26c541b810a506a829c32f20a64882a6bc0d905115356915926aa9a701fc09654c989fe43f256ac63d240d297656a80fb14b94d461e79350a93b05246cb5475858e18ec335546984ee0b7a3fac4ed0fe94ed632586b2a75f0f3c8fa513f8db244fa9d5c6d90d9a167c95a53a9829235a295dc6430d4d4abe1e480390076033c8ab52ad86264ed28f7c35b1f1d1ff606a828889630c2425847e1a8d21ff2152c7e1061e05f41528804a02f13c43fa4f6b83de405a4fbc6e928e9101e1da83b9080d1cee2768f6a891b126c246838c890b038c37a43738ab2531a0bdc301299101d60bd89f7057e0a4434886510a5218e4a4e92ad0ad200cc33587f30fce0dcc14886390ca215a433586910a521fcc3f3831d00ea47ba0bdc66505ae4fcc36f831d275d01d624293ab0fe61cec83786510c724abc0bd8291063a0bf49d482d9054e01d489d49f781d227dc95d8b88a99b18dc87287f3299341bc3739139295b164434f5105867644128d2c69723494f4619693d0a9571954a5552178b8e485a892c03b224949f61e8927ca2a719148a943918db20e42888c171260d1ff618a812b05ee188c88887fca55b0afc328949d0ad24ab4955549d81d2518c4ff53af86964eba9f9c317276b1744826539782121bd29aaca3914960e5c51743918a060e44353949d0c3616ac96643918a06167c2d292cd0c4e1362052c3d508c6177421a8431014602941c851ef81d22d7ca6489ea8e6317449cb454f8cc6153a123c731048d453e22f841ea1431b3485086d0a18b018c86251118b4a420a862c05b08fd3fb62ec85fe9bc347bc97293b48dd71bac12344ad8a524fca16fc5bf222103a616f80e9229e52b482685d109ee378419a80e9229e4c04328829116e627b431c82ff0c3212b45a74de185be03a48a784eb295a1e4e63e85a52099139e1de90ac85bf1e4c07483350ca2431c98082df0f260cd4074930109ce2de216fc5e70b2e0b7c5a044e7a99a03a6408906f2332139c074863901f62782074c8130e8a0cd41488651057e0ad4408906f103241dc3d7873d273643941de81b3020e0bf4914836506ce186415380e9018a1bd2273c4e70ba252b482644e789ce1e4e18090c48e430ddc1c644e781f6139c408906f10261ebc3a2873d066a194414882bb0c764adc9cd82b50cda0ef40d98107096e1e5c3c9870724d60aa43fd872089cf0cd4358866505ae0d2c36f8fed09ce1ea49aa8de0a75f19949d754d18bb617faa67c49d094212f41c654cd89ee453aa65c0ed052d532631c8291057605f495b8303054a1d32a63c63b2735531634881db0b821f32970c63925c1530e3d78598a9830f2425054bf81f627a2a5ec0fb16a552ee1c084a0a75f0b3415f8f8e8e4305ac3905105a20a41c49d754b989fa2d4a1c8c39120e952de2ca84d4a27744ec93554b58b6a097a862c6510c6e4312a56c63b295952ce2b08802a9630afca57c14106cd0b7e24583e905bd1c86390871b033247cc0bf54ad85f6194419a82910c3216643d7873d05764e6c153866d01c60ef42529174a957179c27c86baa18b0a4419a90c4a953079c12f54a7812a0f9420f54a58ac21faa878c0a721e1528e9c991faa08715840ca9042a93b527435353698bb64da2a10c5ed0cc65082152c73d054952862de869ca14f0cf429590a6a93f00e401a8420a46b48d4402548da91a4c02a4ec62109b10b7e19a829109b2137c275811b05be1ada8b3c1db21711e3e1ea85ff0f1e10c23ebc7d722ce42ba853c195214d4b6e2b492db255541fe18a907ea8270f54a0942dfa0e20b7aa4dc11b0df152662b08544a92f192c88d5495a11646aaa49c5db2355497619d92b686730ce42f481df24b90a6629d82990cd5524614c853aa91f42343d9548d902241bc95b548b8bd60f543e7544b87b2512a844d089102552262d6822ca90f033405654858256)))) (q (q (q (ReplayFast.packedGroup 6 0x14c41838bf7076214cc1e3838d07e6550c5cf8bc32632042c5f680c1209d08f6054823d180503fe1f98bf918020eec2d78531019206f423987850e121d9c07880ff0216019c5f7930d038a072c5f58be9170215dc0be920913e908f6aa0953f0a3208f2183c44320d908f65ef85a90b5e1684298841f0a1e31dc2299261177d0496298857c8153550405481252a82106c316861f093a14c4212906d2aa6143c63841258a6210948368bf708562f02054d54101520494aab8bf6824b55042998125078e550c1c683f3047a2e9c9ae86fd0e1249ac5e9423d8a660f1c1c6853108ea41b2092c62d0c3e0494aa0823d0b5e14cc1e5838d0a6a48242c18bd32a3a04d460782a118a108f611e80a10b5216bc2d8862f0a62098422b8c6b17a6160c5ef83f3025e027409a8c4917ce314417b848508de2cfc52e830713ad121659c89d5060e2b1a237c02f077602f42ad855f08de043463381570a1e31a2130c62d0c3e049211ec62d0c3e3194092d31b093902a6aa08125178202a420d8c73076216bc1c785a90142115c2d88531090a318c11e954b2a723084132823f145108f66318c73014216a42d885311862098411e8a271452156c515448597aa16bc2d480a108ae14c429a84850fca54e43158c4526320a7c608462b8a6223fc01c95370c55121663980a118622ef40de827e883718b430f8519093909fe080848481530f2c05480b70176106caa18bb9174502a629983cb071a0fcc05486fd26ba2ea2054c62d0b62168429a861f174202a403580730836550c5ce8131093a08b433e951d181102a613f853307960e341f980a90e061bec0468ba988361894298861f0a3a14642be91f50d05106e29983cb071a2ea42d78535241204d4a8e841a97430f2c5dc441b98aa2f541508c1084ff14cc1e5838d0466106c5d08c21047630c40e885af0b42107c069920904fd2e86119841b0796550c5dc8be1005a2e8411d8ba2977314c45dc4be197c208cc20d83cb18322fd460d81bb17ca14646114bf58a6247d25f0c23b17c12f961d7937a97c30f2c298858123ea2ee40e68c29180e0a7c5e44bc18a662fe41e39543071a2e7c1f9806b016e023437e870924d62f0a092cbc1024a2ff25e0c1252a82117c2c185af026a316c5eb8bdf241214d40c482a1182504962d7838f08be0eb4aa0853502a204942c1812f026a2f945e08bdf241206241508be097bf18b4299861f2a6a0e322c1c5af0b4214cc20f9537071904965ef8125017a2e7c035840128a504962d785a90142117c22b80390b4214d4299861f0266420c2c1890d024a056c0ac8bff17ea300c36385088b072f0c2d785a90142117c22b80bd0a6a14cc6018583024a4dac2719177a4d6423c23645838b5e16a405084570a620144027803d22ee23fc5f586770b054dae0998bf311ee4daca8255578a6231daaa1c533078e550a638cc71085631a2aaac6770af945de5fc8bfb014216a42d7803f08ae45dc5fb5553885a10bc6324b11962204845605551aa9e2cd2a99c251222d0e6e200809080174a5c2a1800b073519f60e9867d2a65553e2ae855b16cd2eb60a48bacaa9b00ec01e8264a1a318048689190aa9714c429a81c3034955260318065059554e6a9c8c6497d72fac5fb554783f6413aa9ccc730a8630825f5cbeb0a86300297fc5310a6a4bfaa47c403209d2e26a9c8b88a483074c9208582a56f485ca4792b6aa8b0bf457a50658a62074c832536d8c9a4db2922c62d0b6218bc2d085350a6608ac049813324894ec61ec93b0aa8710541c655418c5a187c250553f8c5a187c24e51a7a34e46f25cacb95171d54f61e884229893168430f81352105305e60b8c49053e2f7220dc1c7083554ee18a8a5ca31f30048c78becaa7305f44ff55378c5a187ca9ac3c90939001e00393a2aa670f3c977515b879a456aa98c5cb26614e062cf9380aa5f09a413b8874a46b48d4351552d8cbe1b6c96650638906418a8c5c5c90c6e158486f918aa04f409c6c7842b203154ae32a832f28e14ba631b92e8aa0f1094231847f201a3c8481785430db6541aa93d02f203a10ac6cb55078b0a40b29dac5e7276953c60be82c71ddd51862f6866328794c0645c80fb11090d4e31b85bd0bb6192ca30930106a20d4c96a5301a8c218dc2de85db0c964c0492794f1102951862de86372a0e4cc293ac27124ea5182a80c5cb2a014d2e01b934aa6e702349b984e4997732ec66981c50341464e32b832923252d0e4818901005109ce139952702562d0ca1f952989fa13fc5934b4396d613ec8398b42aa3311d420e4273aa4e0fa4139507f825650fa139d52920fe09cc27d839116d143d6a9286cc84e754a4095827289c31b6c3664273a0fe13ec07a834509d628d4490892309c209cc5b386db21e909ce31b82bf04e60c444f250f58cbe1b342d590f4a0ff03d41a284eb1456240c480812b20fe13845a0831113b218fca8c5529aa4e13ac889552795ae13ec8398ac8aa4b16ac63e43db87b61352a4fc5b50b4e527aa91c81120de4972376c7ed0dda4eeaa90c305220909062f28240a17b138c8c546bb8a064f2232cc65509fa1aea283c65921790fa61f4850718f9135e31384d70d99547e95b907129554ec627a84d28f4714a42e187a323794bbe2988582a4b718f49d8474983b60c1c191874925de183492d52efa18e) (ReplayFast.packedGroup 6 0x18e4294871f0c961a3491e92e109de1fc4964888c8fa31c7c49a88ad127618e42ed93db112517164ac892505621c7c01a80390a521714443898b0c8e27d42508b67127e12042ed83d70fa213bc8d5881121c613542d4811b109204f40ed83151189221e49288f105621c7c00a805700b22d9c2c385db0c5a24fc8398905073e0f54231860f23ee25c2316c3d709c631e2158c71f006a00dc01c805700b20ac4472862d12b10ac638f82b10def2374358805500a600d401580150072015c02c849b083a117c28b850b08ea161c4a98919073e19f46799503207a37ec803901d021202fc2b9837085631c7c01a80370072015c02c82b10c5b126c20e85170a1611d42c3920d0b62452481e45b18d6216c431642b18c7214a438f864b233612cc15887f125c22382158c8d70e3e1a34828904111a241cc46c870309061adc37b82b1110d22ee01a803919ea40241ff903091630c8c45d4889916203a444448ad927615a449a471f80ae016438f91b7131e261450e88ad11da161c4a4c0350072126c20e85170a1611d490689490b6240f2456c71f130a015c8db80590b0e263c50e898f00aa00d401c8057115a0b4415d8f9519ae100c7d74a1d80aa014c02b80590ad245724fac48b0072275e32384a093ab14a48b547a784ce1e9a498c039230924460aa8d2a91eb392c1508e7691470b1c15c88a28e3f24c400888f10bea1b3401c849b11ea014c007851b0e3e02b483989108e3f00e401a849b0bea23c449886cd0a2e107428d86d900ae01548db82d300221b5447a8053001e005401b8059280e04dc09f812d0632122c63e94d903ce16941cf871f045645bc12682c7124a23945b3897109f6541a498c0110072126c28788f5001e140c488c12d236523d601c849b11e243a4286914a91e300e43f2c61b0c4e12823e7d2371c091efe0dc83b7251d1e9e2e9822a8ecf170c2e5883c8e43224c15d893e8e3f222415d89048e1322a415d898a8e0f246427789348e07235c27788d88ddf14a43e78725238d19be3fc866e8cfb457427c88fa8c5f079c144462d922a13e447a45b18b6213bc27689108b6324c427988f08b530c5c0f385d12641168601e803b0b6a16ac132458389fa13fc479457789ee13fc47b455fa6ba10aca2443c181a20f02298c1c7078a15342c04443877e1c821e0c3c1088611fa237c32f0642287220dc1370272089404f4375853e376a130c56906a503fe07f8ffd08563fda07fc42f085a3fd2054c41b01521c1c93540a98152106c08495412a7e03fcaa1837508de09842988559005e157c97f8c250dde0ec428b8c6e8abf03fca9f80a902c20dd428b8c388a6302a4a9f837502c214c42af85772aaa30e22bbc55f01520dd4985455faa7e03fc33e851718f5001e37d8707000d03fe1ba85770b06157c07f8c73186a16840dd8c4681ff157c1ba80ff0b6206fc0de8c2881ff157c1dd80fe8b431c0c1d685a88abf18b431783ad2a7e04642d085830aee55045ef85af083e106c1e480390136428c2af827e8c5f18b4a9f81190b420dd42c185772a822f7c2d7841f0152106c08483f3079200e429887030136428c98e862f18ee30b2381d5412a7e0f249868c6a8c5f00bc1dd85fd22be11ca316c3750b0655042988c3118e606f42d883b118ee31922d8c5770b5309fc20d4583aa8254fc05483c902c214c42be86770f4d03fe054837501fd15de1ba80a9018e0314618441baa8214c463b95412a7e2f7c1f980a917ae2f4c2bb8bd506ea2f2406283ad0b0611cc3c1876509d21a6c2d085af083e0f2401c836306b62f2c5e88bdd0232106c33d86df01361b1c8518bd88b070dd4a9f8bc90a6217f45ee955517b515de05483752a7e2f242bb8bdb0cfa0d8c5e54577aa822f7c2c18bcb08fa15da2c1c37517920d8c054457787620dd4aa0953f179206f4aa18b9b015203145ef83f3007204642bb8bab0076456c0e58bc503f6040c8274577aa8254fc1e481190072428c5e3854317360dd45e48bdf07e616a42d8853101424d7411d825f0dfa21cc38f8067252e072c0b58bc486eb4c642d095412a7e2f7c2d78375083e145c26084bf2252305a29ad22b26a50dd61ba81332a8200e4316862f0a6a00ec03b80ef21a914d61ba8133015205045d643758a6a0dd4aa0953f0aee160c95780a902922ec41508bb68de30c34274462b875a448a30fc3b12245160e29a8375181115de0548bcf182a02a4aa0953f255e05245d5455f8a6a30941ba8c048a67033ca9944858de21bba003c007011911be06280bf17450c1e25590ac847b1b1ca14926081ff30c41b18c44815308f4054851b2a7d02a611e80a92a822ebc07f8307083719e48324307aa8208f40548baf01fe0f2c316861f060e4bbc33b849c860f073498240ff81fe18b430f8517093903fe5fc80ff173e030c5e18c0107760c1c5f481b904fd03fe5e1803b007214d429980cb00ee00a4070841b021604345f78bfb07924abc1c68bed231e03fa20dcbf9060e106c0648bed17862fa415093050f7e2fca20dcc01060e2fa40dc8bf9077600ec2998535007201dc01480e10dea2f0a183cc01007600e42d785a10a6a14cc1838bf90776106c5f781bf17864c645ef810b17da107c06480770052038437a441b98020c1c29a81cb030616bc9048bde860f4c4c29a830703ee0622183cbef037e)) (q (ReplayFast.packedGroup 6 0x14c02b828700aa0b542f48b6710ea0b1c6139073113e24ec192836512421d6c24192108bd30c2c31f82611d62201440587af20ee17a443c82c728860d94438831b285517a6451832b273916c60d0942e88433cfc66581ff1dbd0fee1638fb68483077c12043758c82460a19fc33f1efe0a846ea40ff81fe35bc6b884291ad90c0e8db802b04c2014c01a805700b20c0c36c888112ca263c4c282870b0e177c138856927ea25247b68cc9080623b2181c26100aa00dc02b873105aa0c0c436887929e2207a181c2610e62462402b805505aa0c0c4ac883d058e09a479b430384c21cc48c4805700aa0b541818849058e210c1388f36860700dc8d642b18b8e1bba015c26100a6015c143802b06ea0c0c16b85b107f609c4196826100a6015c14385e90d6200dc01c83491dae3d0415887d9084220f437b8898884316ec29b93f085630c0c2d885e920a21ad4158430384c2014c02b828700560dd421085b107f609c4181802b0bd21c1c22888248e0f0bec376c6430dd9108601583030c86108417d86ed8dba1aaa210c3fb0b6209c4130805300ae0a1c01b84211daa05f41fd93bd113110860158421062a22f2210c3fb0b6209c4181826100a6015c143802b006e00e48ca86dd2a110fee130805300ae0a1c01585b10bd21a3401a80370072254c37688c1208e210c18481d90b8e46540be952f2a1232c476c8ed50dde1a941fd83d308422382376c02b12a609840298057050e16c4376837510851bde17f916686071bdc38383030e0e1bdc130805300ae0a1c01585b1006e411c3f488428e0f1bdc130805300ae0a1c01585b1006e4f4438388bd208e1fa441e47078b621bdc9e880e911311bde2d886f70b46195449246f780562564130805300ae0a1c2d88037102a1ca437b88c5208e4eec42446f78b62204483787ec86730a746dd43038c9600ac2d888c106720c0c9f9884280571c1c1308053006e015c01582870dee3b7a015c02b130209c42d84707805626042d882710dee00ac4c085b104c2014c01b803900ae0a1c1968dcb05420a7c1b2875d12be1edc2dd95090b891c0e2008f4e8def1ac48db86de86730a3c19c45b184c221d4130802b10fa21b42d8817d0ded16c6130805300ae0a1c130802b10fa16c437bd3f3103d16c6130886d0c8200dc13b945f1dbe1b7443c4375862e508a19fc29b06e90ac6130833f103d00ae01a802b002a00dc01c805700b21e8c1588931093646dc2d886f7083a161c22f84750a2e142ca81839f207a3c0c6798dfb200e042480e81b9017e0dc237bc039093612cc3d182b1126216c48db876711ca48f446e42b18562191431a87a30ece00d401b8039093612cc383919105f616c437b88e5293e293c97b88488def191491e86f68b6300d401c87032a3216c2383c767100a1ffc3d790510fa2192c9708707292d1f463b385db124a46ac49f42b18c8a1d9c01c9073093612cc3e887ff0562414441847d18c6a0c2c8c847a38f463ac43b347a38ffe414401c91b70fa21e8c839849b09660ac4418c92520822412158c7ff20a220143d787670d620154029805700b2192ca4b92e105611f468db87670bb618b434d8039093612cc49287d112311e8e3ff905104c221a4a3d893e8ecf248413088750bd21d9c34686550c5a24ec839890112a620c41ea9041108631b440a433f867e20923b3c76711c2210c2e989530b8620d43d18655124120d6130832d10e91e8e31f826110ea17a490091fb11820bec0f493208ecf098443a81d90616293c13493a512a51c8618591fa8e3f0c44a114709851a275233ed1590d7117162ed86008b533d5c1ff8cca85a3176c86c42b18cfa2462152c5db21b243349eb4261a36e098415285a912be05f41588055006e00e402b82d10e12171477484031dc9171602a8035006e015c168870919650a9613082b10ece18d438f85c5106a293c3ff9051100a1ebc3258039093612cc152866d0f4641cc39047a38e3e1a3441c85e707aa410445b891903b60c143d1483991121c7a41ac7670c6a09841528835126a293c187817d100a1cf492b8892906b00d401c849b025604dc28793488ecf24c413085a90b8a1c7c1528915128a18dc90387ff06a7414488a42a58b521c7c2e2864b05621a3415284ef090645a44af85290c7222a419486b72422204a152c2610b5217141588919125618e444682bf051a138c15242618b521714158871f0d62015c02c82610dbe161c1a9883509c6418c41c4353806a00e48048cf5080640ea130c5a90b8a0ac438f86b10022003c009801500ae01643b386df0b0e221c1a9907311f62d0c130890a86a722b449d83531289221e32583f300a60164212847f117622b441a8831107324642b48920906b257c2b48980906313e449886350072126c24585e7006a00dc2e492ed05f6509c26c850f23511d9e325884d0ece20e431b90731062179c41a84f906164bb23e8c6390c9648f497084ef0fe61b9c85e892a8b531f4401c849b096627d42e2871f0b5224d449d8839255a22c49d345a98fa200e424d84b30c8e128424085c5110e16a441e47d18072126c25986470942120402b89f50e3e17141588053006a07dc2e682890fa20f5c443895312321c1c2ed949704ee31e440a87b721b2180c2b88573080211a413f8c90910f1c7c31c8887124213bc3ea889e910f) (ReplayFast.packedGroup 6 0x8de017802d191d08bea4d9348845717743db877f08c61e3a0f5c7af0e8a194415d94c7056a1564a1041a387aa177421840ff88fe025e1e3849a80af076c17f849280ab0a3415d837480a7014c75083571d11014e1b191ee8073174c0f58097045500de018922e806b003c033915703a21a02015c03307fe00561d985488027167c2d6822e802314141cf400f8606098400980570056068c2ac800f1302257c2ad85b112ed003e02a800f11ba015400788e104c2217413881a300a6015c143802b006e00e42b495090db62392007c1a304c2014c02b8287005600dc01c80ff001e210c40f883d04e215a4a8486db1091003e0d1826100a6015c143802b006e00e4007887510da54bc2b495090db621e2007c00f0bbe18fc01a80392582117c20e400f84c2014c02b8287001e0dcc05780110026005401b8b4312a654bc0be80a71a61068e02a81a3046e238407f8843232a254a11bc1a300aa0c0c11a88e701fe21348ca895e81ff09840298057050e00d401b80fe846b53a475841a384c2014c02b828700aa0dcc1818035006e21f443a886310ba18fc2ee92eb103e03fe2e9949f045501666cc8ff3047e3ca202ac05906e6098402a886312020c0c485802b1d62201c3db86db120a4f3447d405984c2014c01a803900ae016407f82870b5103fe1b9805512020984138886280b30dcc02a890104c2218c138805304c2015c143837300a601641f9847f1ec90156130823510ea118c2ee830310fa17241ea805300b20dcc1f9847f0056004c01b805701fe13ac02a8283100e1dfc3db84310bfe0e3c2ac82370a9e068c43885431d9d015601580370072015c02c8ef51bc60a7c7c882a3059e01548a8858080ab015402b845a859f00ac130803906e6004c02b8fff0b62098400980150072015c02c81a3074221c478d85431fe90a8e01c86c7200103fe130823510ea118c029805906e60fcc23f8055006e00e402b80ff1dea378c14f82cb1f2103fe01580ff04c208d443a84630bba0c0c43e85c900a601641b983f308fe004c02b8283100e1edc2ff85590b610a0e2e4863f0d3e1a7420185e8846f098414140ff84c208d443a84630bba0c0c43e85c90c7e014c02c837307e611fc00780af006a004c00a80370072015c0d183a110e203fc1518237085e33b46f78efb1e42100c167423784c208d443a84630bba0c0c43e85c90c7e014c02c837307e611fc00780af006e34d468082371a7a0b3e15086a30a86437a151c30304c221f42e4863f006a00dc6738de71df2100c15086a3100e1edc2ff82838a6e21b211ac2350b9a076420283d500560c0c130828308c62604345830f149e201c405943720ee25ac94591cf06361b6c5b382c72a5e0d92141c05304c2015c33c828300b20dcc1f9847f001e02bc01a82a30f4607ec3e88c86854717340ec805304c2015c33c82830bd60f5402c837307e611fc18180371866371476d8c2f05460a8416794130fb6201c301869f13011016029826100ae19e414185eb07aa01641b983f308fe00dc01c84eb0dde1c7c3e8823503b209a46198f4f1b8a3b6c61782a12826201c20242358cf20c0c421823510991bbe015830308c62604421863f061e140c490873b1275101601b805300b20dcc1f9847f1db637141518c330606101420186ef0d46257a3e8c261006a004c01b8c97196e330c14f823b19751c7e029826100ae19e414185eb07aa01641b983f308fe003c0578303006a00dc01c8d6f190e34d468082371a8e10d420281fb05420a8c3bd9145109919e601583030cf2260431f87d10e3e0c6c05388250a0624843fa893a904b014c02c837307e611fc015800f04c202bc01a801500724a2c1d080ff07fe32242148c848e3f19e418189810b924804460805304c2015c143871e8fa3014c02c837307e611fc0078261015e015402b87a3014e340414f82cb1aa51e8e029805906e60fcc23f800f04c202bc01b87a28cf3014c02c837307e611fc0078261015e00dc23182350cf21e8e0538d348cf319e4130805300ae0a1c1388dc48cf309840298057053e19e414382711e5d19e63d1830304c201540298057050e0b541388f6512be19e429b8f628f470984029803900ae0a1c1388f4e846b118c2df805300b20dcc1f9847f006e00e4345863f046a1a7c34e85e908063bd41508de28bd300d401b8c97054232da11bc035007235bc2018c86846b118c2df85eb07aa014c02c837307e611fc015800f04c202bc0098057100e1ffc3bf87b70c0617fc2ac823708662eec1c7948b0a9e08d40d18d3c846f118c2df82610026015c11b823b2916068460f437386e600ae015898504c2014c02b828712ca00ac13088810606265475887ff211a1fb446688070e5200d401b93bb0fa2214a1b9c3730f4617a437b826104e221e21b9c63b0f4617a418182610026015c13882c710fa3ac440287af288621c40d0885706e650ba3e8c311044d1e8e2f4826704c200d401b87d12a5e210c11387a3060626041308875006a00dc90085b90b9208aca4f88e08fa3098443a8325113d1e8e18888c08ecf1564a1745e9860617a44c0826110fa014c02b82870be6015401a800f006e00e4055832b0a0a1bdc9fc82d51316239c16385bf1e663b4c6de8f2d197a350c15083ff029e49d22f4c5e90def197c36d90b68bd30c2c31f868b04c2))) (q (q (ReplayFast.packedGroup 6 0x10ac67541fb876600aa0fcc42103f207ea451d2871ec90dfe1bf80288ec314149a3446b82421e6c846846b20ad0dce08a80db06e51bee0e48215051100061fe83b3018611b43c287830ec21bec000933e913f188c3188498913322641d883b707763d0c7a08f4506ee4cec0a68f4891334a3c6e04897819a4cac22793de80171c743b6800a81bb03741e7847e8b630a3c17e863f0b61224e68581491bfd22467518403194d223685a85a5269d22260678066910f221c64b80c11b89221e06180c9192122064408c97018e323a440c0c3017e36a243dd2c50152468a22bc3df0bde115a43cd07129fd071e01e81c700cd21860b881888f73177c2ee85d9145111e623c847700cd11762d2859f007600fc22e437586ea1ee4834485183fe14dc3da48479c3e38fc2fe8e469077169c2cf954c806300cc018802d196920be32b82b4905739e4727829f1b4900960128027052d208e08581131be51fde0a48d128fd709544fe85b68fc702cc058801f00ba06823dec1411ce90fe61198541032a0fe46a084370162385406681411cbd1eee2ac915285b30a3c17e82d88f6b278407d89ae8f6706f485647b1815218ca3bcc6d922fd1dd695f87a08ee74d848d8405b80b60b2a30ad059154a48a21fbc5db03b609dc19182ff0d6a0e6430a87d907ed1cfe1da83848e5b0a3c4ea4723a98212722f4c323218e41c49144579839e072c113453f81864d4a261c3050bd10b760ed94c50e9e0b72205c27704d22882204c6610af2130a1f0c61705b50e660ed85db04ee520410242458b3e1b3203dc07b013d081e1f0837e8007081c122800308110aae2e4840a8007000c4a8830b10f1065e19480f48007000c021c7ff1d61000e1558033005e000c36d9153008247d41e58de480071ec482885d90a7e010c00191ab12c653f43da890f24a22142001c92f20a24f5c001855b112d010e47588db0ab6000e82885d927ae000a020c645097e1b6c002c65f0d05000e3d89051000a000c02180410ca653b48d585a30fee1fac1cc8723032d1cae016803104ee080229fc53f0bb21724205877309c61ddc40394a107ae1e6c30584cf09ee13ac3bc87e30e5624bc36d86f722a6475c2ac93f10bfe118c430472b8b92102c3b9879b29ed14fe2e4840b0eea1eb429f89508e0f0f1c23f4409848a081c29e84088b9b072c165453d897e122c1304409861618fc01889391d62201439e925711210aee18f9430848b081c185887912ad081e1558245040e4fcc4238b670f6a255a103c2070dba4acc8a685d1057620ec415873f0f661eec8288779081220bc37b885127ae208a103c70710f6173425f86dd0c8600b4018872b12a242a429e87bd0e5a081c0ed8315117d14f601880330a7a1564942867e8e5700b4018827704021c9c392872b0f5a1de439f840920a223e437b896327ae225a43dd2b3005a00c446f870704ee080439388db0f5a1cfa122c24513111ed639f87b525b9091649482450dee264c155897f20e6250c2f091ab102a46044ae873f8b761cfa122c2ab048a25742ad897e881300b401983d50b7e118c204424592fe091445348039006435c820424592120aac193824510f622044c99247072e24a2440c6db23ae24a428187c7128509161938271048921f6a92952c907f52d49bf440b805a00cc1eb84e308151cfe01880330ab614f2155c87d12ea00cc32382ab210642a44a685d1107e25a436c86ed12f625bc2ed827727e90aae155864112990aae17d887d12ea00c4017873f05560a3ca9d473f85f621f44ba80310e7e1ca49f98315107e29740ed820312d121f6185894d10f3170c8de917d0a7d21d6281920c8a7f00c4019863d0a7d003e00792448d77003c35d47e1801e1f820f8c00f03e121c6007944690db003c9f6447b801e11ea434c00f2791218e00790e090bb003c85843f5801e0fd242bc00f23a5214e00791c0909b003c8bc4849801e4112421c00f21e5123e007848e9083003c85147f1801e426a014c00f0051019e0078066860f041c18347038fe21c0c7af83ff1ea11c0e20187028fe3331466183fd19810fc64a3892d121a1f1c4bc41fb99ba07ec7784087810e0fc239dd4c70e761fc23f3c5290c820a343f347378e6e464241ec1592175001e05f800690731a2ca8047c38b7650ca3d1c5bb0f85171e2e387a28347118c0d148358d323daa418c5c324b508f635f823c866316ac19847c78bc61f1a412c63725c916ce31c85b2903f0c34a9843db890e0f6a052c4fb0149050e19b81428b3b1a3c2ce47f583da4f8a309c63b0c251f4634793ce8f87176489647a385fa4eca3c7c63925b51e0631d945e84071704101473b8c764b2238fc63915591bbe325924e8b67192c9e044a38652128a2d7c5af0b650dc601983708d4700f4606469d8c424b1a33cc00f07a207448b1402b87fe4de437e808d001200aa315c0c70c5517a6373906f051e4a7c2c882d88b6319549c945a99b26052476344939192263407488aa890b038c080928088b732a475a83ff1d490446088810f0cd9028e1ea8465014610d2218c03f00763adc695842b1d59101623a91dd08aa4c7c94143a18f021f8a1b9c00f26a10c0e0679117015a0f7c12942cf805a121215dc97f0ba22102151c05f00ba1612141c64f0bba0e5c2b085450f8610c2130c645093908fe1d983bb1ff1) (ReplayFast.packedGroup 6 0x4bf4852424b892e0f2425f829b0982145c36c824b1b3e39ac13f83ad088639a2125c0d5271e092c8948be7178a2fb60e88938978b035409c8bc5285e31dc47083bb17d709fc3e544e58eaa13a214dc517092e0f2424a84bf0982143436c829b1b3e39bc735926b08d21c3c3aa84e509d204cc1858e62853702d40548695271e092c894813910ae01e4106821d267a152c2db827d0be602bc5f380bd05364cd25f3cda91d1e0a8472946f3837a06d40dd8be71dd915262fe8cd6806717f47ca400980661bcc37e8403267e00242a44baf821e1c0c5f5803326f2152437e8009175e02346614baf821e00ac5d78c9c97d733041678e1a97cb32847338ea7174639aa59fc45f17ca09fc59f4bd997ce2f82472cbd70bfa2f64a6a88e491c323841d68eae97d3117c0618a1a97cf3acc46d4be587660eec7aa4be1836e06fc76e4bdf86ba3a325eec35d1bb12f6e6cf85fd1b612f666de85fd1ba92f5e73085fd1d0d2f561af83631e712f4e1b18dc497a336a45e7c29f1ca52f2e749835f1e792f267bc8fa51f223b9c6698fa1020607fc1db81b9017e523a3dfcdd11f4a3e4477387bf19a52f1e0878db9196e3bd477e80e3017e0edc0df86f4804b00941c6424b84961ff25decea704fd1dc61d980c726f20ecc1fe8770977706dc0df8e548a6f117c7538e8319463a1c5de8e4b1cf6100437e853723c50126018845f14523a9c02486f30ed61bf45dd8bcb17922f1c0158c9e979732a40158ea4978f2f1c5e4cca526be34825e3c53707fa0e1a14dcd17053634725e2c03d0386019a5e1d231193d23d647a8b9d853a0a7c726424b81521a5409982190502494c18c85f50496488c9fb919e93c327846ea81b91b6927860db81bf1b7508de5ce8dad046e33e46478da113c236c23e5c7cb1b420a6c6ce4b9d817a031c67c4037806e0eec5ce829f178305246ac403784fe2efc935870b0292356401b8d32977f06dc0df8b9c9343117c514926b0e161bfc5dd89a1177b3a0c651935f1a352eee7628d2d26be32b25dcd40b273d2ede0a58d4e97631b1c172939f063206dc0df8215173b052469b48d183562e7446847fd84320a043fe83190bea070c0f7834504c92ebe0a08ca0907b20f46b581491d412eb61e5844308452eae06180b71b0d2ea60a58e3091af367c72c8e730366286a468c8d711a12e9e1d9838491f337147b18f4f11f23cba5d1c105005515962b9856d0aca2e0a5d0cdb31cae0a8474a49659a5e32bc0358964973f36f41af8dbe911300ec4444b3f9b8a37246488dbd167e370a5cec03d00cd2e6e2fa941a91f306fc47c4b3f821e06fc1db802a917f22f40a588be9673324c1ac8c94955b39d479f835f1e6d152e25087230a96019a552caa520620ec48084aa587760eb480f4a3d816e030c6a3492599de323467a80bd124928b651680bf018e330a516cca1018639aa4c2c9851a3202dc6504a29945228f451649fb93f6349251ec0c3017a3202516cca7016e3492514c0bf018e02e46434a279e5e0d647a244e59cde37fc73884cd899a1392005c3b10015288670981511a5d287667c8daf02ae366a49fc8bb127d286e7358e73077609fa4fec15b1d6d27ee0ac8e9893eb354c1ac8d6693c34d7c1dd8105037e45c244cc1bf06b2226465f49af9e6a0d647a549a39b3e33ec0a78dc69343040407181bf07761bd24cec1491b0d266e0a68d82932b05240a68d02870712bc1c1498f8076032c033498ba49a492c6a348e78292239a2c6c58d131334640ad8e708b1b05342c64985817e02e464148939162224c0a3858c9303372c665808b00d63532303c16702d2019a302c6070b1218124bfcf49029a39924bdca1b12ee25ec192831f14c125ee5168a37147a1f1c52449778b7a18dc86849759e6e39d41ac8f4c92e335340a48e7492df143c4b5ce1f02aa3dca4b4c27704e226824b2ccaf011636ca4b1c27704e2268a4afc27704e226724aec271133525666d481491a01255e4e7846313b524166eb8cd9120a356a4a6c2671299254e2f8943c929b47541b0894986ba3a224a2cfa706c63aea4a1c51b027d24fe67b81491b3502ee05d8d24927701742c349398b0a51840334935875a40521dfc03f077e019a498c14d1bf124be0a6902c83fb07f4048492b8f6a15a42ad89fa924b2454675492181760304640491982b634ba07ec0e301f924561d8827e92231e2c1cf837d86fa1282487d3410259242e13b87b4921305246cc490580d6022a480c27704e2208247dc0e3095245d247cc3b704fd23c61ae8e8e91db23b46d58df50a3a37b2476c8ed0a32146c6f848ed9b52145c6d948eb84ae0702473c14b19f923960998faf19ae053404591e91f6601ac2008d5927063e92470c27f1b61237e7428e7106ba3a4246ec217282d236e46d88dd037a06bc78748dd91b63c140d98f3491b706c40df81bb1e0d236678881af1e6d235e0d981bf1cb5234672e81b11d0d23360df9450918b3ccc7d185fd1f650b0616081070cd923062b492b68cdf18dc18582c70cde4cc245fce050292343245ec15302821f3a45dc141116322c40a88910916334240ad8e1081175354045410b82161bd2456c8ad116233c41fe8ce4916f1b5c321865f0d4e167c366850f0d0619fc0e98115059522c61ff8401200922b68008cef080640aa454d527085a10a46bf4421991a)) (q (ReplayFast.packedGroup 6 0x1a5424a849709b2092c498c0ed29a5037e4768103026e0b9425e84c112621efc4d181ab008e236c4f0803d00ce037c03f82570166109483994d301c203c4385878708da09e438147bf91f20d8c3df49a3826e239659f836311c924c609b82e501521a5424a849709b203b4a698383006f040c01b89a30bfa24c201bc03711db0314516417583ee04dc25e84b302ea01fc45f858726e201740d591e120e64944096844301c225645c188ed179e39fa5c1cb831b4e323c6d083b317452e0e08080f10e161bfc13f83b308ce02446524959945a03240608ca6917f22fc5c185fd05372f4473f4175897a130406f829b02ea15f49b8853106f742741a3424b8f1650b42214175945202a434a88bf17a6092c24a849718ee03b40ba423f8db2003c4a1813705ca0c6405486c10d8a12f428b84bf0d2a14cc10d820b145216dc9c68bbb173e08fc8b7837b073e1094a038bb112b22f740a48d911ae60004645495992b20a7c5e34bdd82060eec13f814919fe00ac63f423fa71a14cc514887b19722f74497823f02922ec413f8d0497bb28a42b2878504fe26525edc1030a2e28a401b8994973f0b9436086c5173d2eee5dd8bd394522e744d08eb91cfe06fc5de4bc5945215f40228bbd17392eee09b80a9173f1a5424a849709b2506a5cec2371b512e0e72a8e87053e36c2553c0212839285e2ad8569154d21467478ea3194e214472949fda15628b45f28e6082eb50bc0ba909493eb05040a68e42933711541e1887a89b34ac426c498f91ea263c13d897e931f23d40a588be92ff09e41ad824a91eb23d44bf482b9056501c1ac898b93420862415c101145220ac01b89f502b63f824bdc2c7280d1ee63dc897a91eb23d44c485fd029a3f824c4c14d1fdd23d674f85fd1d3122fe85589151cd62fa46504893829a3d823fecbd31ba11f3e69681591d3d08fe1d6823e8f0b15ac2b8856317051dc645f87ce8d7b008c0964383843205244cd421993fa3492022c57d17761594743400f8a1a12fc1668045001e027404d8095241a086409987e50982145c25e838324c2263c99981ab0a66445c884812d004606243b880eb826603aa1c1c13317720e0a225d26b1b862f746e74383826623d210cc0450432130425e8383131e06ac28b844b12750e0e02282190a2e003c25f83f3013a12f436c84c1131e498435e87fd070610940d59403282a2f7c50b83b308da1e1408293788ffb027418c910d26491af6140910d04a2500c18c8a1d1d16054c701421991621b6435e87fd1771003e02282190a2e130425e898f0356003c44981330fca498499985330ee31dc40a68f611f960d747d14771820605344c48f930ee23eb24c4c0c713120ecc13f8363173d26267a9835d1f81224e0078517112624ee0a0893a9127086400784bd0982263c0d580450897040c0a0814d1c6e1dc4720403380663cb2007c219097a13044c781ab0a2e01144c4800f0266112c47881cd17ce2fac1d98e8d1b4e0a84728444b912603247318e61053a367a007c989043212fc28b8045001e498220dce6f0bfa3b121c1c89301925052007c425097a494c065807700761a5409c841b043e084c007844b142e0e0c9b888f0870703242348e671ce20e0c73449898432494c25e84c1131e09f49924219931604cc5dc898b02660864a03941106ba262250ec30b27f523c6478891494370524687498b84321af445848f1a1562ef2449ce6b11e239fa43dc5f308b211541f383a2843321ec10c88929277053471e48bd885e3e6210cc2191771224e43d8219271e501c5ce940090f7505c03c86d90ffa2ee445840458a1a011220cc0c51315011625f82cd008a483443d84150136125c24a8419251631dc449829702662ee2449d32324c11af635e889290f7143443d47cf8f9e22f40ac8d08922b2f6c6d4487b808a105404d84970792125425f920d09821b6420c928b18ee15f4166829b2646498443d88f5a80e500414e941090f704cc3fe8a1d0176092c50d44198832027405486950d8a1b0448a93f70c6604e4175941a8f97040437a40bb8176262a075c8f50f9501161e480450982145c28680eb251631dc081814b029205347ee8ddf1fc235a41d680e3018e263c0d586f4852f05040a5814d1c6503ae24a83c9092e011428680eb01521a5436286c10c6621ec09c80ed05da4a5414b487b87921a545e240eb81d6494c0a6814b275103ae05486950d822454319813901d60bb403c812d256231f235ec363280d011624b83c9092a12fc02285170a1a24ec35e887b251615f243dc0a9092e125434a86c10c662fbc09c82ed10f52fbe1e483110049285ea8181551c151af625f82cd097e12541e48497008a130428b850d1276026414d8bef251631dc35e824b019223c450b46bd81521a541888bc50d7a468c1c64bef879212fc24a8497008a145c286893b252a02a434a86c50d8218cc5e2813905da532a5e2c0a9044a084c99e85b692770b345e2893b24a6027c03c88b0978b494c05d826721562f149458c7704952f1605486950d8218cc48a813905da009248ac6d90632238634a86c105c218ca125c24b1d5236a448a8eb891af1af493748d1836a06ec725424b8bfa238205dc0c9017501161e484bf049606ac260851705aa0a6c04c80d5008a39849c481b71c910a6e0d5893911a101160228e7311ae) (ReplayFast.packedGroup 6 0x1bcc49091e1086e095c98b88db11ca2142011c00f22a2143c09f85050a0625643fe8319127647848f2843729a60d4402e85f504ba008c0d249598a1e141425f850b0ffa003c09f82e522a208844a1893b23c2479498b894d8de6014c4a2c14b1e99250e1e893709277143c007883c925f33c47638df7154a4a3a490c6f3121225c42fe890e918b2314a864915829235d2487c99d1d7506860b981a0920b0f7c9bf48f191e23dd247cc0c512410d56312835491eb174c11648f19e12150c7ae44198bfa3fca05dc419017523b615982af1f1d239e06a8bec806b00d4027828691c3361c0a88e3e91af094483548c586be545a3d5c94d15590126024950d021e1eaa45fc281245a0c62444c8891c26054c7504899908e05043794893999633d42fe8cee911305040a58e34905720ac6e5487b86321bee0fb86fa8f57031c9ad83fd0f5613a2428c94511f120ae6fe85fd1be11ff62878505001e04dc93087bc8f9740ac7b785fd20751efe703814114351ef6510814102923452121c27104851ee6552827e8f0b1ef470f46fb930225941b189048de7426473a46bd828239022b2c3df0b9e107a24ac149092915260a68e388a6f01e404f45318c7e4b020abcfd71c5a055c6b044d98f1645ba126c24d050d12560a68d9488cf4f1c553441b829a050470e421b843646ba1e1cc770fc9082e1938321142e296a048c09104150e0e1ff8fbe86ff1694508437b8b3e52221adc5690ac22c5201bc103006d08861e183a4841f083c1104357857229fa1aad3f70fc90d460f39090867f174c20f433986720d5c1b18e9c86733d241ac8e70860707449ec400f8a36003a174d345121d0b9e2fa825e84cb08dc2fe824a8423088c108424b9ab20544714423f8b4a490a11bcf331c2e055c6a1409181223e141aa8f7884334b9c513836306b63e120fdcd4b1ee1072e0e5833f06723bb20e5c30b01d904662de90df01c103b65c58b931709038631f9190804b1904953400f897e0094007811903960b52007c50d001d00ae00f86bc801f038401284bf01da4a2c0ba8eb3001e145c25e89430fca1b5499985f5074a07ec46d88f501be00ac4bf8b3f11f107ee10a828082eb0f4489040ed81c2009400784bf0a2e12f436c894329e604dc1728319042a037c4788eb311b607dc47288f906c6053446240e1801e009425f9389027e0384076928b18ee145c4c740ed801e04dc09f80a9092e125401286950d82238493780ed2685038605486950df608540e480cf25fa060c14091e703da17d493786c104c9037e4768958804b1434012409186b20d7c7dc4045829605246b34037820204146d04033935e0d6c1b18f8c804b12fc1668024805725645de8914804b0244015800f0a2e011401284bf251615f407088ed00660b9c3f287bf266610dc01b4033801e12fc9458033127615f408188ed047e05d2015c00f0a2e011401284bf01224a2c2be821901be040c019802b17aa2f22019c57d049500ae476802b179600cc0fd8cd6805723b41dd85fd113200aa10cc045004a12fc048928b0afa145c00780e111da1efc0078517004a12fc048928b008a1b6418c81f701c223b42be87e513461b540d588db0bea069a070c57d117d011601284bf01224a2c2be8517001e31dc4c7402581224a2c36c84bd0a2e1304007802501c20114091812705ce4ddc140887b062207a490d83a525f2004ca1386a30c620dfa022c4bf001e130428b84bd0db2024401280452516086411b8083177108de133928b0afa0bec3f286d5266616ac2fa8c7d20d628a44739407177e106c13f4219801e1b6418c894281c34a2c09d82370632020c3b84045801e145c01284bf01224a2c2be804501c208dc173937700920862173c7e5229508de830910d0501082e74c8e7f06a23a3a041c0cf111209f405580b10042020c1d194e281c30094048928b0db212f428b84c1001e12fc4a18137178a1f9418c807f019e2224999827d015d009625f8091251615f428b800f18ee250c09b8237004a048c18882e905ce049c14085f50d460dec4158994804b08dc0818495097a003c4a184d9026e02a4048928b097e15f436c85170d2a0c640fb821b041600941f994a7025a03841818a2908ce24bc2b287850705119e2be8bda883715f43c287b913110e0e37a904f167108de0078137128602449458c77097e15f428b823702460c4417482e7024e0a042fa86a306f6262c5ce437ba8de439c0bb884308a508de25f80912516011424a84bd001e250c26c81370afa1b6428b83190436082c01294a7283e04b407090e7046e28a45ce8eb90f0a1f2a11bc9a1046d00960548695267a009446b85b684971bcc2b2824b1e6900ae796802b1979092e3798bd8847f1e144fa417582ea00cc0158549197905d61b188ed175d037e113895913fa3a9c06f88511d71037e8558bd7083617f40828bdf001232b2024c537020a0122048c6c10db212f428b800f097e250c054813705ca0c640fb823f02ea040c47680df0b0e15f49b8853100ba06ac12580910706478483994d301c21ff407888930e160d8c37f8fa11f22334c20191e88123040c0fb837b23c2109483994d301c2024423383631b9e07ec64944679b8607ec648409181e21c2c37f89e106c61bd41d98467012233424f0c6ff0f0e1c0c048846d07663302125c2e5097a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15f410d91cf217e0f0c20240358106034c00a800f006a01ec0e7828723ae484a03dc00f002a00d403d8175a1ee0b3203dc00f0106045c00a91cf006a49f428c882b025e0884930836f154a12fc4b582d5019206ac13f4035801e0054041807b022e034c09a812f006a4e3c8e790a9097a239c20d40358cbe475c8e880350b5a188c17b90a080f7003c00a91cf00f642fc1e18083026a0054007807b217e18a431380d3022e04bc077861b0a32473c4cd9253268e0fac12a85f32396114c42192730302152a092c35d1f6d01ee041813501a6045c0978519097e09f4930800f002a473c110869504360f440ba8125038e09942fa82e70b4e079c03d426586a24dbc132421b810649840078015239e0884415836f108e03944b5821b0bfa06ec7db427d810649840078015239e08848699299035215f4423882b11b6039410dc02f154a04041b781cb08d21bd20ffc8a906dd072e4548789021702f40648d4c81af035c29240eb8ba24ad2041c1cb0216003c00a91cf01d6112c9a38475010503ae085800f002a45fc90681cb01d6149425e84c1107a11f409b813f05ca0c64174827d068d072e0078015097e042c075852508ea45fc23e813723c2086c09f883d05ca119a075c4bf001e00548e7810b0afa14640ff86cd0da61074946861b0c52189418d83c918ee44fc8ee8497069a03ac869811722520dbc45484c7039209f418c81cb28cd131e0b08607267249dc44540eb868e0a048f885d301d5125e08584bf001e00548e7857d0a3210740ff8c7723ba1b3430d913f0c4a0fcc34a8169092e48e493690ff21a651cc09e44979056224c24b8aa506de22a48bb44958c7e0972233c319059a1bea1f5c5f30a32266c06680ab00420faca6f41f9892a3b220eac9191d95042e085800f002a07e40ea434d8a6609441a683470ec648ca041c99b04a20a0493c92250105112e46b91bf20d507560ea810b062f003c00a8525097a53e20eac10b001e00540fc81d4841f1fac50441f9a17e189c30d9347027e04dc172820e83ab12fc0ea83cd0216003c00a847f00ba02d4068813f026e42cc18b81f8873f079c17343178c8e4eac18a8627041f119ca6741f9826e04fc43d82e51079075600780150a4a042e28c800f002a473c085813d03f207549a385331335075625f81f9001e00548e784bd021642a428c8221027a49b408b912902d2473c88e836f1152083c86981d506160bf456641d59faa075466e420f850e06ac0e4839f03aa249464d41f9801e12f428c8015239e07e485f85f3041e1f92105c0c101863d920fcc00f002a473c110810b097e1464854813d24da082c0ba927d044e228c0fc88a913ba0c2c8dc420b91261f2c0eac36f1152100457e830b28cd042e25f851902c2003c00a91cf09660bec085826703aa453418b83152756167c14086490fca1b4c1288c770636266c1b788a906d21d743ad87290f5e416459b8acb0b8e276a0eac117021612f40078015239e12fc88e826702620bec28c8161117e0c4404181d51b32054472341d5a39e03b4758880b20ee082c1b4410b802a12fc0988519001e473c0ea914d0c8e15f42cf85a50d9a189c3f28723059a31dc1c68453004205a4056810a83ab005425f800f239e15f40ea435192d60d444704265868e1b4a0eac519001e00548e781d5217e17cc30d86270fca1c8c107cc77267a114a0eac4bf026202a428c800f002a473c34a84b30442112c86991bf0bea428418c82cd0c36189c0f387232396181c0b4826504ae43fc10781d4892f030451e444ba472003c00a91cf044212fc28c8131096609963e5889312d60dbc45484010bfa17ec57e866f15f5042e449896b01822a94415884701ca0dbc13281bb0215106e0e591b887ff003c00a8524873f3ec4780829f1bed0dbe817815b1b0d0d46454895e84bb16f49b39190843723e44c241ff8a324a0a075c0d9050e0a04098927a817704240878dd6813710bc6c04099916222ec0a68e44806b131c262803480f3106ca0a404983fe0ffc77b403788020ff46524023aa2a3a5200ac023002a14149304015801e1ff425f804907a2143c011807907e615f4099809d0136141428584c109b224e44a192cb24e206ac1cf836f17da02ec01b8db7114602640758015089503ae385935b1229026674a89491ce901e625f804907a24e3425f800f0ffa143c01180790132027c09993170f55026625f804907a2143c3fe8023001e04cc04c84c11272074c3d54049801e0124285850f0ffa008c41e892101aa0a240e79029026623140754049809202740114087859a1eaa024c00f0ffa008c49d84c10266142c2878079097e248446e9129118a2e82011c4bf0ffa008c024821b2706021a10dc7fd00924e0c01184bf001e1a5420e80a90a1e04fc281850523c2479402e84972166253436482e51261021e20e89430a0a1e2a024c50b0ffa008c287800f027e1074281893b0d920b948bf84970b5e482418c4023897e1ff44ac85030a0a2a9c9a6802b0046250c024803b00fe123c32394ce80931ff425f850b0a06141428789590046003c553934d027e0c5c01581890d36130425e838d124244a45e9950d121e242448a81bf009224ba011c5050ffa25642818aa7269a12fc285800f00461b2c2828503154e021c287813f0d2a12f40548319043607dc06f9371071a) (ReplayFast.packedGroup 6 0x280a4b2cab5063a2bca156c2ad12c925de0df81b1036e3b4246cc48f09391f963f288d8830f061c113415382a6052c700497597823a1a476c8ed1e31136619084d8831f45fc0c7493587760ee449a418f8c8e063a081c1070206041474046718c3619c2498c0a9126107d60fa92fc92d7192c968866c92c7258c812496585663c424b1c5fd206d1046208837892bf00bc0168c92844b0b1c5304213842608942db495992c62d9a4a6c2c7142500d64a6803486af0b1c1ab494d885210b46bc42a392b2253481183b71ff50826104854d054525661dc8958815f06a40d3801f00ba02ba4acc3b30776400a4a6c3b5077a3ffa2e8d0810ba125261638b66928715842b48a40927f0ee485645d183d217441bd837f0b6d24ee2558fd080b7017402d4931a7ee126a497c2b9058e2a2a492c2712831248618e82b924fd246631d90e48533460414c462589061892472c8e5169d184e1638612922b056c6ac436389060d8a487c9632556242a484c40b139923e613489e491e305d451a460d8ac20afc19293ff0c1a3c9a473c2bf11cd22fe32a88be91cf0c941b248e593be4ef454148c5858e231246fc4bf0a41236e2f8944e917f195c45f48d181861e22462c2b915291e3e3c08b3a84bf47f4a214089a586180c04483d3229d070e0e181d1285d07b60f6825e81db03b45c3457b833a15ec9f7431f8c9e1e3a121c1df063e090a334c6370cd122fe3258a8a9177192c32a8ad88b1718dc2c548b183d61d322c5c58b299922a67e384a91f89228e2f8819f0aad22468208ac485331ebc31d85bb0ad20a644ea487ba0a2524a2c5c4a50b1507ae14681ea90f3120424e485d85724e52428c5ef27dd1a0e314868290831ba4404921c8ffb4584670479d9fa612a47ec422b8b7e08aa2e5d1bd0d3e172c3da472d8ac225da1b1c3d90f390c4e189908483e70d8c46f417783e60a4c0bb43f58c620fd22dac5b528f110563148680837310540dc8eed036a3cd21b7c36f1e990df6a6e8c7706f91a5e34b82971d390d8e3968f7d06c63cea3fbc15502ba38123f5d1d725111f960d881bb1e1108261e28209038d06e60de81b887eb0fd417c472f86560c841938a0689bf217426f448d891a1cba391c7231c1a054c74d42eb82a61efa0fac1e7261103be94c82eb03ea03bc0144697852e1a5a3dfcd6902a238ca3b1c49b078e08e23a4c3cb038d1cdea3f8e6d1d360d8c7a3472d86c20d7c799472382822ea237dc14b1fe11af66b481491d391a5e0a98e108ce7038c9cb46718c4e1262199c197066518ce33986710c650cce19980f48d1352fc4da406f80e201bc3e6435186a2108a12fc19f04bd19be32592a10cd518962ed949509a918864dc8abd277a294a2fdc6910e5917ae1908a648b8f16f42ed87488b5f172c3a4459d8c42189c33f458d8dd213522afc1591a55136626c92288a971d3c8c08549a97641a229ac64b06460a3ca61905889b31d3439e919c898f0c8426187592945131601d803f08a912864218458892f28ac53e91a116791216694814d0292363a23ec47d02a6056468a447d9ad6054471a446f88de348c0a88e0888df05040a48d1088cf106c458814d0fed06e60dc81bf11b63acc769424184e209020eac1d5029a527222dc1bd2061112e2ed873687cf0eb41f3439ba8125042126c0c30735070e0e1824c8837046c45d441989ea43c21fbc5bf07ed03f608080fc882b06ec5f043ff835a4e121f5c5eb0b390b3e05f82ce87cf030c2af43d18c7e48d21e6c5d9231507c634b81f08787052c7c243719a8a05640a58d1886ab0cec1aa436f88323f8a1adc32b08dd0d5643c82da86a307340bb405380a625d21a6c4851ead0c5e8f6831884fb50fc87f84dc84cb030c29a4263807e00a42478377094109664688e49036e3982124c9c500ea26da041c35b0105086e10d8b7c848b02a412c825527ed086e10d84f309de2ca210dcb2f09f22d420e7d0c9219a171201bc45b006e22420e5cbd71cfd06067e58fa306be3ada0bac27104ee267a084cec31d6e100465540d787fa10046528cd106b2337a06ad29d0c05026e2dd85c10f69026604c814d0d79026670781551d85021e068911681072c7458c407b8d561ab430d8244806b026c8054015810601ec06a800f002a473c01a8087039642fa01ac08300f6035401a800f002a473c34a8317217e17cc30d86270c4a14941e680d7043a083404c40d7a4a61a2404f40998b6e0f9ca674087810601ec01a800f002a0604292840f082e027414091bf0492098a03dc083002a003c03d8109217e073c0848015001e42fc31285f3268e01ec04184bf006a035c34a8099041e494c1128086813300540078083006a16340ba800f002a00d404c410980f60f340078015010612fc01a80d7239e0884930847f0b1a0fcc2be841503f207540de80c50211072e0e581cf882a1f920e5c3c3264506060078015010600d406b807b079a11fa084c10902eb04cca0781d4821324fc45d88b10f7e04241b8854880f70ffc01ac083002a003c34a8035013a01ec14090d3237e17d41248355214101ee04180d3022e00d404e83f30a32003c00a91cf00f649f40ba882b24c20b340078015239e49f42628841001e00548eb91cf044200bc552836f03fe04040e581ab109a240447888fe80f700d40418519025e003c00a91cf097e)) (q (ReplayFast.packedGroup 6 0xb741368b0504e2177c2de82bb048224941218b330c060af408780b90ae909b618081df227242343ab874d0f5e239c31b94cd27360b04137826d09cd0b765348a1f27722ae210dc21b063e0b7436d8fbc863f0c2418582fd13922c2455c86d70d51086e10d82dd864e29a210dc21b06120c2c17e89c916124d9455c421b960e0b1c1668f7683e7048457f41818ac21f1a084c7ff2321012624184f108d500de01b831f0db2012406bcab1012303ec5b54049897e00dc5b3831f0db2146c28684b300920c541668091079a104431d87d515ad02469a491c30d5e54a419980f5057e3e2a024c647227a424c3c989e110da215c98b81f2806f0c7c36c851b0a1a145c323913d097e12cc16e803700920c54849904d0f261ed42948091140628444f585690d1e120c39d89b6812316942cf87b50bb60244229838f145a27bc24889e681230c541668091091648f2048c21b12ae0602024c9c513820b1c31d85db12d60ca44d3403785ba0c7c36c851b0a1a145c26084bf021200dc579878115d500de13b8647227a0c54849904d0f2612f401b835508c610cc7b09129030100de2d2859f2702114c9298443027600dc3818533225240a40488c4101ae01241c144bd96361e0459043558f1e2d1a084c31f0db2146c2868517097e12cc25e838f02120c54849904d0f26167c2d2835508a6136440993d72926410453c44d98caa0c543d78309277a416410d84d91d22050431283d707b2299a084c4bd071e0b7418f850d097e12cc084920d06aa101435388130f5e22ec9de905914c11a9ea498890821312fc16e88bb097a0e3c18f851b0a1a145c323913d09661a9c839845506aa494c37e88130f5e416455f8ae107ae13bc312814102111bf619790c88d4f22ec2ed86a70d661bf427c83548dfb2b2c3c08ac68d4f09dc2e0881510261edc3d7860320b2248225ec2dd063e143428b8647097a12fc25986a7241a4d248e1812b12221bf45048ad88dfb2824565892109f24032353c5db06aa124450484d9a77a2a52248c655235613bc241908886ab0d549de8a8a86ab1e049de8a8485bb191c89e84bf09660b741aa83230bb61244038c2ff0b8209dc0ed839907ee1ad4961925f005a1f64038836506d20b4430180bf021e023446686fc8923176c20889ef13ce0bf432a875286ab0b5c18f86d90c8e44f425f8249097e191c18f86d905ba44f42488355233228a4551449183b609dc17f84b30e9e1d3439487af092228a482d8b5e8923471c5c64355a3322ad216ec31f0db21434323913d097e12cc63e934923861e4c1e9811b05f60b742488a0306aa27aa248c1db04ee0bec1908491211a1d5c9f4836486ab0c8451342dd8646176c2c982dd06aa122e27e84ff13a50c7e323913d097e12cc8bf86ab0d4e0bec18a85a513fe122c63e9073269e0e44275850b0236275ca678381004e062426c8a2114360c8418f8355851e0d5218fd3bf0966280c18f89ea944328ec5108af30f022712510d23d1382248477f44d996ce13645778ac9058e18ec19785e712d513665b38a2117121362510c41116cd27fe32386ab062a0bec8bf913d097e27fa3eac4ef0faa297a50dc7b5143601d42088aa294372e341fb8b1893ff12cc50d89ff14421ed451d947d171a44145ba4a3b95ce2bac504c63b065e176c5044a218966288451d8af3138228f69de8a6094771e044e28a2d865e4e9a510ca2114530c8425993a7118228444f58121144f193c30a4a2186424efc501910513dd27fe5b38a210c72289c5b3832108224c444ff4a2796ce2b5c57782c70f66195463a912a943700545b38a21143603d2510cb7315ca1ed45ac812109e20c840ed848320920f5c58b4a1b802a489ca318015142f03ec4f24a1193da00544f94a09858e25aa4fec30d240e09dc87d494381f603d2209c4132a9e291c2b48a48882729144a18a42881b104c20685b693ef12ac2548f9c93eb3ed40a68e888f671ecc4f0c4f709fa2d3a4dccff1029a3a82219cb2d086613dc59649af89e213d453b496989e213d457b495d857e0c2c14682a701ee45d249dc33b29d524264b48a3a8817102c4ae8908915322a4257893a934728fc1388b7888d32d041388a2e886713fc234414f829e10ca054c0a928b9084e05482128c6702a4319420f8152083a108c0a9042126860548b9a933f02a49fb4835815220d24cec0a921d502160548084932b02a4887498f8152427a4c5c0a9234910f6054843c84a702a41294985815247aa2dbc0a90b6d10661cb8418904b17f41b543cd879a2d9a250c5f309411fde4c287f68f672dec2788b6a8cd719ac3d9866c8fef2dc42788b7e88d313f459143cd96f62a4c0748ade822718dca5088050f5e201c3db85bd25d220941e693fd288606bc234811284bf097c32687f68227044c49f49898bda08aa0c8c1910a8d261627b94b88fef1764a4c41f9a80e07e433387f7029a349a3fbd20b1d791a5e15f8b66852f1a5c14b87f692432b2c2318abe8e9713fc27e8a768d07188c34141c380ba070a312c4ef0c49184617e892085d7046c17544df89be200229ac3010e95104617e853487330bfc1cc407d80fa10420f6c5f103d915ee2f8857a899f138c865911b0c120f5c30889f7099d0b0632882c0809310040244307875e0c1a4c0c3fd08e525fe1859254907f17dc41f42498492) (ReplayFast.packedGroup 6 0x14dc945831b05b61d3c3db84bd150229cc55787c3154114dea878537150229cc5578aa90ac211ca29bc31d0c2218540b084b30ec6148225ec28f25160c6c45882da88e716fca3a92d3286910d693486328743536c1d085dd07aa118c21a444d86160bf41cc43fd861655121ccca6301f62b6a1c3c281000d0d36a7b84e310810bfe1ec829c856313fc29a40898bb6170413b81db0d6a0bfc1cc87d901110a76180812107c20c843ff8da323221d44305858c843f05547104045808a27ea10bd093071908561909228835b06b45c682b1049106b6359893b102a164ca6282dd1365043e2ed8323021e43620c1c4b32999042e1eb8624816f02dc6ad804d009e0b2a05bc01b009e042c69c8183016e087c10b8d6306ba001a05bc04f0036042c69c8183016e00f425e8d410362041401f8d7f191a00b468380fd053a1c4c6b18215000e030430f930f1b31042e14f8d06816f00fc6bf84ab095e36346cb850b016e1c2c9358d06816f00fc6bf8d87007a12f440d84af1b2e12ac6c68d4103620414315850f1a5d0236143800680df02dc016873326bd001e0038dcb011a387c7b7810101ce01bc7b280f10e161bfc0d68f690a3e0ee48ba84ab1eba0d347ab83fd0a7e332c0699359021615bc1c3434d99b605446a641ad92de02366e58f6f00de3d940d68d4d0202038c04641ad80de3d94097926d199610941058dcb0202038c0d68f5d075a3dbc12ac40108da423c07841ad9b96038c080806f025e06b47ab844319963d941f98f6f01e21c2c38781310dfe1d5479f86f1049906b66e580e3020201bc7b281ad025e332c0008f6e835b10949368d4d1ede02360468085a4ce4d7a037c5130a323dcc7b480851eae0ed4037408d825e332a042c5131ee614647b48c3d011a0ddc6e5815511f6387c1de8f7525221104042815b24c63532046c5131ee614647b48f5d075e01be47d8dca800f39d47b78dcb01c606b46658619056e05844b8814d1ee61e149c18f650bf601fc2ef814b187630dc09f82fb06ca1d74200800727461e0c385846d08e61bfc2ee824d011a170403741ad829a3dcc0b08971128a1e1461e80cb263e4c94226932904ae09546e58f5d1e1218840d68edf042214dc1f9899f069918860b0878512e2372c071814d1ee64e0c7b285fb00fe177c9cb4619829a3dcc0b089710f0a372c0718f3727063d942fd807f0bbe0b0c9cb45fb875a0ecc7ae8cdb1ead10fe1bb843e8bbf02d406380ad088a3d922b7c04d00c2018c30343878202038c13f80f103561c2c38787f1077e1da43cc8f751eae0e1c2b7917287cf37c46838df71bd610041f3442d885a355c7d1842b1f3910b62168d510852354a216c42d117916ce4fb8f9a8b333e8c66a8d5707ce3e7223dc31103d21f7c86e81c9013a16640b3860708f60e2c20e4599862250122c4c295024647c22bac1312211152e0ca826903b21d1a277c907124e1f1c4a041f389e207ca26cc86510fe220c435907b10bd13062fa86ce897b0abc6a0446b8a0a104600a85228593140c5538010822304441648366821f0fdc08743e1a11a048419083e108d50ac617e869103b609dc15843eb8b7e50d21e6d0850f690e0e07d824086ab17d4a9642dd85fa0c8c15c84a30ee61d5ca574243848209dc16e89c720822044373824285bb09dc8398243139621ec3ff4243836e3ac44e841b7865e06dc18a820304861bb45388a6d059f0b1c2d94243a7e6090410181b70486120c9de882d0fc2272a121c2410caa080c19790c910260a3434689d5277a1ed2101c24101f629ba0dbc2dd0485043e2ed85c105fe076c1cc8277212e080c1b2860306d206dc1dd810f059d0b7619782410caa0b749f98355162e1ed4a9190c886ab190c14782fd048219542cc85fb0902120c1c189cd06aa272a1c1c54b24b90d5612086550bb617a408d86dd11190b7632a864727e60d5420884b305b90d5632a89cf24ba547c8a38afb10321adc27584ef23862c3a16ec28f05fa18ec43c861884870cbc1218abf157a0b1c2d98aba8487190c89e86208483086c585824303e62c2412086dd160e2c1410d8b0b058e16cc5804241848207cc58483150e6229a437689c916022c1c9548b0484832c1455c81f316120bf410d8b0b0bb61cc44e4916714d1086e0f98b090db229a419387311392086c50f82dd15ee1bdc9678b071606410c582421b83e62c24120821b15710b760f98b090db21cc458281f31612287c1388a69064e0e4457f86d913920a040ec85c1186e0faa120c32103e62c241c88aff024248a43a886e904822c1c37b8af712d20f6426a8481006e0982120c32103e62c2407589c91602230458241f385ba2c1c58285bd06662ae414783050c7e0aec585869b04820c842fa86f92a5a07ca16ec2dd16090cce58282bb16160b7458386db237629a442e8a1e85bb3ac440287af05ba0aec58582c728862c0c534831f864e07aa16ec63d16010aee15d8b04857b0d0432b863f051a0c2c15c82bd05ba481c8de869f0b12431c409881901ee1cf43a2907724ae0a9c8c99087036a05ac0bf870d27450b761a087ff1016414483b9215029a421a15ec2b9061618fc22883650b124b8c3ac42bb94d24f5c137c81104db1b9c758421b862a0d1410d4243865229a2120cb0915720c0450f81df11aa29a414891390e9e423439a87b70eae))) (q (q (ReplayFast.packedGroup 6 0x4ac29a88c28367199489a881522861dfc2f083d91246200c1cb85070c1e124421c81b30776041c05e9160853b1b9c87184eb0a0224f4491913311c649444aa8ad51089086e10d8299925a03ec455421b89d609bc89a40458066011436d86dd130e265c2de89331d62201c8a187b712ce176401f803d00761e8ca7e855b1106244c3008267107d01160378033008a086c4c3899727e621549f289668437150436c85050a0626344c1856107e10116019806f0a2a143427591070d8e14143618503008a13bcaa7895a808b013c2a080510b0a006400b801b003a01145a1893d12461f1caa78954808b18dc2ec8561008a00fc01d878d0f9e05242558d7c808b00ec48b88f325d60f6414e8045106e22e423181e90622086c3519102843300ec4ba4033806601bc27582190db61b7414c82a512da25e448e82d184de5382152c03f007a163433085570aaa17bc2ac8903121a21941968b33219a53fa14cc03f007a244c4be85ef1fd50866019806f007e00f4027805104325184152829912250a96037803f007a0a9448385ef084e154a152c03f007a006400b801b003a013c02882a505322d0a152c64b09d600fc01d949710261ebc1528457069251d2152c4eb292e20543db82a511a616fc16883498ad223f2168c03d0076171416893f104ce20cc84e8864854b00fc01e804f00a20a662f782298846154a10cc4eb11fe25b44b9850512fa192ca4b88130f5e08a4a3a403380de00cc10c86db05320d7a10cc4eb12fa179c10c89730dba25e44b685bd061618fc9768657113508664be8219045325b42b4894e843313ac9da88130f5e192ca3a403380de143428a84eb04520a942139461009a012c01f803d0076013c9c885550aa60b4c143861b0b3e1b7c841831506b60d2410c87371d2e00cc3338f830856353a214d3bd1095109e02780510b0d0a9645280fb124d08a6a30803f007a1b742c686610aae15542cf85ad0b56175c2ac8229132e261c11a88828453012c0278287084a109c114887710b221bc15288311042216c904831120961362114c32d21fa205440891810f6e1b9c59988a112aa195c418863d279646f4461947102f20bec1148844884f260c4b088ab065221fc2dd865704e2073a1afd46112390a6628a84eb0076518436386d90a0625e44b68973126e1a2c327877107b2120c08d92f10f421e7c14c894e80df013401f804f06be518436d806f12da25cc007841b123901be01d803f08aa0d7c213804d0096013c02886db127200f421486190c3e35ec78e900d036610bc8098107029205442188e39025e00d40378ce8885f00ec01f845506be109c026804b009e014436d89390852186430f8d7b0a360524756442982b60d7c01d803f08aa109c27d803b007e11541af8427009a012c02780510db624e421784291afa248c2b08926885f00fc01e803b085e34f42a18d76884f013402786db007e240c483800f11e6106e16a82c70b650d7e21384610926188420d893309e618b4218852111be12cc49386370c964ed440988110f5e1b9c336891b06be46f2316c9330bce05849e9881920ee528c447441b884e1184310841b01f622ba249c621132e24b420dc4f307b200fc01d90410906204487184d50836054428d8d8888c3109c2308997128e4d24319812b097e124a230c461122e119607d889488c3109c310920d269204ac319851b097e4c0434d88050ffe1ebc82884b3007e00ec35388ef1266264432784fb0c5a18dc33686690862118423281bf0ce637a2353c33b29911a6e9a4812b0c664c0425f920d0d3623bc8bd89908d374d2401f803b08aa18ae2c1862a8c67483400e8051047118b601d803f1b0640340a484ab2a06404a315c11b025614d49804621807600fc22a8913121a188447b93490b06046c09585351165188601d803f08aa244c48188f30bb6006ca49862d1022234c3738a4f2042038441988b305f602740f492588c3f00f401d85431a7e10ac7904619807e00ec80d8d95085640b22c6c66112a510be01f803b201e10bc6c244278dba1b6401b8426894b16347ac4427807600fc22a8521084e160c48984fb1265109e0b08427124624cc493864b22560cbc40988190f5e41dc252929b12351296163882528e9109e30c803b007e115400c8017003600744c38b432082404c40884a50956438c6bd900d02a2109c32384d522aa24f230cc161007600fc22a86191226241c197861f05f60b1c829461f807e22a438f88fc8c33012c01f803d0076013c02880352026041c2558d7b1e3a40342318587203617f40d98f5900de0a241438ce927220274041446f807e00ec237408d8096013c11982710119185600a865f0dae47fa2fdc65f0dae487a01ac035204d177e27f84f516fd164ea01814d0282389a2c6cd4908563d821d0c0a7074115be47c8a348a7f1b648e741c383860a1a29bc959070d136e9d08f5b0f4512f675881eb100911ce28184dd09b616ac31392cc829f140ca928503029e1134a9692cd0c4e0b3426d93fb1f0204c44fa414f8a06113436d90732692483463e811b07a616ac2398b45163e2bc45b385bf156650e4308874f0f6e50d407685bf0f6e50d42ac877f08c61774331854f04560e3c0a744738a06483483984bd15da2b345608a630ca211cc2b48ae8897b140c9e3934902364834839844d051e) (ReplayFast.packedGroup 6 0x16602c8033130e11d448985dd000a145c288845f00f64acc4cb830b0c7e0974960826704e2215444185d3013a17e48cb408d807e16ca03dc991007e24cc026804f083501be02c80050066144401f85171266013402788ef00de252c27189970dba106c4c8406f8066012c028907308fd0166a3080050066013c02886db0a22147428b8585009e0134169803b03f201ba002c059000a027c03d9461009e0134165804b050e00f4096808d12da228443b865b064a0c2c15c828d0bca06542a58f0b06222112046c04f009a0b2c1f8808d06222164185818e825b00f44c188ab057221fc19682711e09027e1a2835a800b01ec14c81b300f604b418c803308be0234027804d0596001404f885910b60d1c18e91b4813f00f401d839e800b005417d946104ce027c00280fb123900162ec872d04ba18d431e800512b5086e18582fd119104b603d804d0032005c02782cb0436053c4a388ab11920bf409681210572388210dc0330616013c02682cb0076063c450888f002a1e742898022831f00f478982af1f01027e450889b0bb2125203dc7310096013c144809f007e00f401d8505268e4dd403d82e708e1027e019804b00a245fc23f408f88ba11fa02cc059006600ec05b808f013e142c0a48ec0813f0164047803b03a9023e01d80b70066144c28c815b2069016602c803308be261c31f881d011a0c2c441808f0cca16344be85d904ba046413d81bd0ac6041c8b0408f809a00fc027899105aa0b1c9018932811700fc01e801d009e014495d818f0b3e108c2ce4059853a261a022c34b107900ce01980450366012c01f803d0076013c045808f00b20a241a48007120220fc11d405980660114045808f0366023404f88ef1106086c4a584e320560c2c75884631faa1ffc4898311211a0164467831b2579086e01f803b0436244c0ff84632022096c499409f80660114045809f011e06cc12184c500b213ac18d835e848700cc022808b011e08ee11d82bd111508ee01f801d007601440ff823b0a1e08e204fc1b3011e023442f8eb10ffe414404f920f10c9027e262821b09d6133c435408f811e1cc414c408f8366012c00b801d009e0144144809f0692001c121838d1159022e01981b30096013c045808f0512001c13b917f109d023e01980450366022c14e83f3007602dc0fb873124a2450404e9209128e243415283d309e6023c380920f02a21d5440890e309d2134a14ec3490e62265a045c033008a06cc046803b016e00fc14e8883120a244c1a481f7013a0a945d5806b01160f9a1a4c04b009e0a2442a8277000d0a76019804503660a7401f803b08420d24212850903fd108619792510aee0d7e13794fe8693012c01f803b009e0a24003890104ee241441942a5807e00ec2108cee853b012c02791410512001c13b883701f6209a12dc23b0956143c812421b8a0213120d9c92301f6228202cc03f007616849bf4045806601641a480450549016610d8019002e006c00e8b43002a518410d88ff003a006c00b8019168601644838561009e01442c288f3007e00f480f84ab1e49016610d825b008a51841a4850300b2248c48e88b9122e14ac14e87fb0b7216f495d892c80b300ec02c81b305390166a308058869300fc01d81fe853b011414e834910cd0a76022829d06930a948eb429d90ee00541af87c710d6140c28f425b91e603ec445405981f6226a022c25b28c2016414e835b043610ac02280fb11e5011602280fb06910a7602c9461068a10bc4b68877032a006400b801b003a0a7410d8b42885f0d140468059085703ec4334059914201641a2808d10b1109e18a86ec80b3228412d9461009e01441ad8859084e1b3c32f858500b1109e1ad885928c2226c01f803b0be6222c05380451aca0e5c1a4425b84b6109c19288a0884f096c18d9461009e01442138585064a0166a30803d0076229402c889a884f0c6c01d865f0d9e17cc19e81b311150fc6480800684b70c6c12d835b10ce0c6c12d835b10ee086c432946110e600ec1af87c710d604ac23e435f8ab621ba1adc5a11076265212dc25b06420cac42d40598ac2016212dc31b0d2a012c01e803b009e096c2d0883b0bea18bc2db4349911e065448e4045807e00f401d8044865b25e443f819511550a9601d80b7009a012c01f804f00a2140c17488e10856054471d429d807602dc01f803d1e3e10ac791423b807600fc44e8149016d086e28284c484333e9c2158f9e8367029c05b406f809e0134169803b114a0ae4a2d40459a763c542158f16806701bc0198045036608645b3821900de00cc02284eb226a204c3d782c723e6255210cc06f006601140d984eb226a204c3d788152286194c10c821b0ac251d210dc90712b653f44934219809e00cc2a0806f008a06cc028858509d644d440a91811026194c3468515009a140410d8941124e120c16a895b0b76156c4ea86412922086210dc06f084a013c0198541008a06cc0288585043613ac89a88150f6e450c28a850d294a51142b0823b27fa18142df85bb12360eb415280bd08da1e0c3b284e902923b1211dc03f007a00ec133883f053a0a9411d887f27e62402152c03b0956362a14ec27110cd086e0378033008a449c0d9c4eb226a20442a085150032005c00d801d0cca1b74001821b13060a745a181b3127a248c1cb846f0236)) (q (ReplayFast.packedGroup 6 0x1dac387926b179905ce1bb844125224d5c2a68173087616da182c4b705d304045e642e79f76056c6ae42d58f7e05540ad8d0c85a3176c2ee8b488577176496a42a58be62672141c78b0935096e18594750ff241720c2c121030900360069326847313c4a254193806e48120c8c5fb01d75524075411f87be20d2089c443265e47da001c0030db21b6c08940eb80b64c0c23f81150a4d02de24e869d0935000e07586f704b603ac0018a5d0af60fcc25f8409025a149c23f80d10f7a2a9c11c4003854a172415d82830a8217d407591d109d619940018a5715862b4432d85e309c6454c2ac82d1016e1f1440387ff090e12243bf91430f36028c2a381910a8a4ec40c9839301e6047c83a42d189c6172430591310f421edca1a8ad6854b0a941418ada854b03ac2a08283054a22dc32f8ad7002a185433f93af0a4d0aee1aa80ea854b191407542838bea03ac141952d01f629643dd87c6850703ec52a40eb81d6044a0f5c55d0ac22b92075d3f303d603ac85482fb050603ec52d428381f6269c3098a5e83d70a74075c1eb15b62b640758ad7137a1e0456940b7a17a02dc56841eb95b218dc12d8ad109c6295c85e880501ee1ebc0f58a5d14ae2b649cd90e50ace45d46fb41eb94ae454418d81ea82270e6431f825b05060a945688113217a2974402831f14ad0a9612d863f202e03ec52c411395a222d456b84e302250a0e56c901715c1096e05b819f8722053a05bc35507d202dc5658a5501f6067a05bc355016e2b6452b819f86164174402873d0f5e2464a6383bd04b502de1aa894309f60f541f484630a0602dc63e819f14ba0a0c14ec0fb14c1067e331819f066108a650c80fb140d018e13b838680c301840318228853315f47b0902d04e2104a12fc32106cd083e068820e84bb05e47598767279504a6090828f060a04a4978425b8c7e2572121c5bd0c6e52cc1cb87c12182097c37387dd23220d749fe423b8c7e1724390423184e2001a10dd4ef22a90016002847a842f001425041f9800a0dca0f8c00511b103be00280ee836700141fa418f800a137a096c0050c0d0466002847881ab001433c40b7800a1aea047c0050fc1023600281f081170014438407b800a21a2033c00510c50166002844680a30014118404f800a214a026c0051099012e0028848807f0014421403d800a123a014c005005100ee00280668067437c998401d829a347a00cc5db01a9005e2dd8fec800b005c00c8005003a260c2d88922803b001400c801706460b5c10d803b000a0c8c00e8033228e20648648655125900ce00283230066117c01f803d0fda0b6443f859129a215649c889790ab6258200ec7d9094622aa00bc019000a005c00e804b109e4ef4455404b800a176c019845f04de53842988836803b005c002801913062114491911510221b9c52740178032007425f80170066013401f804f0096260c461892323e20c44185862911520b2c28894e68097012c25f8019002e00cc026803f009e00ec464892d23e218a416588ab29ce0ae428885b280970cbc002403b8b7a00142ed803308be00fc01e863f061609748fd811921de09c432a8559123a4e44433401d800a1ac400c86df009e005c02682d5003a0ae416388a4803b00ec05b801b82a238aa00cc017006e191c9f9804b003a005c002801b00a2006402c888480330064413948d11490146450801911850076323801d00a20c549b18217113d0166002803308be176c9eb88150f6e10a494d880f10520c541e6401985ae03a45b393bd0031012e01b86dd011501162e780888037001418d83290646447c4424019905203a44254017800a011400b80190dba006c3258655124d006e0198045002e006436e801b0a3a001402c84fd0095016601d804f009a0b54a038005065e1adc408906f02360b1c91489410256231a025c0190dba046c00289271246245c32585db025617a445c401b802e011400c86dd0066147401b811b000a0134027801b08ea06dc1eb82d5000a012c31289490119012e01d897b124d006e2648017009a012c027805100360c54174401b80a200cc025909308fd006601980370096014429181310d5a1df4047401780b2005c4968019000a006c49188f309e601be185863f00870cbc225401b8032046c00289170256160c0964019800a00cc23a892d00de138c15d401780b2046c0028033031e04ac00b84750032251c4c1810b11d10066002801905a224f200cc00509c652dc02188e2802f063c095811b000a1ac400c801700360074219807b036623dca5b87ff1d622d0a0d9c0052082204437381b307b23ac449e41b3800a410440890e325e2119203dc6b10866251c486832f00f5063e0028045006600ec0c781b30b0608ec8b682430d7a14640fc4243800a1ac41a5423b8c5600120fcc03f1fba12ac7f241b3a0e6063e026804b009e0144174407b86c652aa022c07b025600cc2898511000a1ac401d8044825b22e429a892c80f701640198511009a012c027805105d2440403d812d122e24b42718332825b00cc2888513007602dc285803f0292446204fc2d30f5501ee01980050d6211d4284405980b200cc2898059006600ec28885a880b300ec24280050066146428e8059207213dc2c1806fa0e6245a02cc03f09fa40642559032800b00cc01d80050a22147402c806f0909) (ReplayFast.packedGroup 6 0x9c05c86df2166484c291402783d202e41bd80ff0636009c30d86290c4e197c33182f7010604f42bc9212827b442497a849d0a3200544cd8b6701ea088415f8125885a04f424b411f824a001a041c0270cbe0dec07f86c1010615e485985228107009c1bd80ff0d821eaa013c11f027e059c013857905a5009e88481e9044e0dec1bf80b911ea03fc04182f70d9a047c09f92f50a3a116428d812b063607040138065039a50bc0b8c3a502e2055c01a93fa82e309044548a1d085a16642788af8804f44240f4822706f60dfc05c88f501fe020c17b86cd023e04fc97a851d08b2146c095831b038208b42dc8187004e038c1d38171048222a450e8156806b23141ab84e3006905c60ab892f05724fec4628357090618fc4d784e30f89055e2be814d885a04f448a8fb2827b104c076939d16ce2cd49b68b3c823f0dec27041178cee2eb424d40838c4618c4176817124d2444497d81cd172e1b34884813b0a36147424c844308a604ec91c86db022e03b431f80830616087c7be4083918a24bc15c9017010603d208bc24b02ae0d5c1ae81fa81ff51dc26840fd89fa0902064c0c9018233ba078c0f116aa4fcc47240f18fee2d543d980f104820cbc07e8657150503f62ed823a81e32d5419784eb086610145aa87b308ea0f7c07f85ef01fa4fe451893250142159419f87f701e207645a5826b0c7a0a1207fc38f169a491c2ad8b4a81fb10cc2fb8b550f66176c07e811f133a173c54180f10fee2d2c32b863d28e103f63d98ad108662d5407e925101e103f62e380890b9e2d4a078c0f109ee13f44ef40f193e613c44f540ef9bde371c6e98c991be6221c1dc81bb005a1e22073c31912fe008a071c557275a154206ec1df0bca065485787d70f92054437540d5a19e25dc7c640cb8c461052063c4f505fd02fe0ba856e817b0cd43b9407385c601ca05cc6990ba102d687489a0810b1874498407385de03ba02cc2ad11d9011e34186230c520354340402f88ee03fa011c047004602e474a4023808e02d40178fd300461e742558fc900b2358c99493590279016601780230f3a02f4023c047004700bc7e98ddd01c60404630917501e20ee41da83bd075e01cc3828fcd1f863f6c7e492910e22110407e81731e260acc1578fbd1f02083c0fc8022808f00bc7e98ddd01c604043ce84ab1f9203c438580470ede333405f8fcc808f3774071810101e21c3c3cc870b0f0e00bc7e984ab1f921e7402384bb0cca031c74a80591f02520c0d882091e25016602381ab022a01647ed81bd0ae63cfc06c83bf0a263f0c7e689811fa9016608a8ddd01c604040fc83c51f9a225c02c8d6319ba02147ea40c782c200bc7e984ab1f921e7401181410296113c7178fbd018e10da017c02f1d2a02e46ee80230282052c7178fbd0a66001c06e8673005e3a540a08e2f01963f340a68fd900460eb41d98fc919b63f0a06ec1af036a3c4c4758ef0805f3774080802f022e14642878fcd1fb23f54a33815502ba03347178fbd25ea04bc936853304ae337421280071e26030c2008001035e1e247e183ad07763f247ed912526963e0414f8ef081973a54011814d27063f62063c8d704ae039c00340bf887e3f0a05cc0c71f9a031405f80b901ba3cfc66e8d6308ea032a06ecc61018a02fc05c8f3f19ba358c06e92df081e105c12940e7835e3c4a05ec0bd0a263f32031c1f700c503761e08fc924c211147ec80dd029a3a5206ec12f0a3237747178fd3075e129c99640cba4a607dc03b80cb18c22374106821d1de210f496f80dd0466093c7ed870707823c4c7e18fc902d64e1c38b929680e70ebc1da8fc906ee3f0a035c26524c901a60de80c504fd00360738bcd04aa315c0cc833117e200345d2812f00e62f8a006c25518ae2f34073833117e2036c0cc80e306b60ba4297852d0a5649ac006870500d201ac3b68bb524c60c14056425581ce146412a419981ce0c940cc8c4c84ab0cc45f84199895212ac62e843f189d039e0cc80e7027d06660cc825500fe314c0738bf1018e032c5e6814b029a02ac6258c5d04ae09449948c1d1856313c0d783ad0ce50956073832d17e106660738bf102822f8a073c2e90a5e14b40cc8be301ce09545d2802d00da1b843829265179909565e68325189a095462b8c5903322f8c07382e901e21c3c3aa80730a1e317425784cd189e0fcc221407385d214bc073802f0a5a00340398bb501e21c143b680690a56055462e948726b20c16212839d189d06661aa825518ae0c946268c59179a038c08b83c918a60ba4297852b018602140788bb50e0a033497a871d007608cc0d581990dea30741dd874918bd095612a80e3179909561a48bf106b6314c1dc852f0a5a0ccc1b18be304aa2ed418287910dc201ac1aa425598a60d245f8833306c62f8c5e682e9025e49b45d2842518b2030c1dc825486c72f341dc932c86b700bc5e6433386922fc46298333176a05445f18c5905d22f340428355825e2e92199c4a9066631721a4cc5307722f341a4814d18b90d260718149176a45d4199c325189a12ac66d8c4e864b0ccc62b85290a5a0c9439f4333864a14b429483850666314c1a48bf1022e036c5e683b70756317c62781f9269630fc14f8c0a86930ccc1988c5286670c942968529174d0cc60a08149029a2f8c5da938318b90cb60a48bb4864b)))) (q (q (q (ReplayFast.packedGroup 6 0x1ae0a98e23028239e2022c6db059900d648489a5069a02fa013c149176d003e36380db004e003c36d82cd0b25003e01380db068a1b1c007831102764c94233400f8db6252400786db0db24fec01380db068a1b1c29080d3118a0a0404c846700f2138c83384750815009e06d83450d8a1b1c36c86db0d2a147428d816702d200d491c9325015209f405585a50042007c22982cd004e011446293fb125e1a541a280a912920a0416692390b4a114c2dc8425264a13c403982fb069a208c077809312b238747b0806b198d024e31b869f100e460407d808589360e04955804280e7169c27884830d1e25241a28281264a0bdc145863f113e0e041df81ab202e01cc4ac864f121612b448740739ec23d9c6638105077200b44684027868a0c44013927903860e8a022c28100e626944ac8909008a138c205841d077e06240d580bf09e23ea466a8fa31dd612d41dc80c32a8d01ce70b81551e6500d628e80db068a1b1c36c86db00e600d40428281059a08dc4d2840b0126138c9a48908810b05a41a2831b0b120c4494c802f042e49e40e1828703a20e94166814c806b01cc0b4851b0a3a036c1a286c70db21b6c042808b0b120c449fd9299005e085c93c81c3074a00d41208a1d1151021606d86c7010a4d2436d88c4810b1b6c4a4807302c20c6c08f40738a36147406d86c50d8e1b6436d8345063603b409a80952532126c1c4803d00e6021207cc281046e242405f84f11c4e05446ab40eda7f203b4166811681db1074002828125e603e44a440db868a1b14363831b0db604ac09382ef01da058428e851b025e4bd406d8281022a2524462811f27f2107407cc35701060e2c3c5812d22de12946f4901303560a6405f827b01f21dba08fc6db0db24fec31f892f057227f480b89a8822b1b6c16686d9022e1a5424d811506f217542db4117a7f210741c5878b22de055a08ac44308a9036e36d82e501da0b341a292f502d204bc28d851d02561b14363831b0db2036c002927903860a1c0e4942708b205c2076c2e5068a03b207ec6390ca2542a076c6c70db21b6c09f932507360b3450e940681a750fc833846680fb01f410940939aaa3892022ce2502aa3eb2021ca9d00862a8c02284eb01a62a7c0498aa10c6e2a142818505152229ec8b480c707b229b452d80050f6a207c1868277058e1ffc40592b90f3641dc978814506d9024e0498a6d00861de4551409380862a8c04986630bda011427585030a0a1b645488a8514f60f5c1d0822b141a1e84874823914b5034e02280431546034c2818a9081a7010c55180d30dee29ea069c0431546109436d801501a64acc0c8861481a7010c55186db0126198c55080c714b646ec7f38a0d0ab208d2049ca9b008a010c5518093153e1584281850515222a143e38a7a8127024c0218aa30cbe2a6c02285030a0a2a445428a7b20aa1f1a049c0430db62a8a022c0431546011436d801523ae148c506816904e21fac003404580862a8c54f8045154218dc75882c7100a1ffc3d7908d28862a6c331928b06364e74506914b14b648a408d812126922a42022ca9f00862a8c36c853f153615f4166856107f5010e02193f30f6a024c52d83f7008a29b2049c093103241dc40886e71d622a8421393f3153e1ed4163827706120cbc1b240938126010e0218aa08127109c0478a9f1522192c9ea404381262a4427b84cf14da010c3da80052a42296a021c63f061e010a049d07301a6046c0498a5b056229ea069c09314b60cec31f943f0e960c042258a9c812741fc0458a7b150a1ed431f85e72a550146904809d047d00fe98a803ba2fe1232017c1e901b60bdc01782cd097e442a017c02f26de49cc06d929903d20bdc14a80270126188c3148b970076047c366910b0a32098c2299261086607fc1ab8fb48077036c0f482f7022e12fc341402f83d2036c17b8027022a047c07e802701a6036c94c81e905ee0a540498223007e047c07681150c522e5c09e851908aa00ec2d586cd005d00ee09e851901da009c06980db253207a417b82950126088c01f8455023e01445cb86990c524fcc08a803b063608440b78555005e442400a80f50d2e0492017c433005d00fea4380ab007e20d209ec0db03d2442c17b411f83d2036c17b81178a36442a08ac1150b9903f63418051019503b601381e901b60bdc94c82950126188c13140db825e009a041c35709ea231201dc03b004d01460e68050807704bc91d4027804e12fc041402f804604f40034027805e009c08a85790595009e0138520805f07a40178083044e23d41bd8eb30076073408b403ba5460982017c51f004f020c013813f005e1474343402f83d223d409f80db0af20454017803a804f020c11381cd079e07a42c088f5004e03b429180fd0c620bc41bd8eb3030e0d441e081ed069d03f60e68699086903b61e781cd025902e607e81f31625020e1138eb301da0dec04181cd271253d4a9e86708107009c0f480b90dbe001c01180ed0c520bdc178808311ea0dfc1bd822706ba047c66c417384e61eca08fc6df000e0304011835d1bae1eac08f8eb30fca0d3c08094a924da3ec40b98f970886114c28c928482e70edc004413d86ba3ed2076c22706f6020c75995110afa009c05c80ed0dbe047c01140ed844e0dec7599511004e02e407680ff86161b7c01140838af2) (ReplayFast.packedGroup 6 0x15f416383091efe03d403a895117021784876856708a200cc4098275020e03ec3d7866a80eb0a3418482c70c961a34258837509020e044eb403d8dba0b34004803d058e0c2496b403d8c8e00f2006c309001900f604c805501ea4e2c03a81f700121b7401b90830b3e0284054889f09321fd49b18127007902a62218113033a155a050c671088605cc91088130e8a1ebc9cd85590aa606348c94055813201d40fb864b0d1a1b7452f82bf065202842948639247e297402a82cd051a12c418487e902fa0dd424082291dc20e042f895130c3600dc24c405580ea026452f80a105f60ca415f80550e721cf4828875b284a4852050c07515ca02669de832f014101d6004807506460264050c277254a010a04cc00900ea03d204ac5df166213dc5a4409380121b7a042c321277d020e8458658802717d489b801280d7057437d8eca80670ca415f896a806302fc00340098db61b64035800916ce03d419391db001f194415f82910c6e0c042c594cd02f61d0c3ac87f3056a04441b28367273606bc062891f09cd002636c800900d60254007801505fa00cc2de93310062201a019c015029e0c8454b812124521d3c018d1810109003e04a806b0db2024c9cc80310be617d42f6800e80631b6403580950db600240088093029e00c415f82cd002a1a54019834703ce02640b080830935026630881212979020e2908593081a0f1c553838c80674a1436a403180d60bf436c8009012a024c0a782bf063a1b6c166801103ee005434a84eb0a221b1c28286c301063e147c480310066333a007ca2f0bba003a04ac6db0db201ac8ec85bd060218fc1478099030a025204cc30123221ffc846880b20ee0c743a08141210d02561808a950642140c1174057881a126a008c06b00121b6436d80112492015c5598a01063a466413b908d0eae4fec1b2407f8bba203a02bc06b0db61b6400480112492015c18e82910b7a18fc166831905721be426381470105015e4d983210c7e19748c8401180fe024c180863723221ffc846801109d6140c1f089ad051e015a008c0150021024e18086372322202c83b87ff211a52c203fc68904ee0c849fd918680d71b6c36c800900d601cc03f8af114c227041938087857218fc95c407f8db20024035807300fe298c19380090db2298c32882bf0db601ac03989c304ee0b344bf8319029e020c7bd836518860034571863b051a132c3af407f8c6e25fc8c8880510161ebc83b807f057e510c18f8a5c80ff269c13b82c706da052c1b24073a44e297a035c0090db21b6c0358af114c20c9c5b3863f05723ac442e830b100a202c114873d20ee000c0f3925706ca2afc0bc945680d7002436c86db0d2a01fc53180f50c6e021c2fa800303ce294c928898507ca0274166809306360b1c9f0818d27ba2974945851100d610741c58072812718dc04e830b058e3ac44038805101646043d7907728860d9452e8267047e097402140878e5e51ac11440839efa1b1c7bb406b8a2a1b1c035407f80fe0024913407f8c7601fa040c003045101fe00486d907320c9c03f826d0fe501fe15f9443097a2972008ceb10ffe423419082d903c6165c17e863f0b7a0a3c37c8057101641dc402873d058e46741b28367054e06d40b093370a421c2c22f8719002215a40bf407da7860da203cc1eb0f8d01ce164916e80d304e401881368067093420084e50e0100c603e849a804f0c041908049090627e43ff94ac80430f641cb84ed0eea4bc2008c5bd0065003e51c8a4b26aa18ec163864f0ac24b62004c6db0db2003c0048011004e01cc46282970d861afc282850d09d61c8c83087710142008417a82fb12924fec1ab892f07b2177431f9191100e1dfc255843880431dc405982810fc60084071894906ae0ae4018827100d101ce281880080d30cac70c4027804e1b6c36c800909d61414281811b12924fec1ab88c507b224bc97886e910123ac2013c0110012003c36d80692226252400a8027250a452a013c949002a442c90d8281004d01a636d80091292003ca148045802a4a12013c0830671004600785150a36147400486db004e0042018c0f5142a284c50782431415009e0989285221605b436a40119002009c018808305d60b540ac8d128013002436d82cd001e145428d851d00224434400802720c203e2018c5f30b6a1162013d10d019a02c405585f3010251e2008c0110aea4bd2008d28b024604c497c91090352085c01380110b6610b45928f0d14ed009e00885b3085a2892008d06d093500260048045001e009c68d81591cf10026022800f00120044282843700d500460078297008a0024007807f251602ac043805d0a42069c00a80f501f628d47868b60801300248a59285001e4a2c36c86db002a2d9c07a80fb16c22da49b68b588013011428680730a0a4784081805d00be144411e91e501be07bc00785f500fe4f8435f86db00d200441bb820903ea00c4151809501ea01e474190ab1946002473d407980f20f0c04981bd029603ec49f8f8680d3037c03481a50a9e026403c83c302963e246678f871f0600b42008307095609040da841d27123b8a04cc0df1cfa328c740802d060e4c3c12c4069914616140348da121563aac13f406980f20f0c49a8093029601a46e64095839601e41e185fd0127052c7c6407982963caa039c045001e)) (q (ReplayFast.packedGroup 6 0x31405f81c3000e09c40bf80fb034902fe0ff8007037606e407e80bf030209c40c240fd82fe05d407e818883ff4df493c83a5034e3eac6ad9203043205ea017c037001243a485b86cb03a20014188802f29f6147a0f9c015039b03d407d8146806f00dc313861b1286005424e40bf81f6055a029c1fb001218a405f85f5244607fc02981f32185014e93691e500a502fe05f862924360a0205fc00903fe18a40fd81cd0cbe486c00380af057202fc13480c883ff197c16641f99f1e07d60a58e8883e700243148ebf03f64794098883c815f3e3c0ac8d5a806f197c0048037068a02bc545832703fd02be32f81f5001200dc1a286290cc6486c4d589e313ca0c9c15f85611f1e49047f940378402197c331800903f20c6c01b81f3015e0624a358a88815f0afc07e8b2716c2029c0ca80ae81fb183407e8b56806f197c331800903f21b24018817f141628cc51b8a350c6e0afc00a85bd006e510c29182670fe600bc37382fb26610806324865f0cc600c41528241040205fc5198a37146a158412d42018cc6197c10081f383e62a2a100c663040206240a7860d028d080632f892f0cbe198c01882a50482172431b8201150e2a2413880368403198c0fc865f063600c4152824104024e745b042018c521834a428b4f09c637845ac40af87f23c440578d5a83f307e4004865f03ff0b344978f8e83f700243b041f986560c9c50541cd839a10dc17c41f583ea07dc32f803083eb197c31483451d7e488c09882cd125e00248df800900a614148f2950c8063024c01841f396c628dc5b384db16b507b63db872904ee166c2ca83d907ba0814407945521b107ae12080fb14a507a6a7280eb22a503be34280ef0cfd077e54c80fb16a902ce059814c82a339140a88d9683b7019c0de40b9817206d20e8c19d070d073e27d84f5169d00760ad801c839b07bc84840518bba46043db853b0bfe51040bc845f04ce01420e5c003157900d601a840a812b1a2c766400d801a025201ac00d006903fe00680fe8393003416841c1801a0ff20dec00d089906ee00689a28373003423441b7801a47220dac00d0fed06c60068b94835f00344bf41ad801a2c420d4c00d2979069e00693fa834b0034a06419d801a26920ccc00d1019024e0068092832f00345c74193801a264a0c8c00d114d063e0068a628317003454b4189801a2a320c3c00d147d06160068a4a82ff003451c417d801a24a20bdc00d165505d60068b6c82e7003456d4171801a2d4a0b7c00d142905b60068a8082bf003455b4157801a2aca0aac00d1731054e0068a50829f00345b2414d801a2dc20a4c00d15e9051e0068b68828b00345a0413f801a293209ec00d169104de0068a04824b0034576411f801a2dfa08bc00d172104560068a22822700345394111801a27c2083c00d13d1041600689dc81f300345bb40f1801a2d72025c04b2a36063c17c83ed07de0a5401440ef8cea19ec8aa40ed917e4322073c009259d037e83392390a4d036e3d087a50efe1c5440b815f08be058429340d7a70649b429340c9801a26ac4da89b100223ac43ff905101a626dc32a85db01921aca069c009002a02f494290e8819313f44d540c5801204ac23940119332031400689b5002226dc4d5865504de168a062c9b100fa266205fc2b9129902f600680e68167003407d8ab680630a0401840b1a0f21ada055d2170085025e04b87b481370c9c19785ea80d318740344097a77a010a02ac28f06760b6a01fc7ad0a9100ee17e825e806f193402a400d801a00fc01b80970075017e74481411c5500fe006917f007e003401b90a9026a149a01fc00d00be00fc04d8b67059a0b1c054cfb11f4e100466c405f840600fe323800d27e6026c01b86ab093600ec01f805f00ca0ea41e583c703160a242938007105606e409a80c904fd02861668e2a81374acc321800d006e02da02ec06500ba11fa04cc2811212001a047c22900fb0a0411840558ac20aea006c055001a00249f9807d011b26dc07d89ea80fb035c3c0804301f62d7a02ac00d00121b745b3864700aa0c4c501831521262e3459083090c8205f403e8ab5059a4fa4146837508063dea03ec30904ee0804393873d24ae2ad202ac6dd16ce00340048af312ca4fcc12493e928d9003636e800d16ce023403e8055062a28f2046c07d00aa4fcc36e800d062a2702044c163058a0d9a03ec0550d4a0bec36e800d16ce176c047807d03b61ad41fb80890e4a471c58c407d811e01f49f986dd001a2d9c04d832300aa1a9417d85db13de26cc32b90b9094602f40e781d70afe1f6408d892b1316180c2f8895707c60232047d3f3001a1b7403e8b6704ee27bc4ac82d700aa1a9417d85db001226cc32b90b913ce075c2cd898b13b613e40d6407d80aa0bec8824055a126015203ac17d20d250ec10040558dba00349f980550dba00345b3832f00ea13aca7f88150f6e06dc2ed83f7101e01f4280808f124101f627586dd001a2d9c19794ff0bb609dc40c9077277a0c2433e8369152a24bc0a0810a80eb1b740068b6727e60cbc2ed8009032600dc01e94ff102a20643db907700aa09dc184807d101d01564f380fb136500f627e84f701e100369f9800d007a285c4d8403da7e600343da832f059d003602a8315001900ce07d8b4e801b026432586dd059a00340cb863b007a) (ReplayFast.packedGroup 6 0x44031802d00de3e3c12886af0036356a016c1f700c609dc00380bd002240fc8c68047024e032c357813302623a8467180bb107a00bc0b2802d019e0c0ca3793e726524e0c06a8f1900b23bcc552816b2525032e1848022808f02f481f918d008e1fbc8ef8f3101b21ef2023c0cb008e0c0c3de40c7a1b61ae2055c0ab0191031603782b7008102d60b980fb031d01be037809f118a026604c80150065027e037809f125e003c18d81a70c7e004405a8049021200ca01bc009006d01be062806f006503169f484ff09ee0d5c83988c480df4fa403781a6816f0bec0ed40b585720892053c527002a1bcc003889902960dbc1b086af004500862278020813f0c2c0d340998012086a048c30b234d00760ae801c807b1ac401e408d86164cc2039c009216d017632280b680971a5405a40338066034c008807280670c840258033024202640e6863f051e027c37c404b813200cc0e684f100921ffc094858f253d00ce0198b6701ea07340258b4f00ba162c56f405d80962d3c0e6803316ce03d418580c7100a1ffc3d7905100ba00445bd404b81b6031416b8273039a00cc5b3863701ea04ac033808b00960bec18d80a70ffe4144046809081b703d406d80fb00662d9c07a8ad701d22daa06dc03316ce03d40e68009001e21d41a3821b0306072a060c233009900ce069865f018200ca069c0f5039a250c15e8b6a818f07348de8b728183002428190f4814f172c0e6409f8b862d6204cc30b039902567f48fde811f06dc09e84fb029900a60bb8028811b53fc9108b6680fb03040fe40218526008203ccff102b2365a035c79509720b0c15340618256012a02ec63721ca12a490a403582624d22017c06b1371009e013802f006a13ac8e1848a806b00d4017405780c226f2017c02700ae0232013c02700ba077c18589df222a2044373802e80bb009c02e808c80c303ec064405d89ee00d63da832f061618f48de844b0ffe0d4c4f2402f81c227b2013c0270012015c185805d005e0a0401a800680bb002405e40278012009c01bc3df0a0a039c85b847500c2538c30d837c804f002418580270046002402e402780f200dc4ec8b670c6e27940138011137d01e6004807901a614da03cc5bd001e0c6c01b830b26621ffc03c89d3009200444dd4079801200dc063801101a6023a030c50523f101760088316806f00dc02bc0c5009a17d40628503001254b4029811b09ae03248e280570482273c2c581ea80af032418585c9000650e48a3880b266203ec02b4037801202f401b90e90131016e001804c809f0a6c0618bc3110101361a3800e808b0114545804f0236013456c8175060250e48a3880b00af013456c8175060203845b34053801211ca027c009009e11cc5a8404f82ea18fc0268ad9051e05d4180812106421be42e18b5a809b0044022cb6f02ea0af4545402f868a003a009c00908d5003e00480130982014c2fa93b7005e2d9c07a832701f6051c0078ad6805f002400980450981004e0178013009a00ce01980f4805f004c01781fb00124544009804f167a28ac564833700ae037407a40578ab2454caa8404f83f600248a88013009e0f6402b8229146a486411c405783f600248a88013014e015c52e8ad70f8e156403c915316cd015e19b81211ad610dc71a404f828a051c09f8117024a0f6420c905f0471004e0088009002a07ec06f92850d9e20f423e813102d204bc05e801306f5013600485030da21b4c31391cc804318c414a8207005100460108009005e00dc874804d00c60044140807d000e03ec478404d862200c61858022805f00bc010868b006e002487490b7018a03d4019894316c2247c51a8b270a5617940ca833d07b2029c02689e5000a09042e484e3214e00c40f081dd0c2e1224243830b057244ec1e8404d83b220e41234031818a00dc00490b712862c9c0e7802f16c203d4019802109c644c404a879e805f002401b90e922a201341708311009e00bc02089430061013e07a8009216e17b434a80e306861ec432280fb0061013600480f5006e473c87490b7009e1f8c01780570a1e05a40b3849b0f161d242a7402f80b60b340e2804d005d015e00480410d2e5432027c009239e42dc2f6942f0aae038c1e2878b0686126c24f938d0a1e49c43d5402f801217b485b869529ce19148a9840900b64c0c0e980eb1222059c030804f0342015a010c037001243a40e8802f006e002487490b700ba027c08d80c5000a0084057c0fb02d9008627d80af027e061c08a85dd09060f6423184d500421e844c48184815f250c18d8015015e02fe0d4818a815f029c27d800909060f6406d84d4805f00dc00490e9216e027c21b802f018a051c0b8817b002a02bc00281e8815f05fc0a38271014e0a040838bb30b821f4204fc037001243a404f91f103a1027e02e802f006e002417084bf0c461a0c33f930302ce04e202ec037001243a485b81cd002a037c23e8009006e42dc8749151039a005406f802f00ba027c90d8281033a0dc204fc6230d0619fcaa491f480bb00dc00486cf0b5a1b442d5859f216e144c098812f083e0bc40cd868301d619fa017c037001243a485b802f039a005406f82cd034e02ba017c037001243a485b81f3005e149c0e880050622431402e94fb013d00be0e68009006e07cc01786cd0a2642dc874923902d2))) (q (q (ReplayFast.packedGroup 6 0x9a004c0030bb60cbc0049073036e1ae440c9077102241bc40a87b70e52004408782dd0191004605a800306160cbc004801d09d6012a004c003065e06bc004805700a6003e31f803d089500260049105004e0442004c32f0bb601c2001c01700260c9c00f80030b7a18fc93b8141225d000e00b801f0022000c009819f006e002400780bd068e00b402481a8803f005c00880b50026016c010830b064e18fc758885d0572021c402880b0452009c39e907703ce516200bc0110382008c00f8eb1100e1edc014802b15d62b3ca6d822907d6156423187c3002e2bcc52e84bf0506236a015caeb004200a45678eb1101641dc40387b70e52460431f88cb0b7a00ac013809d00a215642b4855b0ada15ac5798a5d0c8a12fc3308685056e026c048836704f6058c827834b0ff900ae13b807f08be01d2014ceb1100e1ca48c0907303be00a4010925108ea009c575827700e900a61a68adc803f0c8401185bd0022070431f828f09861be43ac877b0fb6046c09081df0fa600a4018802103be0074839802b02c2144c287803b003e01741638b4680570d2c44440298a7a024a011c01103260524001869107e6008c3e981df28ca04843a787510dd2065c29485bb010a04dc92881c9027a00341ec93b107b613543e684e9091200a2011c0110006052419081c1023608543a7908d0eae008c32284bf032e16ec0428641026e494409e80510ab206c433080ef0d0a00ac15b81f1260e0d941338038804742343ab874d0e7a052419080030126055405e9399058e467404e815306ca05e40f387a68023008c008803f0116077c0028021061616f427186a1100e1ddc15588050e7a0c441a680590cca12fc7e78a8f080e0a3419392770c7e058c0b280f700d500fe011830b0022009c00d8093097e191401f863f1d62021c95c8807056e4604055855927d6013201fc0230616006c049864500220c6c1938eb1100e20143ff879b00c2077c01f811b151e0d3427881ed25e100fe0d9803f0085008e00880b28037006c011405f82da4ef40824053a77a063a026c0430ab62aaa00fc4eb07d6068c16f85590762099c053850f026204d400f4047a3e2486c08d831b01064bc201ac5110a160252001c00301650056275801d0369000e0268013013206a40108099018202040098003002a13ac02381610c21005604c80030042003c18d80c1010200543d291472451005601083d7002a1354240928504c201cc0244021806a00841c18a74806b0e0c0094021806600d4010863f065e0084185844b009f13ac00e403580420c2c197804f161a18f401a404f865e008418584f7009718fc2254035a6d229aa014c7a903c6079437140218706044a000c1af03de00a41788693006a0b340378001004214cc166800101261eaa014c1af0d2600d4166806f00020084176809303f1008617982f502764984929824500ee00842c94001835e0b34037803500020bcc04988611dde0a846eb4001812600d49368425059a01bc097895f035e048c0938167016e03347d88dd70202012c03281ab0002144c23a804f1f69000666c8fb101523e9c00080c31f2e1e241dd83ad1f6e3e7c96581c706ee00a2025ccd9084a059c096811929ae0ea40548fa70416001c236916500f900d600881ae805f057c0c581890216044a00fc89310561f2c423800704160394036896326e60434200845b0de900760198099005e0074839807b003e521c0498035011604ac0338151011e006c0134035803a00bc049907300f6007ca43804b01320d2a017c87d006a019c0de803500ce0074839807b003e521c1a5802e806b00d400e404b80f205740ad8d6a808f0024208401d803a41cc03d801f015a0344022c5250a4212fc049401d83aa119c09580470039010627e81888027011400880090026008c17e818e80270114020804b00660044004818f03160624090804909e2141400981311c8901160208033001216f4018804b008a0234405801520ee014c0b080130a460b34037805f01ae5432029c30b001e0c6c0628366809700cc00a804a808300cc00480110dee003c1a380bd005b0054004865f22a6010407581d30059012e00480530a0604c42914049802a012409084f50012012c722852302620bf4011404b8092048402580150012035c04f82cd2a1a356c28982830431012e004809f01410126057817a808b012402280fb152901260248011053a0112024c045001e0c6c031830b00921ffc07040038242000c0d6401d803a012c35e405980660c4400880ff00b2018e0ab80fb00890166031808b0c7601bc02c806f00c601a42b4808b01f101a62b885690c9618ec0fb84f7292e204c39e87450f5e19b4021828d068203ec41782c1096e03dc3cb91750e360ffc154405980b21bbc1a0818a80c700440aa80110116047c0cc815f0ca2018ca6387f3029a120c3f3819680c700442b4819680b3176c27b866e8097052c2af402d8bea263c00a86450ba600b402582cb02ce01a2027c1b5007a02e427181de808f00241a5402f85ce05740ac8d5e805b197c00a94e4803707dc13b8007207e018c8c6801b063600b40238133026200bc0fa883d06b2033c18193e726524e0c161804f0f7236ca016c01b05f601bc0fb8277017a0044197832702be293c405907702960db200dc1f704ee001c81f918d017a) (ReplayFast.packedGroup 4 0x1d1440a9181000203eca32919302e6063402c8005004216fc32284bf002212043058499070203c429c80250ab221440a740118cae1a3438480f080131ac400a4007865e4f5c02094fe80030004064801301f6041a000c0030bb60cbc3588013002a1ae440a87b7101e117c40c90770e52031c2ac8007000209dc004801705f619f43958369056e05849518521003241cc83e801100bd0066001816502c6176c19780c7037e1ae440a87b7101e0eec3588509084a1e240a08018802f000c3588013002a09dc2ed832f002e0adc184867c802f000c358800900ce00042ed832f0026005435c88150f6e203c22f80170a4214242128277000e031c2ac83bb103241dc394944d05e6046c08183090cfa1cac1b481bf02ca1e2400cc6b107e64ef401740178006176c19786b10026005435c881920ee09dc0b0830906d1001e00082770026000c19785db012603b440a88190f6e41dc407801708be149a000c2770026000c19785db0d6212fc04981d1000e006c81f82fb002a1ae4894881920ee005c00081a72a19005e0b081a706d5004e009800306160cbc839800e8027000c35880130a12009c13b85bd0006004c01e832f0616112c304801908be02c40b080448027000c197804f0616112c31e8096802351a401040098006176c00880090b5e)) (q (ReplayFast.packedGroup 3 0x1400581bd0006001c40c9077102241bc40a87b70efe0cbc2df800920e600340c8818902da063c04482df034643e402a8279072a078c08e80a4801b03ec16e8172801700140458000800b000c003881120de02fc002800b01f651940c7400ba8ca05ca002c0030d62004400388130e8a02fc00688150f6e1dfc00085db000a0084009818902fa05ec8c983a101460b7c1f581a304f20ec400580f30dc9004e1eb80071026176c34686550906011c14589d501f6010a008c003000e204483788130002176c3468009017e00440c494650caa120c0c7800500420f5c023828b13aa010a008c0bf0006001c408906f1026) (ReplayFast.packedGroup 2 0x33000a013c001832f06be0002002c00300020c2c197800e8003000c002800b0d620d2c0de8009004200042e99141278a0f1c00683e3000e206483b881120de205439a832f031e050c02a82d902de046c0eb898b09ba112401a81888013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28721 : (runProg 6 (evenMask 217) (s28721,get4 s28721 0) p28721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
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
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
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
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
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
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h11 h15 h26 h32 h64 h74 h78 h91 h96 h106 h107 h112 h114 h120
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u75 := (R u11 Z493 11)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u3 := (R u11 (R u4 (R u1 Z90 1) 4) 11)
  have good : Claims4 f s28721 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R Z7807 u64 64),(R u1 Z4 1)⟩,⟨Z1097,Z5190,Z1097,Z1097⟩,⟨Z1939,Z6342,Z1939,Z1939⟩,⟨(R Z2881 u64 64),Z7296,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),Z4250,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5462 u91 91),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2083,Z6716,Z2083,Z2083⟩,⟨Z3100,Z7439,Z3100,Z3100⟩⟩,⟨⟨(R u11 (R u4 Z548 4) 11),(R Z4538 u120 120),(R u11 (R u4 Z548 4) 11),(R u11 (R u4 Z548 4) 11)⟩,⟨(R u32 Z1504 32),(R (R Z5674 u107 107) u114 114),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 Z2429 112),(R Z6895 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3380,(R (R Z7563 u64 64) u110 110),Z3380,Z3380⟩⟩,⟨⟨Z891,(R Z4714 u120 120),Z891,Z891⟩,⟨Z1712,(R (R Z5853 u114 114) u120 120),Z1712,Z1712⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z7023 u110 110),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3686,(R Z7696 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4124,Z7834,(R u65 Z30 65)⟩,⟨Z1120,(R Z5254 u120 120),Z1120,Z1120⟩,⟨(R Z1975 u110 110),Z6426,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2933 121),Z7343,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z281,(R (R Z4356 u91 91) u120 120),Z281,Z281⟩,⟨(R u26 Z1305 26),(R (R Z5497 u91 91) u114 114),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z6781,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R Z3182 u64 64),(R Z7460 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4606 u107 107) u120 120),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5706,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6938,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3505,Z7620,Z3505,Z3505⟩⟩,⟨⟨(R Z964 u91 91),Z5065,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1814,Z5978,Z1814,Z1814⟩,⟨(R u117 Z2738 117),(R Z7071 u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3738,(R Z7719 u110 110),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4173 u120 120),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1151,(R Z5298 u114 114),Z1151,Z1151⟩,⟨Z2009,Z6494,Z2009,Z2009⟩,⟨(R u57 (R u26 Z2955 26) 57),(R Z7392 u110 110),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4406 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1404,Z5530,Z1404,Z1404⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6821,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3244,(R Z7482 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u15 (R u11 Z706 11) 15),Z4640,(R u15 (R u11 Z706 11) 15),(R u15 (R u11 Z706 11) 15)⟩,⟨(R u15 Z1572 15),(R Z5748 u120 120),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2613,(R Z6970 u64 64),Z2613,Z2613⟩,⟨Z3570,Z7652,Z3570,Z3570⟩⟩,⟨⟨(R u68 Z999 68),Z5112,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),(R Z6106 u74 74),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2757 53),(R Z7109 u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3786,Z7745,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4209,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1179,(R Z5428 u91 91),Z1179,Z1179⟩,⟨Z2031,(R Z6568 u64 64),Z2031,Z2031⟩,⟨(R u121 Z3027 121),Z7423,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z387,(R Z4498 u120 120),Z387,Z387⟩,⟨Z1474,Z5563,Z1474,Z1474⟩,⟨Z2347,Z6851,Z2347,Z2347⟩,⟨Z3317,Z7512,Z3317,Z3317⟩⟩,⟨⟨Z758,(R Z4688 u114 114),Z758,Z758⟩,⟨(R u32 Z1620 32),(R (R Z5807 u107 107) u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2671,Z6999,Z2671,Z2671⟩,⟨Z3620,Z7675,Z3620,Z3620⟩⟩,⟨⟨(R u53 Z1039 53),(R (R Z5159 u107 107) u114 114),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1903 117),Z6238,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R (R Z7144 u64 64) u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3830,Z7784,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R Z7817 u64 64),(R u1 Z14 1)⟩,⟨Z1102,(R Z5211 u91 91),Z1102,Z1102⟩,⟨Z1947,Z6358,Z1947,Z1947⟩,⟨(R u57 Z2914 57),Z7300,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z228,(R Z4326 u91 91),Z228,Z228⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5477 u91 91) u107 107) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u57 Z2102 57),Z6728,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3104,(R Z7443 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u4 Z557 4),Z4545,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z5678 u107 107),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R (R Z2453 u79 79) u107 107),Z6917,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3415,(R Z7577 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4721,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u106 Z1743 106),(R (R Z5859 u114 114) u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2721 53),Z7028,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3696,(R Z7701 u110 110),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4136,(R Z7838 u110 110),(R u65 Z34 65)⟩,⟨Z1124,Z5263,Z1124,Z1124⟩,⟨Z1982,Z6450,Z1982,Z1982⟩,⟨(R u121 Z2938 121),Z7351,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z304 u3 3),(R Z4362 u91 91),(R Z304 u3 3),(R Z304 u3 3)⟩,⟨(R u26 Z1312 26),(R Z5501 u91 91),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u11 Z2196 11),(R Z6789 u110 110),(R u11 Z2196 11),(R u11 Z2196 11)⟩,⟨Z3206,Z7468,Z3206,Z3206⟩⟩,⟨⟨(R u78 Z634 78),(R Z4613 u107 107),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1560 32),(R Z5722 u107 107),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6942 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3531,(R Z7632 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R Z969 u91 91),(R Z5090 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1818,Z6006,Z1818,Z1818⟩,⟨(R u117 Z2742 117),(R Z7076 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3745,Z7724,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u4 (R Z158 u3 3) 4),Z4178,(R u4 (R Z158 u3 3) 4),(R u4 (R Z158 u3 3) 4)⟩,⟨Z1157,Z5304,Z1157,Z1157⟩,⟨Z2014,(R Z6530 u64 64),Z2014,Z2014⟩,⟨Z2999,Z7399,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z353 4),Z4416,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1413 32),(R Z5538 u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2295,Z6827,Z2295,Z2295⟩,⟨Z3256,Z7486,Z3256,Z3256⟩⟩,⟨⟨(R u15 (R u11 Z710 11) 15),Z4646,(R u15 (R u11 Z710 11) 15),(R u15 (R u11 Z710 11) 15)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5752,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2639,Z6979,Z2639,Z2639⟩,⟨Z3589,Z7657,Z3589,Z3589⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5129 u107 107),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),(R Z6122 u74 74),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2761 53),(R Z7116 u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3792,(R Z7753 u64 64),Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z175,Z4222,Z175,Z175⟩,⟨(R u32 Z1184 32),(R (R Z5445 u91 91) u107 107),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2046,Z6642,Z2046,Z2046⟩,⟨(R Z3073 u64 64),Z7427,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4508,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1481,(R Z5575 u114 114),Z1481,Z1481⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6866,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3337,(R Z7518 u110 110),Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4693 u120 120),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5812 u107 107) u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2677,Z7006,Z2677,Z2677⟩,⟨Z3637,(R Z7681 u64 64),Z3637,Z3637⟩⟩,⟨⟨(R u117 Z1058 117),(R Z5163 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1911 117),Z6294,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2821 53),(R Z7155 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3837,(R Z7790 u64 64),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R Z7822 u64 64),(R u65 Z21 65)⟩,⟨Z1108,(R (R Z5218 u91 91) u120 120),Z1108,Z1108⟩,⟨Z1957,Z6378,Z1957,Z1957⟩,⟨(R u57 Z2921 57),Z7304,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4337 u91 91),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1248 57),(R (R Z5482 u91 91) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z6736 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7450,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4550,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u78 Z1534 78),Z5685,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u112 Z2488 112),Z6925,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3422,(R Z7587 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z926,Z4728,Z926,Z926⟩,⟨Z1770,(R Z5864 u120 120),Z1770,Z1770⟩,⟨(R u53 Z2725 53),(R Z7032 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3725,Z7706,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4146,(R Z7842 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1128,(R Z5277 u107 107),Z1128,Z1128⟩,⟨Z1998,Z6470,Z1998,Z1998⟩,⟨(R u121 Z2944 121),Z7365,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z332 u79 79),Z4378,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u11 Z1353 11),(R (R Z5505 u91 91) u120 120),(R u11 Z1353 11),(R u11 Z1353 11)⟩,⟨Z2210,Z6794,Z2210,Z2210⟩,⟨Z3211,(R Z7473 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z681 78),(R Z4618 u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1564,Z5730,Z1564,Z1564⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6947,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3538,Z7638,Z3538,Z3538⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5098 u91 91) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),Z6046,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),(R Z7080 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3763,(R (R Z7729 u64 64) u110 110),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4185,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1163,Z5312,Z1163,Z1163⟩,⟨Z2022,Z6542,Z2022,Z2022⟩,⟨(R u57 Z3003 57),Z7403,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4470,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5551 u107 107),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2318,Z6831,Z2318,Z2318⟩,⟨Z3260,Z7499,Z3260,Z3260⟩⟩,⟨⟨(R u15 (R u11 Z716 11) 15),(R (R Z4677 u114 114) u120 120),(R u15 (R u11 Z716 11) 15),(R u15 (R u11 Z716 11) 15)⟩,⟨(R u32 Z1607 32),(R Z5793 u107 107),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2661,Z6985,Z2661,Z2661⟩,⟨Z3595,(R Z7663 u110 110),Z3595,Z3595⟩⟩,⟨⟨(R u68 Z1015 68),Z5136,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),(R Z6134 u74 74),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2788 117),(R Z7122 u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3803,Z7760,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4234,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u32 Z1191 32),(R Z5451 u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2055 u48 48),Z6662,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3083,Z7431,Z3083,Z3083⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4518 u107 107),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1495,Z5584,Z1495,Z1495⟩,⟨(R u15 Z2414 15),(R (R Z6880 u64 64) u110 110),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3352,(R Z7530 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z845 65),Z4698,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5816 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2683,Z7013,Z2683,Z2683⟩,⟨Z3651,Z7685,Z3651,Z3651⟩⟩,⟨⟨(R u117 Z1065 117),Z5170,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1919,Z6309,Z1919,Z1919⟩,⟨(R u117 Z2845 117),(R (R Z7162 u64 64) u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3858,(R Z7795 u64 64),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R Z7827 u110 110),(R u65 Z25 65)⟩,⟨Z1116,(R Z5226 u107 107),Z1116,Z1116⟩,⟨Z1969,Z6402,Z1969,Z1969⟩,⟨(R u57 Z2929 57),Z7334,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4346 u91 91) u114 114),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u26 Z1290 26),(R Z5487 u91 91),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6745 u74 74),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7455,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4598 u107 107) u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5695 u114 114),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u112 Z2498 112),Z6934,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3493,(R Z7604 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R Z940 u3 3),(R Z5058 u91 91),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1787 u3 3),Z5872,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u53 Z2732 53),(R Z7036 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3732,Z7712,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4158,(R (R Z7850 u64 64) u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1134,(R Z5283 u107 107),Z1134,Z1134⟩,⟨Z2003,(R Z6490 u64 64),Z2003,Z2003⟩,⟨(R u57 Z2948 57),Z7380,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4388 u107 107),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z5523 u107 107),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R Z2266 u42 42),(R Z6805 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3235 u64 64),Z7477,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R Z4633 u120 120),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1568,(R Z5741 u114 114),Z1568,Z1568⟩,⟨Z2581,(R Z6958 u64 64),Z2581,Z2581⟩,⟨Z3563,Z7646,Z3563,Z3563⟩⟩,⟨⟨(R u4 Z986 4),Z5103,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),Z6075,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,(R Z7089 u74 74),Z2753,Z2753⟩,⟨Z3780,Z7735,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4196 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1175,(R Z5423 u91 91),Z1175,Z1175⟩,⟨Z2027,(R Z6553 u110 110),Z2027,Z2027⟩,⟨(R u57 Z3013 57),Z7411,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4482,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1469,(R Z5556 u107 107),Z1469,Z1469⟩,⟨(R Z2342 u110 110),(R Z6838 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u112 Z3293 112),Z7504,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u15 (R u11 Z722 11) 15),(R Z4682 u114 114),(R u15 (R u11 Z722 11) 15),(R u15 (R u11 Z722 11) 15)⟩,⟨(R u32 Z1612 32),(R (R (R Z5803 u107 107) u114 114) u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2666,Z6990,Z2666,Z2666⟩,⟨Z3615,Z7670,Z3615,Z3615⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5144 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1885 53),(R Z6158 u74 74),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2807 53),(R Z7129 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3826,(R Z7767 u64 64),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4242,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1200 32),(R Z5456 u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u112 Z2065 112),(R Z6709 u64 64),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3096,Z7435,Z3096,Z3096⟩⟩,⟨⟨(R u15 (R u11 Z506 11) 15),(R Z4529 u114 114),(R u15 (R u11 Z506 11) 15),(R u15 (R u11 Z506 11) 15)⟩,⟨Z1499,Z5655,Z1499,Z1499⟩,⟨Z2418,(R Z6886 u74 74),Z2418,Z2418⟩,⟨Z3359,Z7546,Z3359,Z3359⟩⟩,⟨⟨Z864,Z4704,Z864,Z864⟩,⟨(R u65 Z1692 65),(R Z5833 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2700,(R Z7018 u110 110),Z2700,Z2700⟩,⟨Z3677,Z7691,Z3677,Z3677⟩⟩,⟨⟨Z1087,(R Z5183 u120 120),Z1087,Z1087⟩,⟨Z1929,Z6326,Z1929,Z1929⟩,⟨Z2869,(R Z7170 u74 74),Z2869,Z2869⟩,⟨Z3862,Z7801,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,Z7810,(R u1 Z6 1)⟩,⟨Z1098,Z5191,Z1098,Z1098⟩,⟨Z1942,(R Z6346 u64 64),Z1942,Z1942⟩,⟨(R Z2883 u64 64),Z7297,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z214 65),Z4252,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1231 u120 120),(R (R Z5473 u91 91) u107 107),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u57 Z2095 57),Z6719,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3101,(R Z7440 u110 110),Z3101,Z3101⟩⟩,⟨⟨(R u11 (R u4 Z551 4) 11),(R Z4540 u120 120),(R u11 (R u4 Z551 4) 11),(R u11 (R u4 Z551 4) 11)⟩,⟨(R u26 Z1505 26),(R Z5675 u107 107),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u112 Z2430 112),(R Z6898 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3384,(R Z7565 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R Z911 u90 90),(R Z4716 u120 120),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1734 u42 42),(R Z5854 u114 114),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2716 u114 114),Z7024,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3690,Z7698,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4129 u91 91),Z7835,(R u65 Z31 65)⟩,⟨Z1121,Z5256,Z1121,Z1121⟩,⟨(R Z1976 u110 110),Z6430,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2934 121),Z7344,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4358 u91 91),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u26 Z1308 26),(R (R Z5498 u91 91) u114 114),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),Z6782,(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨Z3183,Z7462,Z3183,Z3183⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4608 u107 107) u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1557 32),(R Z5717 u107 107),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6939,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3506,(R Z7622 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z966,Z5070,Z966,Z966⟩,⟨(R Z1815 u107 107),Z5982,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2739 117),(R Z7072 u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3739,Z7720,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4174 u120 120),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1153,(R (R Z5299 u114 114) u120 120),Z1153,Z1153⟩,⟨Z2010,Z6495,Z2010,Z2010⟩,⟨(R u121 Z2973 121),Z7395,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4408 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z5533 u107 107),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u106 Z2282 106),Z6823,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3245,(R Z7483 u110 110),Z3245,Z3245⟩⟩,⟨⟨(R u15 Z707 15),Z4641,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u15 Z1573 15),(R Z5749 u120 120),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2623,Z6971,Z2623,Z2623⟩,⟨Z3574,Z7653,Z3574,Z3574⟩⟩,⟨⟨(R u68 Z1002 68),Z5113,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),(R Z6110 u74 74),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2758 53),(R Z7110 u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3787,(R Z7747 u64 64),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4210,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1180,(R Z5429 u91 91),Z1180,Z1180⟩,⟨Z2033,Z6578,Z2033,Z2033⟩,⟨(R u121 Z3036 121),Z7424,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u11 (R u1 Z389 1) 11),(R Z4500 u120 120),(R u11 (R u1 Z389 1) 11),(R u11 (R u1 Z389 1) 11)⟩,⟨Z1475,Z5564,Z1475,Z1475⟩,⟨Z2356,(R Z6855 u64 64),Z2356,Z2356⟩,⟨Z3321,Z7513,Z3321,Z3321⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4689 u114 114),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1623 32),(R Z5808 u107 107),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2672,(R Z7000 u64 64),Z2672,Z2672⟩,⟨Z3629,Z7676,Z3629,Z3629⟩⟩,⟨⟨(R u53 Z1041 53),(R Z5160 u107 107),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1905 117),Z6253,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2818 53),(R Z7146 u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3831,(R Z7786 u64 64),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R Z7819 u110 110),(R u1 Z17 1)⟩,⟨Z1104,(R (R Z5213 u91 91) u107 107),Z1104,Z1104⟩,⟨Z1949,Z6361,Z1949,Z1949⟩,⟨(R u57 Z2917 57),Z7301,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4328 u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1235,(R (R Z5478 u91 91) u107 107),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6729,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7444,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4546,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z5679 u107 107),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u112 Z2485 112),Z6920,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3417,Z7578,Z3417,Z3417⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),Z4722,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R u106 Z1749 106),(R Z5860 u114 114),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2722 53),Z7029,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3718,Z7702,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z35,Z4141,(R (R Z7839 u64 64) u110 110),Z35⟩,⟨Z1125,(R Z5264 u120 120),Z1125,Z1125⟩,⟨Z1984,Z6453,Z1984,Z1984⟩,⟨(R u121 Z2940 121),(R Z7352 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4364 u91 91),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u26 Z1313 26),(R Z5502 u91 91),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u11 Z2198 11),Z6790,(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨(R Z3207 u110 110),Z7469,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4614 u107 107),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5723 u107 107),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6943,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3533,Z7634,Z3533,Z3533⟩⟩,⟨⟨Z970,(R (R Z5093 u91 91) u107 107),Z970,Z970⟩,⟨(R u4 Z1822 4),(R Z6030 u74 74),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),(R Z7077 u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3746,(R Z7726 u64 64),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4180,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1158,Z5305,Z1158,Z1158⟩,⟨Z2016,Z6533,Z2016,Z2016⟩,⟨(R u57 Z3000 57),Z7400,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4417,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),Z5539,(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z2296,(R Z6828 u64 64),Z2296,Z2296⟩,⟨Z3257,(R Z7487 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R u15 (R u11 Z711 11) 15),Z4648,(R u15 (R u11 Z711 11) 15),(R u15 (R u11 Z711 11) 15)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z5790 u107 107) u114 114),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2645,Z6980,Z2645,Z2645⟩,⟨Z3591,Z7658,Z3591,Z3591⟩⟩,⟨⟨(R u68 Z1010 68),Z5130,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),(R Z6126 u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2762 53),(R (R Z7117 u64 64) u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3795,Z7756,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4224,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1186,(R Z5446 u91 91),Z1186,Z1186⟩,⟨(R Z2051 u48 48),Z6646,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R Z3074 u64 64),Z7428,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4509,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1484,(R Z5576 u114 114),Z1484,Z1484⟩,⟨Z2401,(R Z6868 u64 64),Z2401,Z2401⟩,⟨Z3339,Z7519,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z814 1),(R Z4694 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5813 u107 107) u120 120),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2678,(R Z7008 u64 64),Z2678,Z2678⟩,⟨Z3641,(R Z7682 u110 110),Z3641,Z3641⟩⟩,⟨⟨(R u117 Z1059 117),(R Z5164 u107 107),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1913 117),Z6298,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2822 53),(R (R Z7157 u64 64) u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3840,(R Z7791 u110 110),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,Z7824,(R u65 Z22 65)⟩,⟨Z1110,(R Z5219 u91 91),Z1110,Z1110⟩,⟨Z1962,(R Z6386 u110 110),Z1962,Z1962⟩,⟨(R u57 Z2922 57),(R Z7306 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4338 u91 91),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 Z1279 121),(R (R Z5484 u91 91) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R Z6737 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7451,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4552,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1535,Z5686,Z1535,Z1535⟩,⟨(R u112 Z2489 112),Z6929,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3427,(R Z7596 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z932,Z4729,Z932,Z932⟩,⟨Z1771,Z5866,Z1771,Z1771⟩,⟨(R u53 Z2726 53),(R (R Z7033 u64 64) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3726,Z7709,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4148,(R Z7843 u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1129,(R Z5280 u107 107),Z1129,Z1129⟩,⟨Z2000,Z6471,Z2000,Z2000⟩,⟨(R u121 Z2945 121),Z7367,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z333 u79 79),Z4380,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u11 Z1358 11),(R Z5506 u91 91),(R u11 Z1358 11),(R u11 Z1358 11)⟩,⟨Z2242,Z6795,Z2242,Z2242⟩,⟨(R Z3232 u64 64),Z7474,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4620 u107 107),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u15 Z1565 15),Z5731,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6948,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3539,Z7640,Z3539,Z3539⟩⟩,⟨⟨(R u4 Z980 4),(R Z5099 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),Z6053,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),(R (R Z7081 u64 64) u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3775,Z7730,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4186,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1165,(R Z5419 u91 91),Z1165,Z1165⟩,⟨Z2024,Z6545,Z2024,Z2024⟩,⟨(R u57 Z3010 57),Z7405,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4472,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5553 u107 107) u114 114),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2319,Z6833,Z2319,Z2319⟩,⟨Z3261,Z7501,Z3261,Z3261⟩⟩,⟨⟨(R u15 (R u11 Z717 11) 15),(R (R Z4678 u114 114) u120 120),(R u15 (R u11 Z717 11) 15),(R u15 (R u11 Z717 11) 15)⟩,⟨(R u32 Z1608 32),(R Z5794 u107 107),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2662,Z6986,Z2662,Z2662⟩,⟨Z3596,Z7664,Z3596,Z3596⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5139 u107 107),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,(R Z6142 u74 74),Z1871,Z1871⟩,⟨(R u117 Z2789 117),(R Z7125 u74 74),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3806,(R Z7762 u64 64),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4236,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1193 32),(R Z5452 u91 91),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2056 u48 48),Z6666,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3089,Z7432,Z3089,Z3089⟩⟩,⟨⟨(R u15 (R u11 Z499 11) 15),(R Z4520 u107 107),(R u15 (R u11 Z499 11) 15),(R u15 (R u11 Z499 11) 15)⟩,⟨Z1496,Z5585,Z1496,Z1496⟩,⟨Z2415,(R Z6882 u64 64),Z2415,Z2415⟩,⟨Z3353,(R Z7538 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z849 65),Z4700,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1668 1),(R (R Z5824 u114 114) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2684,Z7014,Z2684,Z2684⟩,⟨Z3671,(R Z7686 u64 64),Z3671,Z3671⟩⟩,⟨⟨(R u117 Z1067 117),Z5171,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,Z6310,Z1924,Z1924⟩,⟨(R u117 Z2846 117),(R Z7164 u74 74),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3859,(R Z7796 u64 64),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3914 u91 91),Z7830,(R u65 Z26 65)⟩,⟨Z1117,Z5233,Z1117,Z1117⟩,⟨(R Z1971 u110 110),Z6406,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2930 121),Z7335,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4352 u91 91),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u26 Z1299 26),(R (R Z5494 u91 91) u114 114),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R Z6747 u64 64) u74 74),(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨Z3158,Z7456,Z3158,Z3158⟩⟩,⟨⟨Z599,(R (R Z4600 u107 107) u114 114),Z599,Z599⟩,⟨Z1553,(R Z5697 u114 114),Z1553,Z1553⟩,⟨(R u112 Z2499 112),Z6935,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3495,Z7606,Z3495,Z3495⟩⟩,⟨⟨(R Z942 u3 3),Z5061,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R Z1789 u3 3),(R Z5958 u74 74),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u53 Z2735 53),(R Z7053 u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3733,Z7713,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4165 u114 114),(R (R Z7851 u64 64) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1135,(R Z5288 u120 120),Z1135,Z1135⟩,⟨Z2004,(R Z6491 u64 64),Z2004,Z2004⟩,⟨(R u57 (R u26 Z2950 26) 57),(R Z7382 u64 64),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4390,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u26 Z1398 26),(R Z5526 u114 114),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6812,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3237,(R Z7478 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4634 u120 120),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u15 Z1569 15),(R Z5742 u114 114),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2582,Z6962,Z2582,Z2582⟩,⟨Z3564,Z7649,Z3564,Z3564⟩⟩,⟨⟨(R u4 Z987 4),Z5104,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),Z6077,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2754 53),(R Z7093 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3782,Z7738,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4200,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1176,(R (R Z5425 u91 91) u114 114),Z1176,Z1176⟩,⟨Z2028,(R Z6554 u110 110),Z2028,Z2028⟩,⟨(R u57 Z3014 57),Z7412,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4489 u114 114),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1470,(R Z5557 u107 107),Z1470,Z1470⟩,⟨(R Z2344 u110 110),Z6839,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u112 Z3296 112),Z7506,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u15 (R u11 Z723 11) 15),(R Z4684 u114 114),(R u15 (R u11 Z723 11) 15),(R u15 (R u11 Z723 11) 15)⟩,⟨(R u32 Z1614 32),(R (R Z5804 u107 107) u114 114),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2667,(R Z6991 u64 64),Z2667,Z2667⟩,⟨Z3616,Z7671,Z3616,Z3616⟩⟩,⟨⟨(R u53 Z1032 53),Z5145,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1888 53),(R Z6162 u74 74),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2808 53),(R Z7135 u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3827,(R Z7768 u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4245,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1202 32),(R (R Z5458 u91 91) u114 114),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 Z2067 112),(R Z6710 u64 64),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3097,Z7436,Z3097,Z3097⟩⟩,⟨⟨(R u15 (R u11 Z512 11) 15),(R Z4530 u114 114),(R u15 (R u11 Z512 11) 15),(R u15 (R u11 Z512 11) 15)⟩,⟨Z1500,Z5660,Z1500,Z1500⟩,⟨(R u15 Z2419 15),(R Z6889 u74 74),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3373,Z7554,Z3373,Z3373⟩⟩,⟨⟨(R u26 Z873 26),Z4705,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u65 Z1698 65),(R Z5834 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2701,Z7019,Z2701,Z2701⟩,⟨Z3682,(R Z7693 u110 110),Z3682,Z3682⟩⟩,⟨⟨Z1088,Z5184,Z1088,Z1088⟩,⟨Z1931,Z6330,Z1931,Z1931⟩,⟨Z2875,(R (R Z7171 u64 64) u74 74),Z2875,Z2875⟩,⟨Z3866,Z7803,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R (R Z7814 u64 64) u110 110),(R u1 Z7 1)⟩,⟨Z1100,Z5192,Z1100,Z1100⟩,⟨Z1943,Z6350,Z1943,Z1943⟩,⟨(R Z2884 u64 64),Z7298,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4316 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5475 u91 91) u107 107) u114 114),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u57 Z2099 57),Z6724,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3102,Z7441,Z3102,Z3102⟩⟩,⟨⟨(R u11 (R u4 Z554 4) 11),Z4542,(R u11 (R u4 Z554 4) 11),(R u11 (R u4 Z554 4) 11)⟩,⟨(R u26 Z1507 26),(R (R Z5676 u107 107) u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u112 Z2435 112),(R Z6899 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3412,Z7567,Z3412,Z3412⟩⟩,⟨⟨(R Z913 u114 114),(R Z4718 u120 120),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1736 u42 42),(R Z5855 u114 114),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2717 u120 120),Z7025,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3691,Z7699,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4130 u91 91),(R Z7836 u64 64),(R u65 Z32 65)⟩,⟨Z1122,(R Z5259 u107 107),Z1122,Z1122⟩,⟨Z1977,Z6442,Z1977,Z1977⟩,⟨(R u121 Z2936 121),(R Z7349 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z296 15),(R Z4360 u91 91),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u26 Z1310 26),(R (R Z5499 u91 91) u120 120),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u11 Z2193 11),Z6785,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3199,(R Z7464 u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z632 78),(R Z4610 u107 107),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1558 32),(R Z5720 u107 107),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6940,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3527,(R Z7626 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R Z967 u91 91),Z5071,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1816 u107 107),Z5989,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2740 117),(R Z7073 u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3741,Z7721,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4176 u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1154,(R Z5300 u114 114),Z1154,Z1154⟩,⟨Z2012,Z6510,Z2012,Z2012⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7396 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4410,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 (R u26 Z1406 26) 32),Z5534,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u112 Z2285 112),(R Z6825 u110 110),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3246,(R Z7484 u110 110),Z3246,Z3246⟩⟩,⟨⟨(R u15 Z708 15),Z4642,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1594,Z5750,Z1594,Z1594⟩,⟨Z2634,Z6973,Z2634,Z2634⟩,⟨Z3575,Z7654,Z3575,Z3575⟩⟩,⟨⟨(R u68 Z1004 68),Z5114,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),(R Z6114 u74 74),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2759 53),(R Z7112 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3789,Z7749,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4212,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1181,(R Z5430 u91 91),Z1181,Z1181⟩,⟨Z2034,Z6630,Z2034,Z2034⟩,⟨Z3052,Z7425,Z3052,Z3052⟩⟩,⟨⟨(R u1 Z392 1),Z4502,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1476,(R (R Z5573 u114 114) u120 120),Z1476,Z1476⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z6862 u64 64),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3323,Z7514,Z3323,Z3323⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4690 u114 114),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5809 u107 107),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2673,Z7002,Z2673,Z2673⟩,⟨Z3633,(R Z7677 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u53 Z1043 53),(R (R Z5161 u107 107) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1907 117),Z6254,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2819 53),(R (R Z7151 u64 64) u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3833,Z7788,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3880,Z7820,(R (R u1 Z18 1) u3 3)⟩,⟨Z1105,(R (R Z5216 u91 91) u114 114),Z1105,Z1105⟩,⟨Z1951,Z6362,Z1951,Z1951⟩,⟨(R u57 Z2918 57),Z7302,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4334 u91 91) u107 107),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5479 u91 91) u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6730 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7445,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4548,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1515 32),(R Z5681 u114 114),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 Z2486 112),Z6923,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3418,Z7579,Z3418,Z3418⟩⟩,⟨⟨Z917,Z4724,Z917,Z917⟩,⟨(R Z1761 u114 114),(R Z5861 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2723 53),(R Z7030 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3719,Z7703,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4144,Z7840,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1126,Z5265,Z1126,Z1126⟩,⟨Z1986,Z6466,Z1986,Z1986⟩,⟨(R u121 Z2942 121),Z7360,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4366 u91 91),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u11 Z1347 11),(R (R Z5503 u91 91) u120 120),(R u11 Z1347 11),(R u11 Z1347 11)⟩,⟨(R u11 Z2202 11),Z6791,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨(R Z3208 u110 110),Z7471,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4616 u107 107),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1562 32),(R Z5724 u107 107),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6944,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3534,Z7635,Z3534,Z3534⟩⟩,⟨⟨(R u4 Z973 4),(R Z5094 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),Z6038,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),(R (R Z7078 u74 74) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3749,(R Z7727 u110 110),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4182,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1160,(R Z5308 u120 120),Z1160,Z1160⟩,⟨Z2018,Z6537,Z2018,Z2018⟩,⟨(R u57 Z3001 57),Z7401,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4418,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),Z5540,(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨Z2299,Z6829,Z2299,Z2299⟩,⟨Z3258,(R Z7488 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u15 (R u11 Z712 11) 15),(R Z4673 u114 114),(R u15 (R u11 Z712 11) 15),(R u15 (R u11 Z712 11) 15)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5791 u107 107),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2649,(R Z6981 u64 64),Z2649,Z2649⟩,⟨Z3593,(R Z7659 u64 64),Z3593,Z3593⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5134 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),(R Z6129 u74 74),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2763 53),(R Z7119 u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3799,(R Z7758 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4230 u114 114),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1187 32),(R (R Z5448 u91 91) u114 114),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2052 u48 48),Z6647,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z3075 u64 64),Z7429,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4510,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,(R Z5582 u120 120),Z1485,Z1485⟩,⟨Z2412,Z6871,Z2412,Z2412⟩,⟨Z3341,Z7520,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z823 1),(R Z4696 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5814 u107 107),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2679,Z7009,Z2679,Z2679⟩,⟨Z3642,(R Z7683 u110 110),Z3642,Z3642⟩⟩,⟨⟨(R u117 Z1062 117),(R Z5168 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1914 117),Z6302,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2843 117),(R Z7158 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3841,(R (R Z7793 u64 64) u110 110),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,Z7825,(R u65 Z23 65)⟩,⟨Z1113,(R Z5220 u91 91),Z1113,Z1113⟩,⟨Z1963,Z6394,Z1963,Z1963⟩,⟨(R u57 Z2927 57),(R Z7331 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4340 u91 91),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1280 121),(R Z5485 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2164 106),(R Z6739 u74 74),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7452 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4590 u107 107),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u78 Z1536 78),(R Z5693 u114 114),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 Z2490 112),(R Z6931 u64 64),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3467,Z7598,Z3467,Z3467⟩⟩,⟨⟨Z935,Z4730,Z935,Z935⟩,⟨Z1776,Z5868,Z1776,Z1776⟩,⟨(R u53 Z2728 53),Z7034,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3729,Z7710,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4154 u107 107),(R Z7847 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1130,(R (R Z5281 u107 107) u120 120),Z1130,Z1130⟩,⟨Z2001,Z6486,Z2001,Z2001⟩,⟨Z2946,(R Z7369 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z334,(R Z4385 u107 107),Z334,Z334⟩,⟨Z1363,(R Z5507 u91 91),Z1363,Z1363⟩,⟨Z2252,Z6798,Z2252,Z2252⟩,⟨(R Z3233 u64 64),(R Z7475 u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4626 u114 114),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1566,(R (R Z5739 u114 114) u120 120),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6953,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3540,Z7641,Z3540,Z3540⟩⟩,⟨⟨(R u4 Z982 4),(R Z5100 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),Z6061,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),(R Z7084 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3776,(R Z7731 u64 64),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4188,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1169,(R Z5420 u91 91),Z1169,Z1169⟩,⟨Z2025,Z6546,Z2025,Z2025⟩,⟨(R u57 Z3011 57),Z7409,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4477 u107 107),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z5554 u107 107),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2321,Z6836,Z2321,Z2321⟩,⟨Z3263,Z7502,Z3263,Z3263⟩⟩,⟨⟨(R u15 (R u11 Z718 11) 15),(R (R Z4680 u114 114) u120 120),(R u15 (R u11 Z718 11) 15),(R u15 (R u11 Z718 11) 15)⟩,⟨(R u32 Z1609 32),(R Z5795 u107 107),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2663,(R Z6988 u110 110),Z2663,Z2663⟩,⟨Z3613,Z7665,Z3613,Z3613⟩⟩,⟨⟨Z1018,(R Z5142 u114 114),Z1018,Z1018⟩,⟨(R u53 Z1874 53),(R Z6146 u74 74),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z7126 u74 74),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩,⟨Z3809,(R (R Z7765 u64 64) u110 110),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z4238 u120 120),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u32 Z1196 32),(R Z5453 u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u112 Z2058 112),(R Z6690 u110 110),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3091,(R Z7433 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u15 (R u11 Z500 11) 15),Z4522,(R u15 (R u11 Z500 11) 15),(R u15 (R u11 Z500 11) 15)⟩,⟨Z1497,Z5586,Z1497,Z1497⟩,⟨(R u15 Z2416 15),(R Z6883 u64 64),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3355,Z7540,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z851 65),Z4701,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1680,(R Z5825 u114 114),Z1680,Z1680⟩,⟨Z2690,(R Z7015 u64 64),Z2690,Z2690⟩,⟨Z3674,(R Z7687 u64 64),Z3674,Z3674⟩⟩,⟨⟨(R u117 Z1069 117),(R (R Z5179 u114 114) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1925,Z6314,Z1925,Z1925⟩,⟨(R u117 Z2847 117),(R (R Z7166 u64 64) u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3860,Z7797,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3970,(R Z7831 u64 64),(R u65 Z27 65)⟩,⟨Z1118,Z5234,Z1118,Z1118⟩,⟨(R Z1972 u110 110),Z6409,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2931 121),Z7340,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4353 u91 91) u120 120),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u26 Z1300 26),(R (R (R Z5495 u91 91) u114 114) u120 120),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),Z6767,(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨(R Z3179 u64 64),Z7458,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4604 u107 107),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u32 Z1554 32),Z5699,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 Z2500 112),Z6936,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3498,Z7615,Z3498,Z3498⟩⟩,⟨⟨Z950,Z5062,Z950,Z950⟩,⟨(R Z1791 u3 3),Z5966,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u53 Z2736 53),(R Z7068 u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3735,Z7715,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4166 u114 114),(R Z7852 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1137,Z5289,Z1137,Z1137⟩,⟨Z2007,(R Z6492 u64 64),Z2007,Z2007⟩,⟨(R u57 Z2951 57),Z7385,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4398 u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1399 32),(R Z5528 u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6818,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3242,Z7480,Z3242,Z3242⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R Z4636 u120 120),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨(R u15 Z1570 15),(R Z5743 u120 120),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2583,Z6965,Z2583,Z2583⟩,⟨Z3566,Z7650,Z3566,Z3566⟩⟩,⟨⟨(R u4 Z989 4),(R Z5106 u107 107),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),Z6078,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),(R Z7107 u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3783,(R Z7740 u64 64),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4206,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1177,(R Z5426 u91 91),Z1177,Z1177⟩,⟨Z2029,Z6557,Z2029,Z2029⟩,⟨(R u57 Z3015 57),Z7421,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4490 u114 114),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1471,(R Z5558 u107 107),Z1471,Z1471⟩,⟨(R Z2345 u110 110),(R Z6847 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u112 Z3302 112),Z7510,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u15 (R u11 Z724 11) 15),(R Z4685 u114 114),(R u15 (R u11 Z724 11) 15),(R u15 (R u11 Z724 11) 15)⟩,⟨(R u32 Z1617 32),(R (R Z5805 u107 107) u114 114),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2668,Z6992,Z2668,Z2668⟩,⟨Z3617,(R Z7672 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R u53 Z1036 53),Z5146,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1891 53),(R (R Z6166 u64 64) u74 74),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2809 53),(R (R Z7136 u64 64) u74 74),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3828,Z7779,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4246,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1209,(R (R Z5460 u91 91) u120 120),Z1209,Z1209⟩,⟨(R u112 Z2071 112),(R Z6712 u64 64),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3098,Z7437,Z3098,Z3098⟩⟩,⟨⟨(R u11 (R Z517 u3 3) 11),(R Z4532 u114 114),(R u11 (R Z517 u3 3) 11),(R u11 (R Z517 u3 3) 11)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5661,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u15 Z2420 15),(R Z6892 u74 74),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3375,Z7555,Z3375,Z3375⟩⟩,⟨⟨(R u26 Z882 26),Z4708,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u65 Z1700 65),Z5836,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2713 u114 114) u120 120),Z7020,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3683,Z7694,Z3683,Z3683⟩⟩,⟨⟨Z1090,(R Z5188 u120 120),Z1090,Z1090⟩,⟨Z1935,(R Z6334 u110 110),Z1935,Z1935⟩,⟨Z2878,(R (R Z7172 u64 64) u74 74),Z2878,Z2878⟩,⟨Z3868,Z7805,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R Z7816 u64 64),(R u1 Z12 1)⟩,⟨Z1101,(R Z5208 u91 91),Z1101,Z1101⟩,⟨Z1945,Z6354,Z1945,Z1945⟩,⟨(R Z2885 u64 64),Z7299,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4322 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5476 u91 91) u107 107),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u57 Z2100 57),Z6725,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3103,Z7442,Z3103,Z3103⟩⟩,⟨⟨(R u11 (R u4 Z555 4) 11),Z4544,(R u11 (R u4 Z555 4) 11),(R u11 (R u4 Z555 4) 11)⟩,⟨Z1509,(R Z5677 u107 107),Z1509,Z1509⟩,⟨Z2441,(R (R Z6900 u64 64) u74 74),Z2441,Z2441⟩,⟨Z3413,Z7576,Z3413,Z3413⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z4720 u120 120),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R Z1738 u42 42),(R (R Z5858 u114 114) u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z2718 u114 114) u120 120),(R Z7026 u64 64),(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩,⟨Z3692,Z7700,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4132 u91 91),(R Z7837 u110 110),(R u65 Z33 65)⟩,⟨Z1123,(R Z5262 u114 114),Z1123,Z1123⟩,⟨Z1981,Z6449,Z1981,Z1981⟩,⟨(R u121 Z2937 121),Z7350,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4361 u91 91),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u26 Z1311 26),(R Z5500 u91 91),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2194,Z6787,Z2194,Z2194⟩,⟨(R Z3205 u110 110),Z7466,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4612 u107 107),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R (R Z5721 u107 107) u120 120),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6941,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3530,(R Z7627 u110 110),Z3530,Z3530⟩⟩,⟨⟨(R Z968 u91 91),(R Z5088 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1817 u107 107),Z6002,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2741 117),(R Z7074 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3743,(R Z7722 u64 64),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4177,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1155,(R Z5303 u120 120),Z1155,Z1155⟩,⟨Z2013,Z6526,Z2013,Z2013⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7397 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4412,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z5536 u114 114),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u112 Z2287 112),Z6826,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3247,(R (R Z7485 u64 64) u110 110),Z3247,Z3247⟩⟩,⟨⟨(R u15 Z709 15),Z4644,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5751,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2635,Z6976,Z2635,Z2635⟩,⟨Z3577,Z7655,Z3577,Z3577⟩⟩,⟨⟨(R u68 Z1006 68),Z5127,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),(R Z6118 u74 74),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2760 53),(R Z7115 u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3791,Z7751,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4220 u107 107),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,(R Z5443 u91 91),Z1182,Z1182⟩,⟨Z2042,Z6634,Z2042,Z2042⟩,⟨Z3072,Z7426,Z3072,Z3072⟩⟩,⟨⟨(R u11 (R u1 Z398 1) 11),Z4506,(R u11 (R u1 Z398 1) 11),(R u11 (R u1 Z398 1) 11)⟩,⟨Z1479,(R Z5574 u114 114),Z1479,Z1479⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6863,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3331,Z7516,Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4692 u114 114),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5811 u107 107) u120 120),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2674,Z7003,Z2674,Z2674⟩,⟨Z3635,Z7679,Z3635,Z3635⟩⟩,⟨⟨(R u117 Z1053 117),(R Z5162 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1909 117),Z6266,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2820 53),(R Z7152 u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3835,Z7789,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,Z7821,(R u65 Z20 65)⟩,⟨Z1107,(R Z5217 u91 91),Z1107,Z1107⟩,⟨Z1954,Z6374,Z1954,Z1954⟩,⟨(R u57 Z2920 57),(R Z7303 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z251,(R (R Z4336 u91 91) u107 107),Z251,Z251⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5480 u91 91) u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6733 u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7447,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4549,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u26 Z1518 26),Z5684,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u112 Z2487 112),Z6924,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3420,Z7586,Z3420,Z3420⟩⟩,⟨⟨Z924,Z4726,Z924,Z924⟩,⟨Z1765,(R Z5862 u114 114),Z1765,Z1765⟩,⟨(R u53 Z2724 53),(R Z7031 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3722,(R Z7704 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4145,(R Z7841 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1127,Z5266,Z1127,Z1127⟩,⟨Z1995,Z6469,Z1995,Z1995⟩,⟨(R u121 Z2943 121),(R Z7361 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z330,(R Z4368 u91 91),Z330,Z330⟩,⟨(R u11 Z1349 11),(R (R Z5504 u91 91) u120 120),(R u11 Z1349 11),(R u11 Z1349 11)⟩,⟨(R u11 Z2207 11),(R Z6792 u64 64),(R u11 Z2207 11),(R u11 Z2207 11)⟩,⟨(R Z3209 u110 110),Z7472,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4617 u107 107),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5729,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6945 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3536,Z7637,Z3536,Z3536⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5096 u91 91) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),Z6042,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),(R Z7079 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3756,(R Z7728 u110 110),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4184,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1161,Z5310,Z1161,Z1161⟩,⟨Z2021,Z6541,Z2021,Z2021⟩,⟨(R u57 Z3002 57),Z7402,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4420,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),Z5541,(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨Z2316,Z6830,Z2316,Z2316⟩,⟨Z3259,Z7495,Z3259,Z3259⟩⟩,⟨⟨(R u15 Z714 15),(R Z4676 u114 114),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z5792 u107 107) u120 120),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2660,Z6983,Z2660,Z2660⟩,⟨Z3594,Z7661,Z3594,Z3594⟩⟩,⟨⟨(R u68 Z1013 68),Z5135,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),(R Z6130 u74 74),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2787 117),(R Z7120 u74 74),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3801,(R Z7759 u110 110),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4232 u114 114),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u32 Z1190 32),(R (R Z5450 u91 91) u120 120),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2053,(R Z6650 u64 64),Z2053,Z2053⟩,⟨(R Z3078 u64 64),(R Z7430 u110 110),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z436 u74 74) u75 75),Z4512,(R (R Z436 u74 74) u75 75),(R (R Z436 u74 74) u75 75)⟩,⟨Z1487,(R Z5583 u120 120),Z1487,Z1487⟩,⟨Z2413,(R Z6873 u64 64),Z2413,Z2413⟩,⟨Z3351,(R Z7521 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z840 65),Z4697,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R Z5815 u107 107),Z1659,Z1659⟩,⟨Z2681,Z7010,Z2681,Z2681⟩,⟨Z3644,(R (R Z7684 u64 64) u110 110),Z3644,Z3644⟩⟩,⟨⟨(R u117 Z1064 117),Z5169,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1917 117),Z6306,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2844 117),(R Z7160 u74 74),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3854,Z7794,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R Z7826 u64 64),(R u65 Z24 65)⟩,⟨Z1114,(R Z5221 u91 91),Z1114,Z1114⟩,⟨Z1966,(R Z6398 u64 64),Z1966,Z1966⟩,⟨(R u57 Z2928 57),Z7332,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z264,(R (R Z4345 u91 91) u114 114),Z264,Z264⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5486 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u106 Z2176 106),(R Z6742 u74 74),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7454,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4592 u107 107),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1546 78),(R (R Z5694 u114 114) u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u112 Z2497 112),Z6932,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3488,Z7599,Z3488,Z3488⟩⟩,⟨⟨(R Z938 u3 3),Z4732,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1782,(R Z5869 u120 120),Z1782,Z1782⟩,⟨(R u53 Z2729 53),(R Z7035 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3730,(R Z7711 u64 64),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4156 u107 107),(R Z7848 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1132,(R Z5282 u107 107),Z1132,Z1132⟩,⟨Z2002,(R Z6489 u64 64),Z2002,Z2002⟩,⟨(R u57 Z2947 57),Z7374,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4386 u107 107),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1394,(R Z5508 u91 91),Z1394,Z1394⟩,⟨(R (R Z2264 u42 42) u48 48),Z6800,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3234 u64 64),Z7476,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z4632,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R u15 Z1567 15),(R Z5740 u114 114),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2576,Z6957,Z2576,Z2576⟩,⟨Z3543,(R Z7642 u64 64),Z3543,Z3543⟩⟩,⟨⟨(R u4 Z984 4),(R Z5101 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),Z6062,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),(R Z7087 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3778,(R Z7732 u64 64),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4194 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1172,(R (R Z5422 u91 91) u107 107),Z1172,Z1172⟩,⟨Z2026,Z6549,Z2026,Z2026⟩,⟨(R u57 Z3012 57),(R Z7410 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4478 u107 107),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1447,(R (R Z5555 u107 107) u120 120),Z1447,Z1447⟩,⟨Z2334,Z6837,Z2334,Z2334⟩,⟨Z3291,Z7503,Z3291,Z3291⟩⟩,⟨⟨(R u15 Z720 15),(R Z4681 u114 114),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u32 Z1611 32),(R (R Z5802 u107 107) u114 114),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2665,Z6989,Z2665,Z2665⟩,⟨Z3614,(R Z7666 u64 64),Z3614,Z3614⟩⟩,⟨⟨Z1023,Z5143,Z1023,Z1023⟩,⟨(R u53 Z1879 53),(R (R Z6154 u74 74) u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2806,(R (R Z7127 u64 64) u74 74),Z2806,Z2806⟩,⟨Z3823,Z7766,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4240 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1197 32),(R (R Z5455 u91 91) u107 107),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u112 Z2061 112),(R Z6706 u64 64),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3095,Z7434,Z3095,Z3095⟩⟩,⟨⟨(R u15 (R u11 Z505 11) 15),Z4524,(R u15 (R u11 Z505 11) 15),(R u15 (R u11 Z505 11) 15)⟩,⟨Z1498,(R Z5654 u107 107),Z1498,Z1498⟩,⟨(R u15 Z2417 15),(R Z6885 u74 74),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3357,(R Z7542 u110 110),Z3357,Z3357⟩⟩,⟨⟨Z859,Z4702,Z859,Z859⟩,⟨(R u65 Z1689 65),(R Z5826 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2691,Z7016,Z2691,Z2691⟩,⟨Z3675,Z7688,Z3675,Z3675⟩⟩,⟨⟨Z1076,(R Z5182 u114 114),Z1076,Z1076⟩,⟨Z1928,Z6322,Z1928,Z1928⟩,⟨(R u117 Z2848 117),(R (R (R Z7169 u64 64) u74 74) u110 110),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3861,Z7800,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4122,(R Z7832 u64 64),(R u65 Z29 65)⟩,⟨Z1119,(R Z5249 u107 107),Z1119,Z1119⟩,⟨(R Z1974 u110 110),Z6425,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2932 121),(R Z7342 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z277,(R (R Z4354 u91 91) u120 120),Z277,Z277⟩,⟨(R u26 Z1302 26),(R (R Z5496 u91 91) u114 114),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6779,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R Z3180 u64 64),Z7459,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4605 u107 107) u120 120),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u32 Z1555 32),Z5705,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6937,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3501,(R Z7617 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z956,(R Z5064 u107 107),Z956,Z956⟩,⟨(R Z1813 u107 107),Z5970,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2737 117),(R Z7070 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3737,(R Z7717 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4169,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1146,Z5290,Z1146,Z1146⟩,⟨Z2008,Z6493,Z2008,Z2008⟩,⟨(R u57 (R u26 Z2953 26) 57),(R Z7387 u64 64),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4405 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1401 32),Z5529,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6820,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3243,Z7481,Z3243,Z3243⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z4638,(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1571,Z5745,Z1571,Z1571⟩,⟨Z2585,Z6968,Z2585,Z2585⟩,⟨Z3568,(R Z7651 u64 64),Z3568,Z3568⟩⟩,⟨⟨(R u4 Z990 4),(R Z5111 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),(R Z6098 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),(R Z7108 u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3784,(R Z7744 u110 110),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4208,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1178,(R (R Z5427 u91 91) u120 120),Z1178,Z1178⟩,⟨Z2030,Z6561,Z2030,Z2030⟩,⟨(R u121 Z3026 121),(R Z7422 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z384,(R Z4497 u120 120),Z384,Z384⟩,⟨Z1473,(R Z5562 u120 120),Z1473,Z1473⟩,⟨(R Z2346 u110 110),Z6848,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7511 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4686 u114 114),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u32 Z1618 32),(R (R Z5806 u107 107) u114 114),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2670,Z6998,Z2670,Z2670⟩,⟨Z3619,(R Z7674 u110 110),Z3619,Z3619⟩⟩,⟨⟨(R u53 Z1038 53),(R Z5157 u107 107),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1900 117),Z6234,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2810 53),(R Z7142 u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3829,(R Z7781 u64 64),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4248,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1229 u96 96),(R Z5461 u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2079 u120 120),(R Z6713 u74 74),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3099,Z7438,Z3099,Z3099⟩⟩,⟨⟨Z546,Z4536,Z546,Z546⟩,⟨(R u32 Z1502 32),(R Z5672 u107 107),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u15 Z2421 15),(R Z6893 u74 74),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3376,(R Z7556 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z887,(R Z4713 u120 120),Z887,Z887⟩,⟨Z1706,Z5837,Z1706,Z1706⟩,⟨(R (R Z2714 u114 114) u120 120),(R Z7021 u64 64),(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩,⟨Z3684,Z7695,Z3684,Z3684⟩⟩,⟨⟨Z1093,(R Z5189 u120 120),Z1093,Z1093⟩,⟨Z1937,Z6338,Z1937,Z1937⟩,⟨(R Z2880 u64 64),Z7295,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3873,Z7806,Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28721 ok28721)
